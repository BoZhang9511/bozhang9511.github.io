"""Batch native Lean checks for *trusted local* Lean code.

A job consists of one proposition *term* and zero or more proof *terms*, each
parsed using the syntax installed by the given prelude. A prelude may include
imports, definitions, notation, and other Lean commands. Lean metaprograms can
execute arbitrary code. The subprocess and timeout are not a security sandbox.
"""

from __future__ import annotations

import json
import os
from pathlib import Path
import subprocess
import tempfile


class InvalidGoal(ValueError):
    """The goal fails to elaborate as an axiom-allowed proposition."""


class FrontendError(RuntimeError):
    """The checker did not finish, for example due to a bad prelude or timeout."""


def check(
    goal: str,
    proofs: list[str],
    prelude: str = "import Mathlib",
    timeout: float | None = 120.0,
) -> list[bool]:
    """Return one acceptance flag per candidate, using one Lean process.

    Requires Lean 4.24.0 on PATH and imports available to that Lean process.
    In a Lake project run the calling Python script under `lake env`. An empty
    prelude selects just `import Lean`, which is always prepended for the checker.
    The timeout (seconds) applies to the batch. A timeout raises FrontendError
    rather than producing rejections. Invalid goals raise InvalidGoal.
    Set timeout=None to disable the subprocess deadline. Lean still uses the
    options from the prelude, including its heartbeat limit.
    """
    return check_many([(goal, proofs)], prelude, timeout)[0]


def check_many(
    jobs: list[tuple[str, list[str]]],
    prelude: str = "import Mathlib",
    timeout: float | None = 120.0,
) -> list[list[bool]]:
    """Batch independent (goal, proofs) pairs under one common prelude.

    The first malformed or disallowed goal raises InvalidGoal with its index.
    Candidate syntax or proof errors instead yield False in the matching slot.
    Lean notation, variables and declarations from the prelude are shared but
    candidate declarations do not persist to other jobs.
    """
    return _run(jobs, prelude, timeout, 0)


def check_both(
    goals: list[str],
    proofs: list[str],
    refutations: list[str],
    prelude: str = "import Mathlib",
    timeout: float | None = 120.0,
    *, first_only: bool = False,
) -> list[tuple[list[bool], list[bool]]]:
    """Check two common candidate sets against each goal and its negation.

    The second array for each goal checks proofs of Not applied to that *same*
    closed proposition, independent of local notation or further elaboration.
    No negative conclusion follows merely from failing all positive checks.
    With first_only=True only the first success is returned. Untested slots
    are False, and the final positive candidate runs after the refutations.
    """
    if not isinstance(goals, list) or not all(isinstance(g, str) for g in goals):
        raise TypeError("goals must be a list of strings")
    if not isinstance(proofs, list) or not isinstance(refutations, list):
        raise TypeError("proofs and refutations must be lists of strings")
    candidates = proofs + refutations
    jobs = [(goal, candidates) for goal in goals]
    rows = _run(jobs, prelude, timeout, 2*len(refutations)+int(first_only))
    return [(row[:len(proofs)], row[len(proofs):]) for row in rows]


def _run(
    jobs: list[tuple[str, list[str]]],
    prelude: str,
    timeout: float | None,
    config: int,
) -> list[list[bool]]:
    if not isinstance(prelude, str):
        raise TypeError("prelude must be a string")
    if not isinstance(jobs, list):
        raise TypeError("jobs must be a list of (goal, proofs) pairs")
    for goal, proofs in jobs:
        if not isinstance(goal, str):
            raise TypeError("goal must be a string")
        if not isinstance(proofs, list) or not all(isinstance(p, str) for p in proofs):
            raise TypeError("proofs must be a list of strings")
    if timeout is not None and timeout <= 0:
        raise ValueError("timeout must be positive")
    from .session import current
    worker = current(prelude)
    if worker is not None:
        reply = worker.call(jobs, config, timeout, FrontendError)
    else:
        checker = Path(__file__).with_name("Verifier.lean").read_text(encoding="utf-8")
        with tempfile.TemporaryDirectory(prefix="leanbridge_") as tmp:
            job = Path(tmp).resolve() / "job.json"
            job.write_text(json.dumps(jobs, ensure_ascii=False), encoding="utf-8")
            source = job.with_name("LeanBridgeBatch.lean")
            source.write_text("import Lean\n" + prelude + "\n" + checker, encoding="utf-8")
            try:
                process = subprocess.run(
                    ["lean", str(source)],
                    env={**os.environ, "LEANBRIDGE_JOB": str(job),
                         "LEANBRIDGE_NEG_COUNT": str(config)},
                    stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                    text=True, encoding="utf-8", errors="replace", timeout=timeout, check=False,
                )
            except subprocess.TimeoutExpired as exc:
                raise FrontendError(f"Lean exceeded the batch timeout of {timeout}s") from exc
            except OSError as exc:
                raise FrontendError(f"Could not run lean on PATH. {exc}") from exc
            if process.returncode != 0:
                raise FrontendError(
                    f"Lean exited with status {process.returncode}.\n{process.stdout[-4000:]}"
                )
            try:
                reply = json.loads(Path(str(job) + ".result").read_text(encoding="utf-8"))
            except (OSError, ValueError) as exc:
                raise FrontendError(f"Missing or unreadable Lean result.\n{process.stdout[-4000:]}") from exc
    if not isinstance(reply, list) or len(reply) != len(jobs):
        raise FrontendError("Unexpected verifier output")
    for i, (flags, (_, proofs)) in enumerate(zip(reply, jobs)):
        if flags is None:
            raise InvalidGoal(
                f"Lean could not check goal {i} as a proposition with the allowed axioms. "
                "Use a single term with explicit binders and include required imports in the prelude."
            )
        if (not isinstance(flags, list) or len(flags) != len(proofs)
                or not all(isinstance(b, bool) for b in flags)):
            raise FrontendError("Unexpected verifier output")
    return reply
