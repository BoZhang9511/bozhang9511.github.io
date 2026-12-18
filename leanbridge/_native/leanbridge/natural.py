"""Read existential natural-number arithmetic from elaborated Lean terms.

Only trusted local sources should be passed here. Even a term can invoke
arbitrary Lean metaprograms. An unrecognized term or inaccessible witness
raises Unsupported and says nothing about whether the goal is provable.
"""

from __future__ import annotations

import json
import os
from pathlib import Path
import subprocess
import tempfile

from .frontend import FrontendError


class Unsupported(ValueError):
    """The requested arithmetic fragment or witness could not be obtained."""


def analyze(
    goal: str,
    proof: str | None = None,
    prelude: str = "import Mathlib",
    timeout: float | None = None,
) -> tuple[dict, list[int] | None]:
    """Elaborate one proposition, optionally with a kernel-checked proof.

    The returned formula contains zero-based variable indices in binder order.
    Supports leading existential natural binders, conjunction, disjunction,
    equality, order, standard Nat addition, multiplication, and literal powers.
    A supplied proof must reduce to nested Exists.intro applications with
    computable witnesses. Expressions relying on custom instances are rejected.
    """
    return _export(goal, proof, prelude, timeout, None)


def extract_witnesses(
    goal: str,
    proof: str,
    prelude: str = "import Mathlib",
    timeout: float | None = None,
    arity: int = 1,
) -> list[int]:
    """Kernel-check a term and extract initial natural-number witnesses.

    The body following these existential binders can be any Lean proposition.
    The proof must expose the witnesses by computation. A successful return
    requires the requested number of nested natural-number constructors.
    """
    if not isinstance(proof, str):
        raise TypeError("a Lean proof is required")
    if type(arity) is not int or arity < 1:
        raise ValueError("expected a positive arity")
    _, values = _export(goal, proof, prelude, timeout, arity)
    if values is None or len(values) != arity:
        raise FrontendError("unexpected number of witnesses")
    return values


def _read_nat(digits):
    """Read Lean's JSON integers without changing Python's global digit limit."""
    if len(digits) <= 512:
        return int(digits)
    half = len(digits) // 2
    return _read_nat(digits[:-half]) * 10**half + _read_nat(digits[-half:])


def _export(goal, proof, prelude, timeout, requested):
    if not isinstance(goal, str) or not isinstance(prelude, str):
        raise TypeError("goal and prelude must be strings")
    if proof is not None and not isinstance(proof, str):
        raise TypeError("proof must be a string or None")
    if timeout is not None and timeout <= 0:
        raise ValueError("timeout must be positive")
    from .session import current
    worker = current(prelude)
    if worker is not None:
        formula, values = worker.call([goal, [proof, requested]], 'nat', timeout, Unsupported, _read_nat)
    else:
        checker = Path(__file__).with_name("Natural.lean").read_text(encoding="utf-8")
        with tempfile.TemporaryDirectory(prefix="leanbridge_nat_") as tmp:
            job = Path(tmp).resolve() / "job.json"
            job.write_text(json.dumps([goal, [proof, requested]], ensure_ascii=False), encoding="utf-8")
            source = job.with_name("NatExport.lean")
            source.write_text("import Lean\n" + prelude + "\n" + checker, encoding="utf-8")
            try:
                process = subprocess.run(
                    ["lean", str(source)], env={**os.environ, "LEANBRIDGE_NAT_JOB": str(job)},
                    stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                    text=True, encoding="utf-8", errors="replace", timeout=timeout, check=False,
                )
            except subprocess.TimeoutExpired as exc:
                raise FrontendError(f"Lean exceeded the timeout of {timeout}s") from exc
            except OSError as exc:
                raise FrontendError(f"Could not run lean on PATH. {exc}") from exc
            if process.returncode:
                raise Unsupported(
                    "Lean did not export this goal or proof.\n" + process.stdout[-3000:]
                )
            try:
                reply = Path(str(job) + ".result").read_text(encoding="utf-8")
                formula, values = json.loads(reply, parse_int=_read_nat)
            except (OSError, ValueError) as exc:
                raise FrontendError(f"Missing or unreadable exporter output.\n{process.stdout[-3000:]}") from exc
    if (
        not isinstance(formula, dict)
        or type(formula.get("arity")) is not int or formula["arity"] < 0
        or (requested is None and not isinstance(formula.get("body"), list))
        or ((values is None) != (proof is None))
        or (values is not None and (
            not isinstance(values, list) or len(values) != formula["arity"]
            or not all(type(v) is int and v >= 0 for v in values)
        ))
    ):
        raise FrontendError("Unexpected exporter output")
    return formula, values
