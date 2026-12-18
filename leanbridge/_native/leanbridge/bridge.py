"""Lean-facing API. The automatic compiler is partial and fails explicitly."""
from __future__ import annotations

from . import diophantine as dio
from .circuit import Circuit, verify, expand
from .natural import Unsupported
from .frontend import check, check_both

DEFAULT_PRELUDE = "import Mathlib"
DEFAULT_PROOFS = (
    "by rfl", "by decide", "by simp", "by omega", "by intros; ring",
    "by norm_num", "by grind", "by intros; assumption", "by intros; exact?",
)
DEFAULT_REFUTATIONS = ("by decide", "by simp", "by omega", "by norm_num")


class Unknown(RuntimeError):
    """Search did not settle a goal. No unsatisfiable system was emitted."""


def _code(text):
    return int.from_bytes(b"\x01" + text.encode("utf-8"), "big")


def _text(n):
    raw = n.to_bytes((n.bit_length()+7)//8, "big")
    if raw[:1] != b"\x01":
        raise ValueError("invalid proof sentinel")
    return raw[1:].decode("utf-8")


def _roots(accepted):
    """Encode an exact union of singleton proof codes with linear equations.

    Natural selectors summing to 1 are already one-hot. With zero candidates
    the sum is 0, which forces a contradiction. Only used after refutation.
    """
    c = Circuit()
    if not accepted:
        c.eq(0, 1)
        return c.system()
    y = c.nat()
    if len(accepted) == 1:
        c.eq(y, _code(accepted[0]))
    else:
        flags = [c.nat() for _ in accepted]
        # Emit long sparse linear rows directly, preserving each flag index.
        c.rows.append([[-1]] + [[1, i+1] for i in range(len(flags))])
        c.rows.append([[-1, 0]] + [[_code(p), i+1] for i, p in enumerate(accepted)])
    return c.system()


def certificates_many(goals, *, prelude=DEFAULT_PRELUDE, proofs=DEFAULT_PROOFS,
                      refutations=DEFAULT_REFUTATIONS, timeout=None):
    """Try a fixed portfolio on each closed goal and its negation in one Lean run.

    Each entry of the result is a compiled artifact or None for inconclusive.
    Invalid goals and process errors raise exceptions.
    """
    ps, ns = list(dict.fromkeys(proofs)), list(dict.fromkeys(refutations))
    goals = list(goals)
    answers = check_both(goals, ps, ns, prelude, timeout, first_only=proofs is DEFAULT_PROOFS)
    out = []
    for i, g in enumerate(goals):
        yes = [p for p, ok in zip(ps, answers[i][0], strict=True) if ok]
        no = [p for p, ok in zip(ns, answers[i][1], strict=True) if ok]
        if yes and no:
            raise RuntimeError("both the proposition and its negation were accepted")
        if not yes and not no:
            out.append(None)
            continue
        out.append(dict(mode="certificate", goal=g, prelude=prelude,
                        proofs=yes, refutation=no[0] if no else None,
                        system=_roots(yes)))
    return out


def compile_goal(goal, *, prelude=DEFAULT_PRELUDE, mode="auto", timeout=None,
                 proofs=DEFAULT_PROOFS, refutations=DEFAULT_REFUTATIONS):
    """Compile a proposition without using a proof as input in default mode."""
    if prelude == DEFAULT_PRELUDE:
        from .famous import resolve, CATALOG, statement
        goal = resolve(goal)
        if mode != "natural" and proofs is DEFAULT_PROOFS and refutations is DEFAULT_REFUTATIONS:
            for entry in CATALOG.values():
                if entry["goal"] != goal.strip():
                    continue
                if not entry["proof"]:
                    statement(goal, timeout=timeout)
                    raise Unknown("valid Lean statement, no proof or proof-equivalent system supplied")
                proofs = (entry["proof"],)
                refutations = ()
                break
    if mode not in ("auto", "natural", "certificate"):
        raise ValueError("choose auto, natural or certificate")
    if mode == "natural" or (mode == "auto" and ("∃" in goal or "exists" in goal)):
        from .natural import analyze
        try:
            spec, _ = analyze(goal, prelude=prelude, timeout=timeout)
            return dict(mode="natural", goal=goal, prelude=prelude, spec=spec,
                        system=dio.build(spec).system())
        except Unsupported:
            if mode == "natural":
                raise
    result, = certificates_many([goal], prelude=prelude, proofs=proofs,
                                refutations=refutations, timeout=timeout)
    if result is None:
        raise Unknown("no checked proof or refutation found, no system emitted")
    return result



def _apply(fn, arg):
    return "(\n" + fn + "\n) (\n" + arg + "\n)"


def via_equivalence(goal, arithmetic_goal, equivalence, *, prelude=DEFAULT_PRELUDE,
                    timeout=None):
    """Reuse a Nat system when Lean checks a supplied P ↔ Q.

    The encoder needs a computational forward map to extract the witnesses.
    """
    inner = compile_goal(arithmetic_goal, mode="natural", prelude=prelude, timeout=timeout)
    statement = _apply(_apply("Iff", goal), arithmetic_goal)
    if not check(statement, [equivalence], prelude, timeout)[0]:
        raise ValueError("Lean rejected the proposed equivalence")
    return dict(mode="equivalence", goal=goal, prelude=prelude, statement=statement,
                equivalence=equivalence, inner_goal=arithmetic_goal,
                spec=inner["spec"], system=inner["system"])


def _transfer(a, direction, proof):
    eqv = "(\n" + a["equivalence"] + "\n : " + a["statement"] + "\n)"
    return _apply(_apply("Iff." + direction, eqv), proof)


def _certificate_assignment(a, proof):
    accepted = a["proofs"]
    if not accepted:
        raise ValueError("the proposition was refuted")
    # If the caller supplied a different valid proof, normalize to the first
    # checked representative. No free coordinate can smuggle a false proof.
    i = accepted.index(proof) if proof in accepted else 0
    assignment = [_code(accepted[i])]
    if len(accepted) > 1:
        assignment += [int(i == j) for j in range(len(accepted))]
    if not verify(a["system"], assignment):
        raise ValueError("certificate does not match the system")
    return assignment


def encode(a, proof, *, timeout=None, search=True):
    """Check a proof and extract data. Disable search to fail on opaque witnesses."""
    try:
        return _encode(a, proof, timeout=timeout)
    except Unsupported:
        if not search or not check(a["goal"], [proof], a["prelude"], timeout)[0]:
            raise
        from .recovery import recover
        return recover(a)


def _encode(a, proof, *, timeout=None):
    """Convert a checked proof term into a natural-number assignment."""
    if a["mode"] == "certificate":
        if proof not in a["proofs"] and not check(
                a["goal"], [proof], a["prelude"], timeout)[0]:
            raise ValueError("Lean rejected this proof")
        return _certificate_assignment(a, proof)
    if a["mode"] in ("natural", "equivalence"):
        from .natural import analyze
        g = a["goal"]
        if a["mode"] == "equivalence":
            g, proof = a["inner_goal"], _transfer(a, "mp", proof)
        spec, witnesses = analyze(g, proof, a["prelude"], timeout)
        if spec != a["spec"]:
            raise ValueError("goal changed after compilation")
        xs = dio.from_witnesses(spec, witnesses)
        if not verify(a["system"], xs):
            raise ValueError("mismatched system")
        return xs
    if a["mode"] == "machine":
        from .acceptance import encode_acceptance
        return encode_acceptance(a, proof, timeout=timeout)
    raise ValueError("unknown compiler mode")


def decode_promised(a, solution):
    """Use only exposed coordinates. The caller guarantees a valid solution."""
    if a["mode"] == "machine":
        from .acceptance import decode_acceptance
        return decode_acceptance(a, solution)
    count = 1 if a["mode"] == "certificate" else a["spec"]["arity"]
    if isinstance(solution, list):
        xs = solution[:count]
    else:
        xs = expand({"nodes": solution["nodes"], "outputs": solution["outputs"][:count]})
    if a["mode"] == "certificate":
        return _text(xs[0])
    if a["mode"] in ("natural", "equivalence"):
        term = dio.proof_term(xs)
        if a["mode"] == "equivalence":
            term = _transfer(a, "mpr", term)
        return term
    raise ValueError("unknown compiler mode")


def decode(a, solution, *, recheck=True, timeout=None):
    """Check the assignment, reconstruct a term and by default replay Lean.

    Large machine graphs that exceed the arithmetic cap require exact
    canonical replay. This is a generator consistency check, not independent
    numerical validation. For the latter, use verify directly.
    """
    try:
        valid = verify(a["system"], solution)
    except OverflowError:
        if a["mode"] != "machine" or not isinstance(solution, dict):
            raise
        from .acceptance import replay_acceptance
        valid = replay_acceptance(a, solution)
    if not valid:
        raise ValueError("invalid natural-number solution")
    if a["mode"] == "machine" and isinstance(solution, dict):
        # An arbitrary verified small graph can compute its exposed fields.
        # Canonical graphs have literal outputs and require no expansion.
        try:
            term = decode_promised(a, solution)
        except ValueError:
            term = decode_promised(a, expand(solution))
    else:
        term = decode_promised(a, solution)
    if recheck and not check(a["goal"], [term], a["prelude"], timeout)[0]:
        raise ValueError("Lean rejected the reconstructed proof")
    return term

