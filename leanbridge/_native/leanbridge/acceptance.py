"""Lean propositions about arbitrary finite two-stack machine programs.

Compilation takes the program and first input only. Both the second input
and the exact acceptance time are quantified in Lean and in the equations.
A proof supplied to the encoder must expose two computable Nat witnesses.
The decoder produces a new proof with those witnesses. This module handles
the interpreter in Acceptance.lean, not arbitrary Lean kernel programs.
"""

from pathlib import Path

from . import tracer, logtrace, adaptive
from .natural import extract_witnesses


def compile_acceptance(machine, proposition, prelude="import Mathlib", *, fast=True, backend="auto"):
    """Return a closed Lean goal, its trusted prelude and a polynomial system.

    Pass a transition dict as in tracer.compile_machine and a positive first
    stack code. The optional fast path changes the equation layout only.
    As with the native Lean frontend, use trusted source code.
    """
    if not isinstance(prelude, str) or type(fast) is not bool:
        raise TypeError("Expected a prelude string and a Boolean fast flag")
    if backend == "auto":
        backend = "adaptive" if fast else "log"
    if backend not in ("adaptive", "log", "tableau"):
        raise ValueError("expected adaptive, log or tableau")
    if backend == "log":
        fast = False
        program = logtrace.compile_machine(machine, proposition)
    elif backend == "adaptive":
        fast = True
        program = adaptive.compile_machine(machine, proposition)
    else:
        program = tracer.compile_machine(machine, proposition, fast=fast)
    rows = [[*key, *machine[key]] for key in sorted(machine)]
    # A shift of one makes each field nonnegative. In particular the Python
    # terminal label -1 becomes Lean state 0, and initial state 0 becomes 1.
    entries = ["⟨" + ", ".join(hex(v+1) for v in row) + "⟩" for row in rows]
    source = Path(__file__).with_name("Acceptance.lean").read_text(encoding="utf-8")
    table = "[" + ", ".join(entries) + "]"
    goal = f"∃ y t : Nat, LeanBridgeMachine.accepts {table} {hex(proposition)} y t = true"
    return {
        "mode": "machine", "goal": goal, "prelude": prelude + "\n" + source,
        "system": program.system(), "machine": rows,
        "proposition": proposition, "fast": fast, "backend": backend,
    }


def _instance(artifact):
    if artifact.get("mode") != "machine":
        raise ValueError("Expected a machine artifact")
    machine = {tuple(row[:3]): tuple(row[3:]) for row in artifact["machine"]}
    return machine, artifact["proposition"], artifact["fast"]


def _witnesses(artifact, solution):
    """Read just the two exposed coordinates in dense or canonical form."""
    indices = tracer.witness_indices(fast=artifact["fast"])
    count = artifact["system"]["variables"]
    if isinstance(solution, list):
        if len(solution) != count:
            raise ValueError("Wrong number of variables")
        y, t = (solution[i] for i in indices)
    else:
        nodes, outputs = solution["nodes"], solution["outputs"]
        if len(outputs) != count:
            raise ValueError("Wrong number of variables")

        def literal(i):
            index = outputs[i]
            if type(index) is not int or not 0 <= index < len(nodes):
                raise ValueError("Invalid witness node")
            tag, value = nodes[index]
            if tag != "lit":
                raise ValueError("Expected direct witness literals")
            return int(value, 16)

        y, t = map(literal, indices)
    if type(y) is not int or type(t) is not int or min(y, t) <= 0:
        raise ValueError("Expected a positive input and a positive time")
    return y, t


def _encode_run(artifact, machine, x, y, t, fast):
    backend = artifact.get("backend", "tableau")
    if backend == "adaptive":
        return adaptive.encode(machine, x, y, max_steps=t)
    if backend == "log":
        return logtrace.encode(machine, x, y, max_steps=t)
    return tracer.encode(machine, x, y, max_steps=t, fast=fast)


def encode_acceptance(artifact, proof: str, timeout=None):
    """Kernel-check a proof, run the interpreter and emit a compact assignment.

    The optional timeout affects the native Lean process only. The second
    simulation is limited to the exact step count extracted from this proof.
    """
    machine, x, fast = _instance(artifact)
    y, t = extract_witnesses(artifact["goal"], proof, artifact["prelude"],
                             timeout=timeout, arity=2)
    encoded = _encode_run(artifact, machine, x, y, t, fast)
    result = encoded.solution()
    if _witnesses(artifact, result) != (y, t):
        raise ValueError("Python and Lean disagree on the accepting trace")
    if encoded.system() != artifact["system"]:
        raise ValueError("Polynomial system differs from the machine template")
    return result


def decode_acceptance(artifact, solution):
    """Generate a proof term from a promised solution.

    Reads only the two witnesses. For untrusted assignments also call
    circuit.verify when expansion is feasible. The output term itself can
    be submitted to the Lean frontend for independent checking.
    """
    if artifact.get("mode") != "machine":
        raise ValueError("Expected a machine artifact")
    y, t = _witnesses(artifact, solution)
    return f"⟨{hex(y)}, {hex(t)}, by decide⟩"


def replay_acceptance(artifact, solution):
    """Compare a trusted compact assignment against deterministic regeneration.

    This checks the canonical encoding, not all possible integer solutions.
    It avoids giant expansions and relies on the correctness of the generator.
    Use circuit.verify instead for independent numerical validation when feasible.
    """
    machine, x, fast = _instance(artifact)
    if not isinstance(solution, dict):
        return False
    try:
        y, t = _witnesses(artifact, solution)
        # The generated graph has at least one node per trace bit in either
        # branch. Reject implausible times before any attempt at simulation.
        if max(t, x.bit_length(), y.bit_length()) > len(solution["nodes"]):
            return False
        generated = _encode_run(artifact, machine, x, y, t, fast)
        return generated.system() == artifact["system"] and generated.solution() == solution
    except (ValueError, TypeError, KeyError, IndexError, TimeoutError):
        return False
