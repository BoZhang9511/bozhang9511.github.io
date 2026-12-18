"""Regenerate the example artifacts. Requires the native Lean environment."""
from pathlib import Path
from contextlib import nullcontext
import os
from leanbridge import Session, check, compile_goal, encode, decode, verify, expand
from leanbridge.acceptance import compile_acceptance, replay_acceptance
from leanbridge.files import save
from leanbridge.tracer import E, KEEP, POP, ACCEPT

base = Path(__file__).parent / "examples"


def example(name, a, p, large=False):
    x = encode(a, p)
    term = decode(a, x)
    if large:
        assert replay_acceptance(a, x)
    else:
        x = expand(x)
        assert verify(a["system"], x)
    save(base/(name + ".json"), a)
    save(base/(name + ".solution.json"), x)
    for suffix, data in [(".goal", a["goal"]), (".proof",p), (".decoded", term)]:
        (base/(name + suffix)).write_text(data, encoding="utf-8")
    print(name, a["mode"], len(a["system"]["rows"]), "equations", term, flush=True)


def session(prelude):
    return Session(prelude) if hasattr(os, "mkfifo") else nullcontext()


if __name__ == "__main__":
    with session("import Mathlib"):
        for name in ("triangle", "square"):
            g = (base/(name+".goal")).read_text(encoding="utf-8")
            p = (base/(name+".proof")).read_text(encoding="utf-8")
            example(name, compile_goal(g), p)
        a = compile_goal("2 + 2 = (5 : ℕ)")
        assert a["refutation"] and not verify(a["system"], [])
        save(base/"refuted.json", a)
    m = {(0,E,E):(ACCEPT,KEEP,KEEP), (0,E,1):(0,KEEP,POP)}
    a = compile_acceptance(m, 1, "")
    with session(a["prelude"]):
        example("short", a, "⟨7, 3, by decide⟩")
        example("long", a, "⟨4095, 12, by decide⟩", large=True)
        assert check(a["goal"], ["⟨6, 3, by decide⟩"], a["prelude"]) == [False]

