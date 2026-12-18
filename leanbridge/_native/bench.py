"""Reproducible end-to-end timings. Run with lake env python3 bench.py."""
from pathlib import Path
import platform
import subprocess
from time import perf_counter
from leanbridge import Session, compile_goal, encode, verify, decode, check
from leanbridge.acceptance import compile_acceptance
from leanbridge.tracer import E, ACCEPT, KEEP, POP
from leanbridge.adaptive import encode as pack
from leanbridge.files import dumps

root = Path(__file__).parent / "examples"

def timed(fn, *args, **kwargs):
    before = perf_counter()
    result = fn(*args, **kwargs)
    return result, round(1000*(perf_counter()-before), 3)


def report(name, a, solution, times):
    sys = a["system"]
    print(name, {"variables":sys["variables"], "rows":len(sys["rows"]),
                 "degree":max(len(t)-1 for r in sys["rows"] for t in r),
                 "bytes":len(dumps(sys).encode()),
                 "assignment_bytes":len(dumps(solution).encode()),
                 "elapsed_ms":times}, flush=True)


def main():
    print("Python", platform.python_version(), flush=True)
    subprocess.run(["lean", "--version"], check=True)
    start = perf_counter()
    with Session():
        assert check("True", ["True.intro"]) == [True]
        print("Mathlib session startup with first check, ms",
              round((perf_counter()-start)*1000, 3), flush=True)
        for name in ("triangle","square"):
            g = (root / (name+".goal")).read_text(encoding="utf-8")
            p = (root / (name+".proof")).read_text(encoding="utf-8")
            a, t0 = timed(compile_goal, g)
            x, t1 = timed(encode, a, p)
            ok, t2 = timed(verify, a["system"], x)
            if not ok:
                raise AssertionError(name)
            _, t3 = timed(decode, a, x)
            report(name, a, x, dict(compile=t0, encode=t1, check_rows=t2, decode_with_Lean=t3))
    machine = {(0,E,E):(ACCEPT,KEEP,KEEP), (0,E,1):(0,KEEP,POP)}
    a, t0 = timed(compile_acceptance, machine, 1, "")
    for y in (7, 4095):
        c, t1 = timed(pack, machine, 1, y)
        assert c.system() == a["system"]
        x = c.solution()
        if y == 7:
            assert verify(a["system"], x)
        report(f"machine input {y}, arithmetic only", a, x,
               dict(compile=t0, emit_graph=t1))
        print("graph nodes", len(x["nodes"]), flush=True)


if __name__ == "__main__":
    main()

