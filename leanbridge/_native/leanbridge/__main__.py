"""LeanBridge command-line interface. Use trusted Lean programs and artifacts."""
import argparse
from pathlib import Path
import sys

from . import compile_goal, via_equivalence, encode, decode, verify, Unknown
from .bridge import DEFAULT_PRELUDE, DEFAULT_PROOFS, DEFAULT_REFUTATIONS
from .files import load, save


def read(path):
    return Path(path).read_text(encoding="utf-8")


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="action", required=True)
    st = sub.add_parser("statement", help="check a Lean term file or FLT / abc preset")
    st.add_argument("source", help="path or preset name")
    st.add_argument("-o", "--output", help="write the checked Lean statement as a file")
    comp = sub.add_parser("compile", help="compile one proposition term")
    comp.add_argument("goal", help="file containing a Lean term")
    context = comp.add_mutually_exclusive_group()
    context.add_argument("--prelude", help="file with imports, notation, definitions")
    context.add_argument("--core", action="store_true", help="import Lean alone")
    comp.add_argument("--mode", choices=["auto", "natural", "certificate"], default="auto")
    comp.add_argument("--via", nargs=2, metavar=("NAT_GOAL", "IFF_PROOF"),
                      help="transfer along a Lean-checked equivalence")
    comp.add_argument("--candidate", action="append", default=[], help="additional proof file")
    comp.add_argument("--refutation", action="append", default=[], help="proof of negation")
    enc = sub.add_parser("encode", help="convert a Lean proof term into a solution")
    enc.add_argument("artifact")
    enc.add_argument("proof")
    enc.add_argument("--no-search", action="store_true", help="fail on opaque existential proofs")
    dec = sub.add_parser("decode", help="check equations and reconstruct a Lean proof term")
    dec.add_argument("artifact")
    dec.add_argument("solution")
    dec.add_argument("--no-recheck", action="store_true", help="skip replay in Lean")
    val = sub.add_parser("verify", help="only evaluate integer equations without Lean")
    val.add_argument("artifact")
    val.add_argument("solution")
    for p in (comp, enc, dec):
        p.add_argument("-o", "--output", required=True)
        p.add_argument("--timeout", type=float, default=None,
                       help="optional Lean subprocess deadline in seconds")
    args = parser.parse_args(argv)
    if args.action == "statement":
        from .famous import statement
        source = read(args.source) if Path(args.source).is_file() else args.source
        goal = statement(source)
        print("Checked as Prop in Mathlib. No proof search performed.")
        code = "import Mathlib\n\n#check ((\n" + goal + "\n) : Prop)\n"
        if args.output:
            Path(args.output).write_text(code, encoding="utf-8")
        else:
            print(code)
    elif args.action == "compile":
        pre = read(args.prelude) if args.prelude else ("" if args.core else DEFAULT_PRELUDE)
        goal = read(args.goal) if Path(args.goal).is_file() else args.goal
        if args.via:
            if args.candidate or args.refutation or args.mode != "auto":
                parser.error("--via cannot be combined with candidate, refutation or mode")
            a = via_equivalence(goal, *map(read, args.via), prelude=pre, timeout=args.timeout)
        else:
            a = compile_goal(goal, mode=args.mode, prelude=pre, timeout=args.timeout,
                             proofs=((*map(read, args.candidate), *DEFAULT_PROOFS)
                                     if args.candidate else DEFAULT_PROOFS),
                             refutations=(*map(read, args.refutation), *DEFAULT_REFUTATIONS))
        save(args.output, a)
        s = a["system"]
        print(f"{a['mode']}, {s['variables']} variables, {len(s['rows'])} equations")
    elif args.action == "encode":
        save(args.output, encode(load(args.artifact), read(args.proof), timeout=args.timeout, search=not args.no_search))
    elif args.action == "decode":
        term = decode(load(args.artifact), load(args.solution),
                      recheck=not args.no_recheck, timeout=args.timeout)
        Path(args.output).write_text(term, encoding="utf-8")
    else:
        if not verify(load(args.artifact)["system"], load(args.solution)):
            raise ValueError("invalid assignment")
        print("All polynomial equations hold over the natural numbers.")


if __name__ == "__main__":
    try:
        main()
    except Unknown as error:
        sys.exit("Unknown. " + str(error))
    except (ValueError, OSError, RuntimeError, OverflowError, KeyError, TypeError) as error:
        sys.exit(str(error))

