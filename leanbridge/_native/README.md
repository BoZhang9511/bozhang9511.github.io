# LeanBridge 0.2.0

[Open the web app](https://bozhang9511.github.io/leanbridge/) · [FLT](https://bozhang9511.github.io/leanbridge/#flt-expanded) · [abc](https://bozhang9511.github.io/leanbridge/#abc)

On iPhone or iPad, open the app in Safari. Use Share → Add to Home Screen to keep a shortcut. The first example already includes a proof. Tap **Decode** to turn all four numbers back into a proof term. Change the last number to 1 to see the equation check fail.

## What works

A partial compiler from Lean 4 propositions to ordinary polynomial systems over the natural numbers. It includes a proof encoder, proof decoder, exact polynomial evaluator and examples for Lean 4.24.0 and Mathlib v4.24.0.

**The general reduction is unfinished.** The native frontend reads Lean terms with Mathlib. The polynomial backend handles the cases in the table below. There is no translation of Lean's kernel or elaborator into the two-stack machine. An arbitrary proposition can yield `Unknown`. There is no general near-linear time guarantee.

| Route | What the compiler receives | Meaning of a solution |
| --- | --- | --- |
| Natural arithmetic | A Lean proposition with leading natural existentials and a supported arithmetic body | The first coordinates are the actual witnesses. No proof search is needed for compilation. |
| Checked equivalence | A goal, an arithmetic goal and a Lean proof of their equivalence | A witness for the arithmetic goal, transported back by Lean |
| Machine acceptance | A two-stack program and its first input | A second input and an exact accepting time. Both can be arbitrarily large. |
| Certificate | A Lean proposition and a portfolio of candidate proofs and refutations | The UTF-8 code of a proof already checked by Lean, or no solution following a checked refutation |

## Mobile and Mathlib

The browser uses exact integer arithmetic for a subset of natural-number syntax. It accepts a tuple or a list of witnesses and checks the arithmetic. It does not run Lean or check tactic text. Proof codes in the gallery come from a native Lean run before publication. **Open in Lean** sends the displayed source to the external Lean editor. **Save Lean file** keeps a local copy. The online editor can use a different Mathlib version. The source in `examples/Mobile.lean` combines the exports from the 12 presets and has been checked with the pinned toolchain.

Type `FLT` or `abc` to see the corresponding statement. Both full statements type-check in Mathlib. Neither has a proof-equivalent polynomial system here. For FLT, the separate [counterexample](https://bozhang9511.github.io/leanbridge/#ce) system models the **negation**. Lean checked that the displayed existential is equivalent to the negation. The 85 polynomial equations use an experimental exponentiation construction whose correctness has not been formalized in Lean. FLT for exponents 3 and 4 and the abc example with radical 6 have individual checked certificates. The interactive abc calculator is for exploring particular triples.

The GitHub Pages directory contains the web files and the native code in `_native/`. Run the commands below from `_native/`. The downloadable archive places the web files under `docs/` alongside the Python package. The archive also includes the larger generated machine examples, which can be recreated with `make_examples.py`.

## Run it

Use Python 3.10 or newer. The Python code needs only the standard library. Exact validation of the saved examples works without Lean.

~~~sh
python3 -m leanbridge verify examples/triangle.json examples/triangle.solution.json
python3 -m leanbridge verify examples/square.json examples/square.solution.json
~~~

For native checks install Lean 4.24.0 with Elan. From this directory use the included Lake configuration to fetch the pinned Mathlib release, or run with the corresponding Lean binary on PATH and a preconfigured LEAN_PATH. The test run here used the latter method with official Lean binaries and the Mathlib cache. Dependency downloads are separate from this archive.

~~~sh
lake update
lake exe cache get
lake env python3 -m leanbridge statement FLT
lake env python3 -m leanbridge statement abc
lake env python3 -m leanbridge compile examples/triangle.goal -o goal.json
lake env python3 -m leanbridge encode goal.json examples/triangle.proof -o solution.json
python3 -m leanbridge verify goal.json solution.json
lake env python3 -m leanbridge decode goal.json solution.json -o proof.term
~~~

If only Lean is installed, use `python3 -m leanbridge compile examples/triangle.goal --core -o goal.json`. Then call `encode`, `verify` and `decode` without the Lake prefix. The compiled artifact remembers the prelude.

**Trust boundary.** Use only trusted Lean sources, preludes, imports and compiler artifacts. Lean macros and tactics can run arbitrary code. The subprocess is not a sandbox. The decoder can invoke Lean on text from the artifact. Use the arithmetic-only `verify` command to check a numeric solution against a known system.

## A direct example

The file `examples/triangle.goal` contains one term.

~~~lean
∃ x y : Nat, x^2 + y^2 = 25 ∧ 0 < x ∧ x < y
~~~

The system has four natural coordinates in the order `x, y, u, v`. Its three equations are

\[
25 - x^2 - y^2 = 0,\qquad x-1-u = 0,\qquad y-x-1-v = 0.
\]

Lean accepts the original tactic proof.

~~~lean
by
  refine ⟨3, 4, ?_⟩
  decide
~~~

The encoder returns `[3,4,2,0]`. The decoder emits `⟨0x3, 0x4, by decide⟩`. Every satisfying assignment gives a proof, including solutions obtained independently. The proof need not have the same source spelling as the original.

## Python API

Use the optional `Session` context on Linux to load Mathlib once. Leave out the context to run each Lean invocation in its own process. A session reuses only jobs with exactly the same prelude. It supports sequential use. Checked declarations are rolled back between jobs. IO and mutable metaprogram state are shared.

~~~python
from leanbridge import Session, compile_goal, encode, verify, decode

with Session():
    a = compile_goal("∃ x y : ℕ, x^2 + y^2 = 25 ∧ 0 < x ∧ x < y")
    xs = encode(a, "⟨3, 4, by norm_num⟩")
    assert verify(a["system"], xs)
    print(decode(a, xs))
~~~

The Lean syntax interface accepts a single closed proposition term, a single proof term such as `by ...`, and a separate trusted prelude. The prelude can provide imports, definitions, namespaces, notation and options, including user macros. The driver imports `Lean` first. It sets synchronous elaboration, enables kernel checking, and disables implicit creation of unbound variables. Write binders explicitly. A complete theorem declaration is a Lean command, so use its proposition and proof as separate inputs.

For interactive use, `check(goal, proofs, prelude)` checks a batch of candidates. `check_many` accepts a list of goal and proof-list pairs. The verifier compares each checked theorem type to the independently elaborated goal and inspects the transitive axiom dependencies. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The tests reject `sorry`, `admit`, `native_decide` and a theorem derived from an unapproved axiom.

## Compiler routes

### Natural arithmetic

Use `mode="natural"` to force this path. Auto mode tries it first for inputs containing `∃` or `exists`. The exporter recognizes the standard operations on natural numbers after elaboration. It accepts leading existential binders, natural constants and variables, addition, multiplication, literal nonnegative powers, equality, order, conjunction and disjunction. A definitionally different overloaded operation is unsupported. The exponent must be a literal. This fragment excludes subtraction, quantifier alternation and arbitrary definitions.

Repeated squaring implements powers. Every inequality receives a nonnegative slack. A conjunction can use two rows, or a sum of squared residuals inside a branch. A disjunction uses the product of the two residuals. Intermediate products are split to keep degree at most two. Auxiliary signed values are differences of naturals. The row evaluator uses exact integer arithmetic.

The encoder first tries to expose `Exists.intro` arguments by reduction. An opaque proof can prevent extraction. By default the high-level encoder then requires a separate successful Lean check before it enumerates tuples of witnesses in order of increasing sum. This search is unbounded, can be extremely slow, and assumes soundness for the relevant existential statements. Pass `search=False` or `--no-search` to disable it. The search can return different witnesses.

### Checked equivalence

The user can give Lean a reduction to the arithmetic fragment. For example, divisibility has the following direct reduction.

~~~python
from leanbridge import via_equivalence, encode, decode
a = via_equivalence("(5 : Nat) ∣ 30", "∃ n : Nat, 30 = 5*n",
                    "Iff.rfl", prelude="")
assert encode(a, "⟨6, rfl⟩") == [6]
print(decode(a, [6]))
~~~

On the command line supply `--via NAT_GOAL_FILE IFF_PROOF_FILE`. The compiler checks the equivalence in Lean. The forward map supplies the existential proof and the backward map builds a fresh proof of the requested proposition.

### Two-stack acceptance

~~~python
from leanbridge import encode, decode, verify
from leanbridge.acceptance import compile_acceptance, replay_acceptance
from leanbridge.tracer import E, KEEP, POP, ACCEPT

m = {(0,E,E): (ACCEPT,KEEP,KEEP), (0,E,1): (0,KEEP,POP)}
a = compile_acceptance(m, 1, prelude="")
x = encode(a, "⟨7, 3, by decide⟩")
assert verify(a["system"], x)
print(decode(a, x))
y = encode(a, "⟨4095, 12, by decide⟩")
assert replay_acceptance(a, y)
print(decode(a, y))
~~~

This function takes a transition table and first input. It generates the corresponding Lean proposition with the interpreter in `Acceptance.lean` and the system at the same time. Its API does not parse an arbitrary occurrence of a machine proposition in a source file. The proposition is `∃ y t : Nat, LeanBridgeMachine.accepts table input y t = true`. The compiled system includes no fixed limit on `y` or `t`. In the example, the second stack consists of any finite number of ones. The machine pops one per step and accepts on the next step. The operational semantics and stack representation are in `tracer.py`. The host and Lean tables differ by a documented field offset of one.

The default adaptive backend emits one fixed system with three branches. Natural selectors sum to one and activate a short direct trace, a packed tableau, or a sorted log of stack accesses. All three expose the same input and acceptance time. The encoder estimates the sizes before building the assignment. The short branch uses a width derived from the first input. No externally supplied verification budget is needed. The combined equations have degree at most three. Use `backend="log"` for the memory log alone or `backend="tableau"` for the original backend. With automatic backend selection, `fast=False` selects the log alone.

`examples/short.json` and `examples/long.json` are identical. The short example includes an expanded assignment. The long example includes a compact arithmetic graph. The arithmetic research backend relies on packed lanes, elliptic height constraints, Pell recurrences, Padé approximants and Chinese remaindering. Its derivations have not been formally verified. Tests cover individual components, reduced fixtures, numerical evaluation of the short path, and regeneration of the canonical unrestricted graph. A complete numerical evaluation of the unrestricted graph is impractical even on these examples.

### Certificate mode

If the goal is outside the direct fragment, the default portfolio tries proofs including `decide`, `simp`, `omega`, `ring`, `norm_num` and `grind`. It tries inexpensive refutations before the more costly `exact?` search. It stops at the first checked success. If nothing succeeds it raises `Unknown`. An inconclusive search never produces an empty solution set.

For a checked proof `p`, the default output equation is `z = code(p)`. The code prefixes the UTF-8 bytes with one byte of value 1 and interprets the result as an unsigned big-endian integer. A checked refutation gives the inconsistent equation `-1 = 0` under the assumption of Lean consistency. For an explicit list of candidates, nonnegative selector coordinates summing to 1 select exactly one accepted proof. A supplied proof outside the list is checked in Lean and mapped to a checked representative. Decoding returns that representative. There is no claim that the polynomial checks the correctness of arbitrary proof text.

The `square` example uses this route. The proof in the equation was obtained from the statement alone. You can also add `--candidate FILE` or `--refutation FILE` at compilation. Those inputs provide additional information beyond the goal and can make the certificate route succeed on harder Mathlib statements.

## Artifact format and validation

The field `artifact["system"]` contains only a variable count and a list of rows. Each row sums to zero. A term `[c,i,j]` means the signed coefficient `c` multiplied by the variables at indices `i` and `j`. Repeated indices give powers. A singleton `[c]` is a constant. All variables start at index zero and range over natural numbers including zero. `leanbridge.files.load` and `save` round-trip the JSON format. Integers with more than 53 magnitude bits use a one-key object with key `$hex`.

The natural, equivalence and certificate encoders return lists of natural numbers. Machine assignments use a list of integer expression nodes and output references. The graph supports signed literals, addition, subtraction, multiplication, absolute value, floor division and remainder with a positive divisor. These operations only describe the proposed solution. No such operations occur in the equations.

| Operation | Validation |
| --- | --- |
| `verify(system, x)` | Independently evaluates all polynomial rows. Graph evaluation raises `OverflowError` above the default per-node cap of one million bits. |
| `decode(a, x)` | Checks the assignment and replays the reconstructed term in Lean. If numerical expansion exceeds the cap on a machine graph, it requires exact canonical regeneration. |
| `decode_promised(a, x)` | Reads exposed coordinates only. Requires a valid dense solution or a canonical compact solution. |
| `replay_acceptance(a, x)` | Compares the graph and equations to the deterministic generator. It cannot catch an error shared by the generator and replay. |

A trusted artifact, a fixed environment and a sound kernel are assumed. Negative conclusions based on refutations also assume consistency. The direct existential and machine routes use soundness for closed existential statements over natural numbers. Very large valid inputs can exceed Lean's heartbeat, recursion, memory or numeral limits. A timeout is a host error. It does not change the equations.

## Test and benchmark

~~~sh
lake env python3 -m unittest discover -v
LEANBRIDGE_LARGE_TESTS=1 lake env python3 -m unittest discover -v
lake env python3 bench.py
lake env python3 make_examples.py
lake env python3 build_catalog.py
node --test tests/*.cjs
lake env lean examples/Mobile.lean
~~~

The second command includes full expansion of an isolated elliptic height certificate and four power equations at a feasible scalar. The benchmark uses Linux named pipes for the shared Lean session. See `timings.txt` and `tests.txt` for the recorded run. The ordinary one-shot entry points do not require named pipes.

## Time and space costs

* The direct arithmetic compiler traverses the exported expression tree and uses a logarithmic number of products per literal exponent. It keeps bounded-degree intermediate equations. A guarantee for source elaboration or for the bit lengths of all intermediate integers would require separate assumptions. In particular, a short exponent literal can require a huge result.
* A promised solution exposes its proof code or witnesses first. Extraction costs the time to read them and print the proof. The default decoder also pays for arithmetic validation and Lean checking. Parsing an entire JSON file costs at least its byte size.
* Certificate compilation pays for native proof search. Its linear equations are cheap because Lean has already found a proof. A single successful search says nothing about the running time on other goals.
* A tableau packs every step at the maximum stack width of the run. Its width can grow quadratically. The alternative memory log records individual stack operations and routes them by address and time with a Beneš network. For a fixed program the goal is quasi-linear **compact graph size** in the step count plus input bit lengths. This measure counts expression nodes. It excludes materializing the represented integers, Python big-integer overhead, and checking Lean proofs. The tests include a 131,072-step branch selection and small numerical checks with simplified arithmetic. They do not expand the full large graph.
* There is no general polynomial-time bound for opaque-witness recovery or proof search. No end-to-end near-linear bound has been established for unrestricted Lean.

The source under `leanbridge/` includes all Lean drivers and the Python polynomial emitter. In the downloadable archive the `notes/` directory contains earlier mathematical background for the unbounded gadgets. Those notes describe some algorithms beyond what the software implements. This README and the executable tests describe the implemented scope.

