// Run from the project root with node --test tests/engine.test.cjs.
const assert = require("node:assert/strict");
const test = require("node:test");
require(require("node:fs").existsSync(__dirname+"/../docs/engine.js") ? "../docs/engine.js" : "../../engine.js");
const {compile, encode, decode, verify, parseList, formatList, stringify} = globalThis.BridgeEngine;

test("triangle reproduces the four-variable native system and both proof styles", () => {
  const model = compile("∃ x y : ℕ, x^2 + y^2 = 25 ∧ 0 < x ∧ x < y");
  assert.deepEqual(model.names, ["x", "y"]);
  assert.deepEqual(JSON.parse(stringify(model)), {variables: 4, rows: [
    [[25],[-1,0,0],[-1,1,1]], [[-1],[1,0],[-1,2]], [[-1],[-1,0],[1,1],[-1,3]]
  ]});
  const xs = [3n,4n,2n,0n];
  for (const source of [
    [3,4], xs, "(3,4)", "[3,4,2,0]", "3, 4", "⟨3,4⟩", "⟨0x3, 0x4, by decide⟩",
    "⟨1 + 2, ⟨2^2, by norm_num⟩⟩", "by exact ⟨(3 : Nat),4, by decide⟩",
    "by\n  refine ⟨3, 4, ?_⟩\n  decide"
  ]) assert.deepEqual(encode(model, source), xs);
  assert.equal(decode(model, xs), "⟨3, 4, by decide⟩");
  for (const bad of [[], [3n,4n], [3n,4n,2n,1n], [4n,3n,3n,-2n], [3,4,2,0]]) {
    assert.equal(verify(model,bad), false);
    assert.throws(() => decode(model,bad));
  }
  for (const bad of ["[3,5]", "⟨4,3, by decide⟩", "⟨3,4,by sorry⟩", "⟨3,4,by decide⟩ #eval 1"])
    assert.throws(() => encode(model,bad));
});

test("witnesses use binder order across parenthesized and nested binders", () => {
  const model = compile("∃ (a b : Nat) (γ : ℕ), ∃ x₄ : ℕ, (a + b) * γ = x₄ ∧ x₄ >= 6 ∧ x₄ > 4 ∧ a <= 3");
  assert.deepEqual(model.names,["a", "b", "γ", "x₄"]);
  const x = encode(model,"[1, 2, 3, 9]");
  assert.deepEqual(x,[1n, 2n, 3n, 9n, 3n, 4n, 2n]);
  assert.deepEqual(encode(model,decode(model,x)),x);
});

test("conjunction and disjunction impose exact inequalities, even in unused branches", () => {
  const model = compile("∃ x y : Nat, (x < y ∧ y^4 = 81) ∨ y ≤ 1");
  assert.ok(model.rows.every(row => row.every(term => term.length <= 3)));
  for (let i=0;i<8;i++) for(let j=0;j<8;j++) {
    const xs = [i,j];
    if ((i < j && j === 3) || j <= 1) {
      const sol = encode(model,xs);
      assert.equal(verify(model,sol),true);
      assert.deepEqual(encode(model,decode(model,sol)),sol);
    } else assert.throws(() => encode(model,xs));
  }
});

test("closed arithmetic and precedence", () => {
  const a = compile("(2 : Nat) + 3 * 4 = 14 ∨ 1 = 2 ∧ 1 = 0");
  assert.equal(decode(a,encode(a,"by decide")), "by decide");
  assert.throws(() => encode(compile("2 + 2 = 5"), "by decide"));
  assert.deepEqual(encode(compile("0^0 = 1"),[]),[]);
  const m = compile("∃ a : ℕ, a^4 = 81");
  assert.deepEqual(encode(m,[3]),[3n,9n]);
  assert.throws(() => encode(m,[4]));
  assert.equal(verify(m, [3n,8n]),false);
});

test("integers round-trip past the safe Number range", () => {
  const n = 2n ** 200n + 1n;
  const a = compile("∃ x : ℕ, x = " + n);
  const xs = encode(a, "[" + n + "]");
  assert.equal(xs[0], n);
  assert.deepEqual(parseList(formatList(xs)), xs);
  assert.deepEqual(parseList('["0x20", 0]'), [32n,0n]);
  assert.deepEqual(JSON.parse(stringify(a)).rows[0][0], [{$hex:"0x"+n.toString(16)}]);
  assert.throws(() => encode(a, [Number(n)]));
});

test("unsupported syntax and oversized calculations are rejected", () => {
  for (const input of [
    "", "∃ n : Int, n = 1", "∃ a : Nat, b = 1", "∃ x x : ℕ, x = 1",
    "∀ x : Nat, x = x", "1 + 2", "1 < 2 < 3", "1 = 1 ∨ 2", "∃ x : Nat, x^x = 2",
    "∃ a : Nat, (a = 2", "1 = 1 #eval 5", "1 = 1; foo()", "1 = 1 /- comment",
    "1".repeat(40000), "(".repeat(200)+"1".repeat(3)+")".repeat(200)+" = 1"
  ]) assert.throws(() => compile(input), input.slice(0,60));
  for (const input of ["[1.2]", "[-5]", "[1,]", "[1e8]", "[0x]", [NaN], [true]])
    assert.throws(() => parseList(input));
  const large=compile("∃ x : ℕ, x^1000000 = 2");
  assert.ok(large.variables < 50);
  assert.throws(() => encode(large,[2]), /bit mobile limit/);
});

// Run this cross-check with the pinned Mathlib environment, for example
// LEANBRIDGE_NATIVE_TESTS=1 lake env node --test tests/engine.test.cjs
if (process.env.LEANBRIDGE_NATIVE_TESTS === "1") {
  test("native Lean and Mathlib replay five mobile-generated terms", () => {
    const cases = [
      ["∃ x y : ℕ, x^2 + y^2 = 25 ∧ 0 < x ∧ x < y", [3,4]],
      ["∃ (a b : Nat) (γ : ℕ), ∃ x₄ : ℕ, (a + b) * γ = x₄ ∧ x₄ >= 6 ∧ x₄ > 4 ∧ a <= 3", [1,2,3,9]],
      ["∃ x y : Nat, (x < y ∧ y^4 = 81) ∨ y ≤ 1", [2,3]],
      ["(2 : Nat) + 3 * 4 = 14 ∨ 1 = 2 ∧ 1 = 0", []],
      ["∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a^2 + b^2 = c^2", [5,12,13]]
    ];
    const jobs = cases.map(([g, xs]) => {
      const m = compile(g);
      return [g, [decode(m, encode(m, xs))]];
    });
    const result = require("node:child_process").execFileSync("python3", ["-c",
      "import json,sys; from leanbridge import check_many; print(json.dumps(check_many(json.load(sys.stdin))))"
    ], {input: JSON.stringify(jobs), cwd: require("node:path").resolve(__dirname, ".."), encoding: "utf8"});
    assert.deepEqual(JSON.parse(result), jobs.map(() => [true]));
  });
}
