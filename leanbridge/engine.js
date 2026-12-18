/* LeanBridge mobile arithmetic. Standalone, no network or code evaluation.
 * Uses the same sparse row layout and wire order as leanbridge/diophantine.py.
 * This is an arithmetic parser and witness extractor, not Lean elaboration.
 */
(function (global) {
  "use strict";

  // Resource limits apply to this browser implementation, never to the
  // meaning of an emitted row. Reject oversized inputs instead of truncating.
  const MAX_CHARS = 32768, MAX_TOKENS = 4096, MAX_DEPTH = 128;
  const MAX_VARS = 2048, MAX_TERMS = 24576, MAX_BITS = 16384;
  const LIMIT = 1n << BigInt(MAX_BITS);
  const NAT = new Set(["Nat", "ℕ"]);
  const NUM = /^(?:0[xX][\da-fA-F]+|\d+)$/;
  const IDENT = /^[\p{ID_Start}_][\p{ID_Continue}'₀-₉]*$/u;
  const BAD_NAMES = new Set(["_", "by", "fun", "def", "theorem", "let", "exists", "Nat", "ℕ"]);
  const PRECEDENCE = new Map([
    ["∨", 1], ["∧", 2],
    ["=", 3], ["<", 3], [">", 3], ["<=", 3], [">=", 3], ["≤", 3], ["≥", 3],
    ["+", 4], ["*", 5], ["^", 6]
  ]);

  function fail(message) { throw new Error(message); }
  function checkText(text) {
    if (typeof text !== "string") fail("Expected text.");
    if (text.length > MAX_CHARS) fail("This input exceeds the mobile text limit.");
  }
  function bounded(n) {
    if (n >= LIMIT || n <= -LIMIT) fail("This calculation exceeds the 16,384-bit mobile limit.");
    return n;
  }
  function literal(t) {
    if (!NUM.test(t)) fail("Enter a nonnegative integer in decimal or hexadecimal.");
    if (t.length > 5000) fail("This numeral exceeds the mobile text limit.");
    return bounded(BigInt(t));
  }
  function natural(x) {
    if (typeof x === "bigint" && x >= 0n) return bounded(x);
    if (typeof x === "number" && Number.isSafeInteger(x) && x >= 0) return BigInt(x);
    if (typeof x === "string") return literal(x);
    fail("Use natural numbers. Enter large numbers as text to keep every digit.");
  }

  function tokenize(text) {
    checkText(text);
    const re = /\s+|0[xX][\da-fA-F]+|\d+|[\p{ID_Start}_][\p{ID_Continue}'₀-₉]*|<=|>=|\?_+|./gu;
    const tokens = [];
    for (const match of text.matchAll(re)) {
      if (!/^\s/.test(match[0])) tokens.push(match[0]);
      if (tokens.length > MAX_TOKENS) fail("Too many symbols for the mobile parser.");
    }
    return tokens;
  }

  // Pratt parsing handles parentheses around arithmetic and propositions
  // without backtracking. A node is either a Nat expression or a proposition.
  class Parser {
    constructor(text) {
      this.tokens = tokenize(text);
      this.pos = 0;
      this.names = [];
      this.index = new Map();
    }
    peek() { return this.tokens[this.pos] || ""; }
    take(token) {
      if (this.peek() !== token) return false;
      this.pos++;
      return true;
    }
    expect(token) {
      if (!this.take(token)) fail("Expected “" + token + "” " + this.where() + ".");
    }
    where() {
      return this.peek() ? "at “" + this.peek() + "”" : "at the end of the input";
    }
    end() {
      if (this.peek()) fail("Unexpected symbol " + this.where() + ".");
    }
    type() {
      if (!NAT.has(this.peek())) fail("The mobile compiler supports only Nat or ℕ.");
      this.pos++;
    }
    bindGroup() {
      const initial = this.names.length;
      while (IDENT.test(this.peek()) && !BAD_NAMES.has(this.peek())) {
        const name = this.tokens[this.pos++];
        if (this.index.has(name)) fail("Use a distinct name for each witness.");
        if (this.names.length >= 128) fail("Too many witnesses for the mobile compiler.");
        this.index.set(name, this.names.length);
        this.names.push(name);
      }
      if (initial === this.names.length) fail("Expected a witness name after ∃.");
      if (this.take(":")) this.type();
    }
    goal() {
      if (!this.peek()) fail("Enter a proposition first.");
      while (this.take("∃") || this.take("exists")) {
        if (this.peek() === "(") {
          do {
            this.expect("(");
            this.bindGroup();
            this.expect(")");
          } while (this.peek() === "(");
        } else this.bindGroup();
        this.expect(",");
      }
      const body = this.expr();
      this.end();
      if (!body.prop) fail("Enter an equality, an inequality or a combination of them.");
      return body;
    }
    expr(min = 1, depth = 0) {
      if (depth > MAX_DEPTH) fail("Too many nested parentheses or operators.");
      const start = this.peek();
      let left;
      if (this.take("(")) {
        left = this.expr(1, depth + 1);
        if (this.take(":")) {
          if (left.prop) fail("A proposition cannot be annotated as a natural number.");
          this.type();
        }
        this.expect(")");
      } else if (NUM.test(start)) {
        this.pos++;
        left = {op: "lit", n: literal(start), depth: 1};
      } else if (this.index.has(start)) {
        this.pos++;
        left = {op: "var", i: this.index.get(start), depth: 1};
      } else {
        if (start === "∀" || start === "forall" || start === "¬")
          fail("This statement needs a broader Lean checker. Mobile arithmetic accepts existential witnesses and direct comparisons.");
        fail("Expected a natural number or a bound variable " + this.where() + ".");
      }
      while (PRECEDENCE.get(this.peek()) >= min) {
        const op = this.tokens[this.pos++];
        const p = PRECEDENCE.get(op);
        const right = this.expr(p + (p === 1 || p === 2 || p === 6 ? 0 : 1), depth + 1);
        if (p < 3 ? (!left.prop || !right.prop) : (left.prop || right.prop)) {
          fail(p < 3 ? "Use ∧ and ∨ between comparisons." : "A comparison or arithmetic operator needs two natural numbers.");
        }
        if (op === "^") {
          if (right.op !== "lit") fail("Use a fixed natural numeral as the exponent.");
          if (right.n >> 256n) fail("The exponent exceeds the mobile bit limit.");
        }
        const height = 1 + Math.max(left.depth, right.depth);
        if (height > MAX_DEPTH) fail("The expression is too deep for the mobile compiler.");
        left = {op, a: left, b: right, prop: p <= 3, depth: height};
      }
      return left;
    }
  }

  // Monomial keys are lexicographically ordered and collision-free for
  // constants, singleton variables and sorted pairs within MAX_VARS.
  const BASE = MAX_VARS + 1;
  const addTerm = (p, key, c) => {
    const value = bounded((p.get(key) || 0n) + c);
    if (value === 0n) p.delete(key); else p.set(key, value);
  };
  function addMaps(a, b, sign) {
    const out = new Map(a);
    for (const [k, c] of b) addTerm(out, k, sign * c);
    return out;
  }
  function product(a, b) {
    const out = new Map();
    for (const [i, x] of a) for (const [j, y] of b) {
      const k = i === 0 || j === 0 ? i + j : Math.min(i, j) + Math.max(i, j) / BASE;
      addTerm(out, k, x * y);
    }
    return out;
  }
  function terms(p) {
    return Array.from(p.keys()).sort((a,b) => a-b).map(k => {
      const c = p.get(k);
      if (k === 0) return [c];
      const i = Math.floor(k / BASE) - 1;
      return k % BASE ? [c, i, k % BASE - 1] : [c, i];
    });
  }
  function expression(p, nonnegative) {
    let quadratic = false;
    for (const k of p.keys()) if (k % BASE) { quadratic = true; break; }
    return {p, nonnegative, quadratic};
  }
  function constant(n) { return expression(n ? new Map([[0, n]]) : new Map(), n >= 0n); }

  // Plans contain exactly the operations needed to fill auxiliary wires.
  // They never replace the polynomial equations in rows.
  const plans = new WeakMap();
  function compile(text) {
    const parser = new Parser(text);
    const body = parser.goal();
    const plan = [], rows = [], names = parser.names.slice();
    let variables = 0, termCount = 0;
    function fresh() {
      if (variables >= MAX_VARS) fail("Too many variables for the mobile compiler.");
      variables++;
      return expression(new Map([[variables * BASE, 1n]]), true);
    }
    const xs = names.map(fresh);
    function emit(p) {
      if (!p.size) return;
      termCount += p.size;
      if (termCount > MAX_TERMS) fail("This polynomial system exceeds the mobile size limit.");
      rows.push(terms(p));
    }
    function wire(x, slack = false) {
      const w = fresh();
      const signed = !slack && !x.nonnegative;
      if (signed) {
        const minus = fresh();
        w.nonnegative = false;
        w.p = addMaps(w.p, minus.p, -1n);
      }
      plan.push({signed, slack, row: terms(x.p)});
      if (!slack) emit(addMaps(w.p, x.p, -1n));
      return w;
    }
    function calc(op, x, y) {
      const nn = op !== "-" && x.nonnegative && y.nonnegative;
      if (op === "*") {
        if (x.quadratic) {
          const same = x === y;
          x = wire(x);
          if (same) y = x;
        }
        if (y.quadratic) y = wire(y);
      }
      const p = op === "*" ? product(x.p, y.p) : addMaps(x.p, y.p, op === "+" ? 1n : -1n);
      const value = expression(p, nn);
      return p.size > 8 ? wire(value) : value;
    }
    function power(x, n) {
      if (n === 0n) return constant(1n);
      if (n > 2n && (x.p.size === 0 || (x.p.size === 1 && x.p.has(0)))) x = wire(x);
      let z = x;
      for (const bit of n.toString(2).slice(1)) {
        z = calc("*", z, z);
        if (bit === "1") z = calc("*", z, x);
      }
      return z;
    }
    function arith(t) {
      if (t.op === "lit") return constant(t.n);
      if (t.op === "var") return xs[t.i];
      if (t.op === "^") return power(arith(t.a), t.b.n);
      return calc(t.op, arith(t.a), arith(t.b));
    }
    function residual(t) {
      if (t.op === "∧") return calc("+", power(residual(t.a), 2n), power(residual(t.b), 2n));
      if (t.op === "∨") return calc("*", residual(t.a), residual(t.b));
      const reverse = t.op === ">" || t.op === "≥" || t.op === ">=";
      let d = calc("-", arith(reverse ? t.a : t.b), arith(reverse ? t.b : t.a));
      if (t.op === "=") return d;
      if (t.op === "<" || t.op === ">") d = calc("-", d, constant(1n));
      return calc("-", d, wire(d, true));
    }
    function requireFormula(t) {
      if (t.op === "∧") { requireFormula(t.a); requireFormula(t.b); }
      else emit(residual(t).p);
    }
    requireFormula(body);
    const model = {names, variables, rows};
    plans.set(model, plan);
    return model;
  }

  function parseList(source) {
    if (Array.isArray(source)) {
      if (source.length > MAX_VARS) fail("Too many entries in the assignment.");
      return Array.from(source, natural);
    }
    checkText(source);
    let text = source.trim();
    if (text.startsWith("[") || text.startsWith("(")) {
      if (text[text.length - 1] !== (text[0] === "[" ? "]" : ")")) fail("Close the assignment list.");
      text = text.slice(1,-1).trim();
    }
    if (!text) return [];
    const items = text.split(",");
    if (items.length > MAX_VARS) fail("Too many entries in the assignment.");
    return items.map(part => {
      const t = part.trim();
      return literal(t.length >= 2 && t[0] === '"' && t[t.length - 1] === '"' ? t.slice(1,-1) : t);
    });
  }
  function formatList(xs) { return "[" + xs.map(x => natural(x).toString()).join(", ") + "]"; }

  function evalInput(t) {
    if (t.prop) fail("Each witness must be a natural number.");
    if (t.op === "lit") return t.n;
    const x = evalInput(t.a);
    if (t.op === "^") {
      if (t.b.n === 0n) return 1n;
      if (x < 2n) return x;
      if (t.b.n >= BigInt(MAX_BITS)) fail("That witness power is too large for mobile.");
      let z = x;
      for (const bit of t.b.n.toString(2).slice(1)) {
        z = bounded(z * z);
        if (bit === "1") z = bounded(z * x);
      }
      return z;
    }
    const y = evalInput(t.b);
    return bounded(t.op === "*" ? x * y : x + y);
  }

  function witnesses(source, count) {
    if (Array.isArray(source)) return parseList(source);
    checkText(source);
    const text = source.trim();
    if (/^(?:\[|\(|\d)/u.test(text) || text === "") return parseList(text);
    const p = new Parser(text);
    // Accept a small, explicit set of proof shapes. No tactic is executed.
    function closingTactic() {
      if (!p.take("decide") && !p.take("norm_num") && !p.take("rfl") && !p.take("omega"))
        fail("Use a tuple with literal witnesses and “by decide”, or paste a list of numbers.");
    }
    if (!count) {
      p.take("by");
      closingTactic();
      p.end();
      return [];
    }
    let refine = false;
    if (p.take("by")) {
      if (!p.take("exact")) { p.expect("refine"); refine = true; }
    }
    const result = [];
    let open = 0;
    if (!p.take("⟨")) fail("Enter a list of natural numbers or a Lean witness tuple.");
    open++;
    for (let i = 0; i < count; ++i) {
      if (i) {
        p.expect(",");
        if (p.take("⟨")) open++;
      }
      result.push(evalInput(p.expr()));
    }
    if (p.take(",")) {
      if (refine) p.expect("?_");
      else if (p.take("by")) closingTactic();
      else p.expect("rfl");
    } else if (refine) fail("Expected a proof hole in the refine tuple.");
    while (open-- > 0) p.expect("⟩");
    if (refine) { p.take(";"); closingTactic(); }
    p.end();
    return result;
  }

  function evaluate(row, xs) {
    let sum = 0n;
    for (const term of row) {
      let t = term[0];
      for (let j = 1; j < term.length; ++j) t *= xs[term[j]];
      sum += t;
    }
    return sum;
  }
  function verify(model, xs) {
    if (!Array.isArray(xs) || xs.length !== model.variables || xs.length > MAX_VARS) return false;
    for (const x of xs) if (typeof x !== "bigint" || x < 0n || x >= LIMIT) return false;
    return model.rows.every(row => evaluate(row, xs) === 0n);
  }
  function encode(model, source) {
    const plan = plans.get(model);
    if (!plan) fail("Compile the statement again before filling its auxiliary variables.");
    const xs = witnesses(source, model.names.length);
    if (xs.length !== model.names.length) {
      if (xs.length === model.variables && verify(model, xs)) return xs;
      fail("Expected " + model.names.length + " witness values in binder order.");
    }
    for (const step of plan) {
      const x = bounded(evaluate(step.row, xs));
      xs.push(step.signed || step.slack ? (x > 0n ? x : 0n) : x);
      if (step.signed) xs.push(x < 0n ? -x : 0n);
    }
    if (!verify(model, xs)) fail("These numbers do not satisfy the proposition.");
    return xs;
  }
  function decode(model, xs) {
    if (!verify(model, xs)) fail("This assignment does not satisfy every polynomial over the natural numbers.");
    if (!model.names.length) return "by decide";
    return "⟨" + xs.slice(0, model.names.length).join(", ") + ", by decide⟩";
  }
  function stringify(model) {
    return JSON.stringify({variables: model.variables, rows: model.rows}, (_, value) => {
      if (typeof value !== "bigint") return value;
      const magnitude = value < 0n ? -value : value;
      if (magnitude < 9007199254740992n) return Number(value);
      return {$hex: (value < 0n ? "-0x" : "0x") + magnitude.toString(16)};
    });
  }
  global.BridgeEngine = Object.freeze({compile, encode, verify, decode, parseList, formatList, stringify});
})(globalThis);
