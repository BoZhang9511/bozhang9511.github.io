-- Appended to the trusted user prelude. No textual parsing of mathematical notation.
set_option Elab.async false
set_option debug.skipKernelTC false
set_option autoImplicit false

namespace LeanBridgeNatExport
open Lean Meta

def lit (n : Nat) : Json := Json.arr #[toJson "lit", toJson n]
def node (op : String) (a b : Json) : Json := Json.arr #[toJson op, a, b]

-- Restrict overloaded arithmetic and comparisons to the standard Nat instances.
-- In particular, the names HAdd.hAdd and OfNat.ofNat alone would not suffice.
def literal? (e : Expr) : MetaM (Option Nat) := do
  if let some n := getRawNatValue? e then return some n
  let_expr OfNat.ofNat _ n i ← e | return none
  unless ← isInstOfNatNat i do return none
  return getRawNatValue? n

-- Mathlib may supply a different typeclass path for the same operation.
-- Compare the closed binary function in the kernel, before applying arguments.
def sameOp (e : Expr) (op : Name) : MetaM Bool := do
  let f := e.appFn!.appFn!
  if f.hasLooseBVars || f.hasFVar then return false
  return Lean.Kernel.isDefEqGuarded (← getEnv) {} f (mkConst op)

partial def arith (arity : Nat) (term : Expr) : MetaM Json := do
  let e := term.consumeMData
  let bin := fun op a b => do return node op (← arith arity a) (← arith arity b)
  let power := fun a b => do
    let some n ← literal? b | throwError "power exponent must be a natural literal"
    return node "pow" (← arith arity a) (toJson n)
  if let some n ← literal? e then return lit n
  if let .bvar i := e then
    unless i < arity do throwError "unexpected variable index"
    return Json.arr #[toJson "var", toJson (arity - i - 1)]
  match_expr e with
  | Nat.zero => return lit 0
  | Nat.succ a => return node "add" (← arith arity a) (lit 1)
  | Nat.add a b => bin "add" a b
  | Nat.mul a b => bin "mul" a b
  | Nat.pow a b => power a b
  | HAdd.hAdd _ _ _ i a b =>
    unless (← isInstHAddNat i) || (← sameOp e ``Nat.add) do throwError "nonstandard Nat addition"
    bin "add" a b
  | HMul.hMul _ _ _ i a b =>
    unless (← isInstHMulNat i) || (← sameOp e ``Nat.mul) do throwError "nonstandard Nat multiplication"
    bin "mul" a b
  | HPow.hPow _ _ _ i a b =>
    unless (← isInstHPowNat i) || (← sameOp e ``Nat.pow) do throwError "nonstandard Nat power"
    power a b
  | _ => throwError "unsupported arithmetic term {e}"

partial def formula (arity : Nat) (term : Expr) : MetaM Json := do
  let e := term.consumeMData
  let cmp := fun op a b => do return node op (← arith arity a) (← arith arity b)
  match_expr e with
  | And p q => return node "and" (← formula arity p) (← formula arity q)
  | Or p q => return node "or" (← formula arity p) (← formula arity q)
  | Eq α a b =>
    if α.hasLooseBVars then throwError "dependent equality type"
    unless ← isDefEq α (mkConst ``Nat) do throwError "expected equality of naturals"
    cmp "eq" a b
  | LE.le _ i a b =>
    unless (← isInstLENat i) || (← sameOp e ``Nat.le) do throwError "nonstandard Nat ordering"
    cmp "le" a b
  | LT.lt _ i a b =>
    unless (← isInstLTNat i) || (← sameOp e ``Nat.lt) do throwError "nonstandard Nat ordering"
    cmp "lt" a b
  | GE.ge _ i a b =>
    unless ← isInstLENat i do throwError "nonstandard Nat ordering"
    cmp "le" b a
  | GT.gt _ i a b =>
    unless ← isInstLTNat i do throwError "nonstandard Nat ordering"
    cmp "lt" b a
  | Nat.le a b => cmp "le" a b
  | Nat.lt a b => cmp "lt" a b
  | _ => throwError "unsupported formula {e}"

partial def describe (arity : Nat) (term : Expr) : MetaM (Nat × Json) := do
  let e := term.consumeMData
  let_expr Exists α p := e | return (arity, ← formula arity e)
  if α.hasLooseBVars then throwError "dependent binder type"
  unless ← isDefEq α (mkConst ``Nat) do throwError "expected natural binder"
  -- Preserve de Bruijn indices. Opening binders one after another by
  -- substitution would rescan the whole remaining formula each time.
  let body := match p.consumeMData with
    | .lam _ _ b _ => b
    | _ => mkApp (p.liftLooseBVars 0 1) (mkBVar 0)
  describe (arity + 1) body

partial def natWitness (x : Expr) : MetaM Nat := do
  let w ← whnf x
  if let some n := getRawNatValue? w then return n
  match_expr w with
  | Nat.zero => return 0
  | Nat.succ a => return (← natWitness a) + 1
  | _ => throwError "witness does not compute to a natural literal"

def witnesses (proof : Expr) (arity : Nat) : MetaM (Array Nat) := withTransparency .all do
  let mut out := #[]
  let mut p := proof
  for _ in [:arity] do
    let_expr Exists.intro α _ x rest ← (← whnf p)
      | throwError "proof does not expose an Exists.intro witness"
    unless ← isDefEq α (mkConst ``Nat) do throwError "expected a natural witness"
    out := out.push (← natWitness x)
    p := rest
  return out

end LeanBridgeNatExport

run_cmd do
  let some path ← IO.getEnv "LEANBRIDGE_NAT_JOB" | throwError "missing job"
  let .ok json := Lean.Json.parse (← IO.FS.readFile path) | throwError "invalid JSON"
  let .ok (goal, proof, requested) := Lean.fromJson? (α := String × Option String × Option Nat) json
    | throwError "invalid job"
  let env ← Lean.getEnv
  let parse : String → Lean.Elab.Command.CommandElabM Lean.Term := fun src => do
    let .ok t := Lean.Parser.runParserCategory env `term src
      | throwError "expected one Lean term"
    return ⟨t⟩
  let g ← parse goal
  let ns ← Lean.getCurrNamespace
  let allowed (name : Lean.Name) : Lean.Elab.Command.CommandElabM Unit := do
    unless (← Lean.collectAxioms name).all fun a =>
      a == ``Classical.choice || a == ``propext || a == ``Quot.sound do
        throwError "unapproved axiom in the goal or proof"
  -- Elaborate the goal independently, before any tactic can influence inference.
  let ref ← Lean.Elab.Term.mkFreshIdent Lean.Syntax.missing
  let refName := ns ++ ref.getId
  Lean.Elab.Command.elabCommand (← `(def $ref : Prop := $g))
  if (← get).messages.hasErrors then return
  let some (.defnInfo d) := (← Lean.getEnv).checked.get.find? refName
    | throwError "missing goal declaration"
  allowed refName
  let expr := d.value
  let value ← match proof with
    | none => pure none
    | some src => do
      let id ← Lean.Elab.Term.mkFreshIdent Lean.Syntax.missing
      let name := ns ++ id.getId
      let p ← parse src
      Lean.Elab.Command.elabCommand (← `(theorem $id : ($g : Prop) := $p))
      let checked ← Lean.getEnv
      let some (.thmInfo t) := checked.checked.get.find? name
        | throwError "missing proof declaration"
      unless Lean.Kernel.isDefEqGuarded checked {} expr t.type do
        throwError "the proof changed the expected type"
      allowed name
      pure (some t.value)
  if (← get).messages.hasErrors then return
  let result ← Lean.Elab.Command.liftTermElabM do
    let (arity, body) ← match requested with
      | none => LeanBridgeNatExport.describe 0 expr
      | some n => pure (n, Lean.Json.null)
    let values ← value.mapM fun v => LeanBridgeNatExport.witnesses v arity
    return Lean.toJson (Lean.Json.mkObj [("arity", Lean.toJson arity), ("body", body)], values)
  IO.FS.writeFile (path ++ ".result") result.compress
