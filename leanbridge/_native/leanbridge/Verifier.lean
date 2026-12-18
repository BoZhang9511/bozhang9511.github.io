-- This verifier is appended to the trusted prelude by frontend.py.
-- Synchronous elaboration makes each theorem visible in the kernel environment
-- before we compare types, traverse axioms, and restore the command state.
set_option Elab.async false
set_option debug.skipKernelTC false
set_option autoImplicit false
run_cmd do
  let some inputPath ← IO.getEnv "LEANBRIDGE_JOB"
    | throwError "missing verifier input"
  let some config := ((← IO.getEnv "LEANBRIDGE_NEG_COUNT").getD "0").toNat?
    | throwError "invalid number of refutations"
  let negCount := config / 2
  let quick := config % 2 == 1
  let input ← IO.FS.readFile inputPath
  let .ok json := Lean.Json.parse input | throwError "invalid input"
  let .ok jobs := Lean.fromJson? (α := Array (String × Array String)) json
    | throwError "malformed verifier input"
  let env ← Lean.getEnv
  let ns ← Lean.getCurrNamespace
  let refId ← Lean.Elab.Term.mkFreshIdent Lean.Syntax.missing
  let candidateId ← Lean.Elab.Term.mkFreshIdent Lean.Syntax.missing
  let allowed (name : Lean.Name) : Lean.Elab.Command.CommandElabM Bool := do
    if (← get).messages.hasErrors then return false
    return (← Lean.collectAxioms name).all fun a =>
      a == ``Classical.choice || a == ``propext || a == ``Quot.sound
  -- Checking G → True fixes G independently of every candidate proof. Using
  -- G in a signature gives Lean its usual treatment of universe parameters.
  -- Keep the section parameters and remove the final implication to True.
  let rec extract (e : Lean.Expr) : Option Lean.Expr := do
    let .forallE n t b bi := e | none
    if b.isConstOf ``True then return t
    return .forallE n t (← extract b) bi
  let validate (g : Lean.Term) (p : Lean.Term) (goal : Lean.Expr) :
      Lean.Elab.Command.CommandElabM Bool := do
    let before ← get
    try
      let name := ns ++ candidateId.getId
      Lean.Elab.Command.elabCommand (← `(theorem $candidateId : ($g : Prop) := $p))
      let checked ← Lean.getEnv
      let some (.thmInfo thm) := checked.checked.get.find? name | return false
      unless Lean.Kernel.isDefEqGuarded checked {} goal thm.type do return false
      allowed name
    catch _ => return false
    finally set before
  let checkJob (goal : String) (proofs : Array String) :
      Lean.Elab.Command.CommandElabM (Option (Array Bool)) := do
    let before ← get
    try
      let .ok syntaxGoal := Lean.Parser.runParserCategory env `term goal | return none
      let g : Lean.Term := ⟨syntaxGoal⟩
      let name := ns ++ refId.getId
      Lean.Elab.Command.elabCommand (← `(theorem $refId : ((($g : Prop)) → True) := fun _ => True.intro))
      let some (.thmInfo ref) := (← Lean.getEnv).checked.get.find? name | return none
      unless ← allowed name do return none
      let some expected := extract ref.type | return none
      -- Negate the actual checked proposition, independently of local notation
      -- or how a goal term might re-elaborate in a different context.
      let negSyntax : Lean.Term ← `(term| _root_.Not ($g : Prop))
      let negExpected := Lean.mkApp (Lean.mkConst ``Not) expected
      let offset := proofs.size - negCount
      let mut results := Array.replicate proofs.size false
      -- The default portfolio ends with a comparatively expensive exact?
      -- search. In quick mode, try cheap refutations before that last tactic.
      for j in [:proofs.size] do
        let i := if quick && offset > 0 && j >= offset-1 then
            if j+1 == proofs.size then offset-1 else j+1
          else j
        match Lean.Parser.runParserCategory env `term proofs[i]! with
        | .error _ => continue
        | .ok p =>
          let ok ← if i < offset then validate g ⟨p⟩ expected
            else validate negSyntax ⟨p⟩ negExpected
          results := results.set! i ok
          if quick && ok then break
      return some results
    catch _ => return none
    finally set before
  let results ← jobs.mapM fun (g, ps) => checkJob g ps
  IO.FS.writeFile (inputPath ++ ".result") (Lean.toJson results).compress
