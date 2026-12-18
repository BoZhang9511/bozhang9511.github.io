-- Worker body. The two marked lines are filled with the exact same
-- elaborator actions as in the single-call drivers.
run_cmd do
  let some path ← IO.getEnv "LEANBRIDGE_SESSION" | throwError "missing path"
  let inputPath := path
  let verifyJob (config : Nat) : Lean.Elab.Command.CommandElabM Unit := do
    -- VERIFY_BODY
  let exportJob : Lean.Elab.Command.CommandElabM Unit := do
    -- EXPORT_BODY
  if (← get).messages.hasErrors then return
  let h ← IO.FS.Handle.mk (path ++ ".fifo") .read
  repeat
    let request ← h.getLine
    if request.isEmpty then break
    let before ← get
    let mut message := ""
    try
      if request == "nat\n" then
        exportJob
      else
        let some n := request.trim.toNat? | throwError "bad command"
        verifyJob n
      if (← get).messages.hasErrors then
        message := "Lean reported an elaboration error"
    catch ex =>
      message ← ex.toMessageData.toString
    finally
      set before
    IO.FS.writeFile (path ++ ".temporary") message
    IO.FS.rename (path ++ ".temporary") (path ++ ".done")

