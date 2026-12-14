import PropertyB41.Compute28
open PropertyB41.Case28
/- Negative control. This file is separate from the proof. -/
def main : IO Unit := do
  let some (shape,z::zs) := ledger.head? | throw (IO.userError "empty ledger")
  let a : Entry := (shape,z::zs)
  let b : Entry := (shape,(z+1)::zs)
  if !good a || !good b then throw (IO.userError "bad sign or size")
  if !checkEntry a || checkEntry b then throw (IO.userError "agreement check failed")
  IO.println "First record: sign check accepts both; Lean evaluation accepts original, rejects +1."
