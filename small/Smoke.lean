import PropertyB41.LastCases
open PropertyB41 PropertyB41.Case28 PropertyB41.SmallOrders PropertyB41.RepairCalc
-- Two different overlap patterns, not a substitute for the full ledger.
def smoke (i : Nat) : IO Unit := do
  let e := ledger[i]!
  for s in [N21.data,N22.data,N23.data] do
    let start ← IO.monoMsNow
    let base := baseTest s e
    let move := test s e
    IO.println s!"{s.n} {i} base {base} repairs {move}, {(← IO.monoMsNow)-start} ms"
    if !(base && move) then throw (IO.userError "failed small order check")
  let base := Engine.value 24 Order24.basePlan e ≤ (Order24.bound e).1
  let move := test24 e
  IO.println s!"24 {i} base {decide base} repairs {move}"
  if !(decide base && move) then throw (IO.userError "failed order 24 check")
def main : IO Unit := do
  smoke 357
  smoke 395
