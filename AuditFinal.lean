import Lean
import PropertyB41.Finish41

open Lean
#print PropertyB41.LowerBound41
#print axioms PropertyB41.lower_bound_41

example (α : Type) (H : PropertyB41.Board α)
    (hu : PropertyB41.Uniform H) (hlen : H.length ≤ 40) : PropertyB41.Colourable H :=
  PropertyB41.lower_bound_41 α H hu hlen

-- A precise allowlist, including all compiler-assisted calculations.
run_cmd do
  let checked := ["Case28.computed28","Engine.numbers25","Engine.numbers26",
    "Engine.numbers27","Engine.panelNumbers25","Order24.sign_table","Tensor.checked24",
    "Order24.base_checked","SmallOrders.N21.moves","SmallOrders.N21.signs",
    "SmallOrders.N22.signs","SmallOrders.N23.signs"] ++
    ([22,23,24] : List Nat).flatMap fun n =>
      (List.range 42).map fun b => s!"SmallOrders.checked{n}_{b}"
  let expected := ["propext","Classical.choice","Quot.sound"] ++
    checked.map fun c => "PropertyB41." ++ c ++ "._native.native_decide.ax_1_1"
  let deps ← collectAxioms ``PropertyB41.lower_bound_41
  let got := deps.toList.map Name.toString
  for a in got do
    unless expected.contains a do throwError "Unexpected dependency: {a}"
  for a in expected do
    unless got.contains a do throwError "Expected dependency absent: {a}"
  IO.println s!"Exact match: {checked.length} native checks, 3 standard axioms."
