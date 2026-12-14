import PropertyB41.ReduceOrders
import PropertyB41.Regression
import PropertyB41.Plans

namespace PropertyB41.Engine
open Case28

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

theorem accepts26 : Ready plan26 := by unfold Ready; decide +kernel
theorem accepts27 : Ready plan27 := by unfold Ready; decide +kernel
theorem accepts28 : Ready plan28 := by unfold Ready; decide +kernel

theorem sizes (n : Nat) :
    (compilePlan n plan26).length = 246 ∧
    (compilePlan n plan27).length = 224 ∧
    (compilePlan n plan28).length = 115 := by
  simp only [compilePlan,List.length_append,List.length_map]
  decide +kernel

-- A full regression: run the old case through the same proof path too.
theorem colourable28 : ∀ H, Normal 28 H → Colourable H :=
  close (n:=28) (by decide) (by decide) accepts28 numbers28

theorem reduce_to_five (ok26 : ledger.all (negative 26 plan26) = true)
    (ok27 : ledger.all (negative 27 plan27) = true) :
    LowerBound41 ↔ ∀ n, 21 ≤ n → n ≤ 25 → ∀ H, Normal n H → Colourable H := by
  rw [normal_iff]
  constructor
  · exact fun h n lo hi => h n lo (by omega)
  · intro h n lo hi
    by_cases le : n ≤ 25
    · exact h n lo le
    have e : n = 26 ∨ n = 27 ∨ n = 28 := by omega
    rcases e with rfl|rfl|rfl
    · exact close (n:=26) (by decide) (by decide) accepts26 ok26
    · exact close (n:=27) (by decide) (by decide) accepts27 ok27
    · exact colourable28
end PropertyB41.Engine
