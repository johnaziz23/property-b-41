import PropertyB41.Base25
import PropertyB41.PanelNumbers25
import PropertyB41.FinishOrders

namespace PropertyB41.Engine
open Case28

-- Each comparison uses the very same representative from the 28-point catalogue.
-- The proposed offsets are hints. Their values follow from the three panels.
theorem panel_agrees (e : Entry) (m : e ∈ ledger) : truePanel e = offset25 e.1 := by
  have h := List.all_eq_true.mp panelNumbers25 e m
  exact (true_eq_bonus e h).trans (beq_iff_eq.mp ((Bool.and_eq_true _ _).mp h).2)

theorem colourable25 : ∀ H, Normal 25 H → Colourable H := by
  apply combine
  intro e m
  rw [panel_agrees e m]
  exact of_decide_eq_true (List.all_eq_true.mp numbers25 e m)

theorem remaining_four_iff : LowerBound41 ↔
    ∀ n, 21 ≤ n → n ≤ 24 → ∀ H, Normal n H → Colourable H := by
  rw [remaining_iff]
  constructor
  · intro h n lo hi; exact h n lo (by omega)
  · intro h n lo hi
    by_cases e : n = 25
    · subst n; exact colourable25
    · exact h n lo (by omega)

end PropertyB41.Engine
