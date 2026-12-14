import PropertyB41.Balance24
namespace PropertyB41.Order24
open Case28 Engine
set_option maxHeartbeats 0
theorem base_checked : BaseBound := by
  have ok : ledger.all (fun e => decide (value 24 basePlan e ≤ (bound e).1)) = true := by
    rw [← schedule]
    native_decide
  intro e he
  exact of_decide_eq_true (List.all_eq_true.mp ok e he)
end PropertyB41.Order24
