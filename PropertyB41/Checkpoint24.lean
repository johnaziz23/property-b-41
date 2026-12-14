import PropertyB41.Balance24
namespace PropertyB41.Order24
open Case28 Engine
set_option maxHeartbeats 0

-- This checks the eight degree terms against the two proposed upper bounds
-- and the previously checked tensor subtotal. It does not prove those bounds.
theorem sign_table : ledger.all check = true := by
  rw [← schedule]
  native_decide

theorem conditional24 (base : BaseBound) (repair : RepairBound) :
    ∀ H, Normal 24 H → Colourable H := sufficient base repair sign_table
end PropertyB41.Order24
