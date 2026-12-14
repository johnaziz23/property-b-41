import PropertyB41.Inputs22
namespace PropertyB41.SmallOrders.N22
open Case28 Engine
set_option maxHeartbeats 0
theorem signs : ledger.all (baseTest data) = true := by
  rw [← schedule]
  native_decide
end PropertyB41.SmallOrders.N22
