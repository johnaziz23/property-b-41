import PropertyB41.RepairCheck
import PropertyB41.Inputs21
namespace PropertyB41.SmallOrders.N21
open Case28 Engine
set_option maxHeartbeats 0
theorem moves : RepairBound data := by
  apply RepairCalc.valid
  rw [← schedule]
  native_decide
end PropertyB41.SmallOrders.N21
