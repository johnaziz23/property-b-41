import PropertyB41.Plans
namespace PropertyB41.Engine
open Case28
set_option maxHeartbeats 0

theorem numbers27 : ledger.all (negative 27 plan27) = true := by
  rw [← schedule]
  native_decide

theorem numbers26 : ledger.all (negative 26 plan26) = true := by
  rw [← schedule]
  native_decide
end PropertyB41.Engine
