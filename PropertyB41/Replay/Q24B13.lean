import PropertyB41.ParallelEntries
namespace PropertyB41.SmallOrders
open Case28
set_option maxHeartbeats 0
theorem checked24_13 : batch13.all checkMoves24 = true := by
  rw [← parallel_entries_correct]
  native_decide
end PropertyB41.SmallOrders
