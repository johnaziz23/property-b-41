import PropertyB41.ParallelEntries
namespace PropertyB41.SmallOrders
open Case28
set_option maxHeartbeats 0
theorem checked23_19 : batch19.all N23.checkMoves = true := by
  rw [← parallel_entries_correct]
  native_decide
end PropertyB41.SmallOrders
