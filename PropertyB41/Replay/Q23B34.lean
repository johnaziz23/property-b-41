import PropertyB41.ParallelEntries
namespace PropertyB41.SmallOrders
open Case28
set_option maxHeartbeats 0
theorem checked23_34 : batch34.all N23.checkMoves = true := by
  rw [← parallel_entries_correct]
  native_decide
end PropertyB41.SmallOrders
