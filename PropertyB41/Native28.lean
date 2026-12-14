import PropertyB41.Compute28
namespace PropertyB41.Case28

-- Parallelism changes only scheduling: Task.get (Task.spawn f) reduces to f ().
def simultaneous (xs : List (List Entry)) : Bool :=
  (xs.map fun b => Task.spawn fun _ => b.all checkEntry).all Task.get

theorem schedule (xs : List (List Entry)) : simultaneous xs = xs.flatten.all checkEntry := by
  rw [simultaneous,List.all_map,List.all_flatten]; rfl

-- Sole compiler-assisted step. No file access, data loading, or external oracle.
set_option maxHeartbeats 0 in
theorem computed28 : ledger.all checkEntry = true := by
  rw [← flatten_batches, ← schedule]
  native_decide

#print axioms computed28
end PropertyB41.Case28
