import PropertyB41.LastChecks
namespace PropertyB41.SmallOrders
open Case28

def parallel_entries (xs : List Entry) (p : Entry → Bool) :=
  (xs.map fun e => Task.spawn fun _ => p e).all Task.get

theorem parallel_entries_correct (xs : List Entry) (p : Entry → Bool) :
    parallel_entries xs p = xs.all p := by rw [parallel_entries,List.all_map]; rfl
end PropertyB41.SmallOrders
