import PropertyB41.TensorInputs24
namespace PropertyB41.Tensor
open Case28 Engine Scores
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def tests24 : Tests := bank.map fun q => (q.1,meaning 24 q.2)
def subtotal (v : Row) : Score Nat := fun i j k l =>
  total bank fun q => (q.1 : Int) * evaluate v q.2 i j k l

theorem size24 : bank.length = 38 ∧ 0 < multiplier := by decide +kernel

theorem sound24 : SoundAt 24 tests24 := by
  intro H h _ z hz
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hz
  exact sound q.2 h

theorem agree24 {u p} (t : Live 24 u p) :
    Related p (weighted tests24) (subtotal (unpack u)) := by
  intro a b c d i j k l A B C D nd
  rw [weighted,tests24,tsum_map,subtotal]
  apply Scores.congr
  intro q _
  exact congrArg (fun x => (q.1 : Int) * x) (agreement t q.2 A B C D nd)

def contribution (e : Entry) :=
  orbit (subtotal (unpack (runs (trim 24 e.1)))) 0 1 2 3
def reported (e : Entry) := (expected.find? fun z => z.1 == e.1).map Prod.snd

theorem checked24 : ledger.all (fun e => reported e == some (contribution e)) = true := by
  rw [← schedule]
  native_decide

theorem values24 (e : Entry) (m : e ∈ ledger) :
    reported e = some (contribution e) :=
  beq_iff_eq.mp (List.all_eq_true.mp checked24 e m)

end PropertyB41.Tensor
