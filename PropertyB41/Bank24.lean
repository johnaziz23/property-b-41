import PropertyB41.Inputs24
import PropertyB41.TensorNumbers24
namespace PropertyB41.Order24
open Case28 Engine Scores
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def extend (c : Nat) (ts : Tests) : Tests := ts.map fun t => (c*t.1,t.2)

-- All blocks use the same scale 1482 × multiplier relative to the written certificate.
def degreeTests : Tests :=
  points.map (fun t => (t.1,pointScore t.2.1 t.2.2)) ++
  guests.map (fun t => (t.1,guestScore t.2.1 t.2.2))
def repairTests : Tests :=
  draws.map fun t => (t.1,drawScore t.2.1 t.2.2.1 t.2.2.2)
def certificate : Tests :=
  extend Tensor.multiplier (compilePlan 24 basePlan) ++
  extend 1482 Tensor.tests24 ++
  extend (1482*Tensor.multiplier) (degreeTests ++ repairTests)

theorem usable : Ready basePlan ∧ Small basePlan := by
  unfold Ready Small; decide +kernel

theorem size : certificate.length = 414 := by
  simp only [certificate,extend,degreeTests,repairTests,compilePlan,Tensor.tests24,
    List.length_append,List.length_map,Tensor.size24.1]
  decide +kernel

private theorem join {u v : Tests} (a : SoundAt 24 u) (b : SoundAt 24 v) :
    SoundAt 24 (u ++ v) := by
  intro H h bad t ht
  exact (List.mem_append.mp ht).elim (a H h bad t) (b H h bad t)

private theorem scale_ok (c : Nat) {u : Tests} (a : SoundAt 24 u) : SoundAt 24 (extend c u) := by
  intro H h bad t ht
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
  exact a H h bad q hq

theorem sound : SoundAt 24 certificate := by
  refine join (join (scale_ok _ (small_plan (by decide) (by decide) usable.2))
    (scale_ok _ Tensor.sound24)) (scale_ok _ (join (join ?_ ?_) ?_))
  · intro H h _ t ht
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp ht
    exact point_ok h _ _
  · intro H h _ t ht
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp ht
    exact guest_ok h _ _
  · intro H h bad t ht
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp ht
    exact draw_ok h bad _ _ _

-- This is an implication, not yet a proof of the numerical premise.
theorem reduce24 (neg : NegativeAt 24 certificate) : ∀ H, Normal 24 H → Colourable H :=
  exclude sound neg

end PropertyB41.Order24
