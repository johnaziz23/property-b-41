import PropertyB41.Ledger24
import PropertyB41.Hints24
namespace PropertyB41.Order24
open Case28 Engine Scores
set_option maxHeartbeats 2000000

def weights (b t d r : Int) : Int :=
  (Tensor.multiplier : Int)*b + ((1482 : Nat) : Int)*t + ((1482*Tensor.multiplier : Nat) : Int)*(d+r)

private theorem distribute (f g h z : Score Nat) :
    orbit (fun a b c d => weights (f a b c d) (g a b c d) (h a b c d) (z a b c d)) 0 1 2 3 =
      weights (orbit f 0 1 2 3) (orbit g 0 1 2 3) (orbit h 0 1 2 3) (orbit z 0 1 2 3) := by
  simp only [orbit,sym3,sym2,plus,s12,s23,s34,weights,Int.mul_add]
  omega

def degreeValue (e : Entry) :=
  orbit (degreeSum (unpack (runs (trim 24 e.1)))) 0 1 2 3
def repairValue (e : Entry) :=
  orbit (repairSum (unpack (runs (trim 24 e.1)))) 0 1 2 3

theorem decompose (e : Entry) :
    entryValue e = weights (value 24 basePlan e) (Tensor.contribution e) (degreeValue e) (repairValue e) :=
  distribute (score 24 basePlan (runs (trim 24 e.1)))
    (Tensor.subtotal (unpack (runs (trim 24 e.1))))
    (degreeSum (unpack (runs (trim 24 e.1)))) (repairSum (unpack (runs (trim 24 e.1))))

def bound (e : Entry) :=
  ((hints.find? (fun t => t.1 == e.1)).map Prod.snd).getD (0,0)
def check (e : Entry) :=
  decide (weights (bound e).1 ((Tensor.reported e).getD 0) (degreeValue e) (bound e).2 < 0)

def BaseBound := ∀ e ∈ ledger, value 24 basePlan e ≤ (bound e).1
def RepairBound := ∀ e ∈ ledger, repairValue e ≤ (bound e).2

theorem sufficient (base : BaseBound) (repair : RepairBound) (signs : ledger.all check = true) :
    ∀ H, Normal 24 H → Colourable H := by
  apply close_ledger
  intro e m
  have lt := of_decide_eq_true (List.all_eq_true.mp signs e m)
  rw [Tensor.values24 e m,Option.getD_some] at lt
  rw [decompose]
  apply Int.lt_of_le_of_lt _ lt
  unfold weights
  exact Int.add_le_add (Int.add_le_add
    (Int.mul_le_mul_of_nonneg_left (base e m) (Int.natCast_nonneg _)) (Int.le_refl _))
    (Int.mul_le_mul_of_nonneg_left (Int.add_le_add (Int.le_refl _) (repair e m)) (Int.natCast_nonneg _))
end PropertyB41.Order24
