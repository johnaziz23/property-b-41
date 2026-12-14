import PropertyB41.Fast25
import PropertyB41.Join25
namespace PropertyB41.Engine
open Case28 Scores Window

def binaryPrices := table panels25 (pricesAt panels25)
def labels25 (e : Entry) := unpack (runs (trim 25 e.1))
def bonus25 (e : Entry) :=
  (factor25 : Int) * orbit (quick binaryPrices (labels25 e)) 0 1 2 3
def qualifies (e : Entry) : Bool :=
  [0,1,2,3].all (fun i => cnt i (labels25 e) == 5) &&
  bonus25 e == ((offsets25.find? (fun q => q.1 == e.1)).map Prod.snd).getD 0

theorem true_eq_bonus (e : Entry) (ok : qualifies e = true) : truePanel e = bonus25 e := by
  have h := (Bool.and_eq_true _ _).mp ok |>.1
  have a : cnt 0 (labels25 e) = 5 := beq_iff_eq.mp (List.all_eq_true.mp h 0 (by decide))
  have b : cnt 1 (labels25 e) = 5 := beq_iff_eq.mp (List.all_eq_true.mp h 1 (by decide))
  have c : cnt 2 (labels25 e) = 5 := beq_iff_eq.mp (List.all_eq_true.mp h 2 (by decide))
  have d : cnt 3 (labels25 e) = 5 := beq_iff_eq.mp (List.all_eq_true.mp h 3 (by decide))
  have q (i j k l : Nat) (x : cnt i (labels25 e) = 5) (y : cnt j (labels25 e) = 5)
      (z : cnt k (labels25 e) = 5) :
      quick binaryPrices (labels25 e) i j k l = raw panels25 (labels25 e) i j k l := by
    rw [binaryPrices,table_eq,quick_eq _ _ _ _ _ _ x y z]
  change _ * orbit (raw panels25 (labels25 e)) 0 1 2 3 = _
  simp only [bonus25,orbit,sym2,sym3,plus,s12,s23,s34]
  repeat first | rw [q _ _ _ _ (by assumption) (by assumption) (by assumption)] | rfl

end PropertyB41.Engine
