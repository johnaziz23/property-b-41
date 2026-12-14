import PropertyB41.FourCounts
namespace PropertyB41.RepairCalc
open Scores Case28 Window

-- A successful pivot forces every non-slot point on its first row red,
-- and every non-slot point on its second row blue.
private theorem necessary (f g : Nat → Bool) (w : Row) (a b : Nat)
    (ok : pivotB f g a b w = true) : 5 ≤ a + num w f ∧ b = 0 := by
  induction w generalizing a b with
  | nil => simp [pivotB] at ok
  | cons x w ih =>
    rw [num_cons]
    simp only [pivotB,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
    rcases ok with ⟨⟨⟨fx,_⟩,h⟩,b⟩|h
    · rw [ite_eq_left fx]; omega
    · have := ih _ _ h; omega

def pairPay (r : Nat) (v w : Row) (i j : Nat) (F : Nat → Nat → Nat → Int) (t u : Nat) :=
  if pivotB (has t) (has u) (5 - cnt t w) 0 w
  then pay v r i j (has t) (has u) F else 0

theorem pairPay_eq (r : Nat) (v w : Row) (i j : Nat) (F : Nat → Nat → Nat → Int) (t u : Nat)
    (h : cnt t (w++v) = 5) :
    pairPay r v w i j F t u = pick v r (fun s => bill i j F s * binary w s t u) := by
  simp only [pairPay,pay_eq,locked,binary,cnt,num_append] at *
  have eq : 5 - num w (has t) = num v (has t) := by omega
  rw [eq]
  have imp (s : Row) (l : s.Sublist v)
      (ok : pivotB (has t) (has u) (num s (has t)) (num s (has u)) w = true) :
      num s (has t) = num v (has t) ∧ num s (has u) = 0 := by
    have := necessary _ _ _ _ _ ok
    have := num_sub (has t) l
    omega
  split
  next e =>
    apply pick_congr; intro s l _
    by_cases hh : num s (has t) = num v (has t) ∧ num s (has u) = 0
    · simp [hh.1,hh.2,e]
    · simp [hh,mt (imp s l) hh]
  next e =>
    symm
    refine Eq.trans (pick_congr _ _ _ (fun _ => 0) ?_) (by simp [pick])
    intro s l _
    by_cases ht : pivotB (has t) (has u) (num s (has t)) (num s (has u)) w = true
    next ht =>
      have z := imp s l ht
      rw [z.1,z.2] at ht; contradiction
    next => simp [ht]

def onePay (r : Nat) (v w : Row) (i j : Nat) (F : Nat → Nat → Nat → Int) (t : Nat) :=
  if cnt t w = 0 then
    pay v r i j (has t) blank F + pay v r i j blank (has t) F
  else 0

theorem onePay_eq (r : Nat) (v w : Row) (i j : Nat) (F : Nat → Nat → Nat → Int) (t : Nat)
    (h : cnt t (w++v) = 5) :
    onePay r v w i j F t = pick v r (fun s => bill i j F s * unary w s t) := by
  simp only [onePay,pay_eq,locked,unary,cnt,num_append,num_blank,true_and,and_true,pick_add] at *
  split
  next e =>
    apply pick_congr; intro s _ _
    have hv : num v (has t) = 5 := by omega
    rw [hv,e,Nat.zero_add]
    split <;> split <;> simp_all <;> omega
  next e =>
    symm
    refine Eq.trans (pick_congr _ _ _ (fun _ => 0) ?_) (by simp [pick])
    intro s l _
    have := num_sub (has t) l
    rw [ite_eq_right (by omega),Int.mul_zero]

theorem basePay_eq (r : Nat) (v : Row) (i j : Nat) (F : Nat → Nat → Nat → Int) :
    pay v r i j blank blank F = pick v r (bill i j F) := by simp [pay_eq,locked,num_blank]

def piece (r : Nat) (v w : Row) (i j k l : Nat) (F : Nat → Nat → Nat → Int) : Int :=
  let U := onePay r v w i j F
  let P := pairPay r v w i j F
  U i + U j - pay v r i j blank blank F + incident P i j +
    38 * (U k + incident P i k + incident P j k) + 38 * 37 * P k l

theorem piece_eq (r : Nat) (v w : Row) (i j k l : Nat) (F : Nat → Nat → Nat → Int)
    (a : cnt i (w++v) = 5) (b : cnt j (w++v) = 5) (c : cnt k (w++v) = 5) :
    piece r v w i j k l F =
      pick v r fun s => bill i j F s * path (unary w s) (binary w s) i j k l := by
  simp only [piece,incident,basePay_eq,onePay_eq _ _ _ _ _ _ _ a,onePay_eq _ _ _ _ _ _ _ b,
    onePay_eq _ _ _ _ _ _ _ c,pairPay_eq _ _ _ _ _ _ _ _ a,pairPay_eq _ _ _ _ _ _ _ _ b,
    pairPay_eq _ _ _ _ _ _ _ _ c,pick_add,pick_sub,pick_mul]
  apply pick_congr; intro s _ _
  simp only [path,incident,Int.mul_sub,Int.mul_add,Int.mul_one]
  ac_rfl

end PropertyB41.RepairCalc
