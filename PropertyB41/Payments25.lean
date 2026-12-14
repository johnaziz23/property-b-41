import PropertyB41.Cells25
namespace PropertyB41.Window
open Scores Case28

def blank (_ : Nat) := false
theorem num_blank (s : Row) : num s blank = 0 := by simp [num,blank]
def unary (w s : Row) (t : Nat) : Int :=
  if cnt t s = 5 ∨ cnt t (w ++ s) = 0 then 1 else 0
def binary (w s : Row) (t u : Nat) : Int :=
  if pivotB (has t) (has u) (cnt t s) (cnt u s) w then 1 else 0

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

def pairPay (v w : Row) (i j : Nat) (F : Nat → Nat → Int) (t u : Nat) :=
  if pivotB (has t) (has u) (5 - cnt t w) 0 w
  then pay v 11 i j (has t) (has u) F else 0

theorem pairPay_eq (v w : Row) (i j : Nat) (F : Nat → Nat → Int) (t u : Nat)
    (h : cnt t (w++v) = 5) :
    pairPay v w i j F t u = pick v 11 (fun s => bill i j F s * binary w s t u) := by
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

def onePay (v w : Row) (i j : Nat) (F : Nat → Nat → Int) (t : Nat) :=
  if cnt t w = 0 then
    pay v 11 i j (has t) blank F + pay v 11 i j blank (has t) F
  else 0

theorem pick_add (v : Row) (k : Nat) (f g : Row → Int) :
    pick v k f + pick v k g = pick v k (fun s => f s + g s) := by
  simp only [pick,← add]
  apply Scores.congr; intro s _; split <;> simp

theorem onePay_eq (v w : Row) (i j : Nat) (F : Nat → Nat → Int) (t : Nat)
    (h : cnt t (w++v) = 5) :
    onePay v w i j F t = pick v 11 (fun s => bill i j F s * unary w s t) := by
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

theorem basePay_eq (v : Row) (i j : Nat) (F : Nat → Nat → Int) :
    pay v 11 i j blank blank F = pick v 11 (bill i j F) := by simp [pay_eq,locked,num_blank]

end PropertyB41.Window
