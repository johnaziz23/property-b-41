import PropertyB41.Cells28
namespace PropertyB41.Case28
open Surplus Scores

def diffs (x y : Nat) (r t : Row) :=
  (bit x r - bit y r) * (bit x t - bit y t)

private theorem half (p : Nat → Bool) (r t : Row) :
    let one := fun x y => if x < y ∧ p x ∧ p y then diffs x y r t else 0
    let full := fun x y => if p x ∧ p y then diffs x y r t else 0
    total V (fun x => total V (one x)) + total V (fun x => total V (one x)) =
      total V (fun x => total V (full x)) := by
  intro one full
  have s := swap V V one
  calc
    _ = total V (fun x => total V (one x)) +
        total V (fun x => total V (fun y => one y x)) := congrArg (_ + ·) s
    _ = _ := by
      rw [← add]
      apply Scores.congr; intro x _
      rw [← add]
      apply Scores.congr; intro y _
      dsimp only [one,full,diffs]
      split <;> split <;> split <;> grind

def inner (p : Nat → Bool) (r t : Row) :=
  number p * number (fun x => p x && r.contains x && t.contains x)
    - number (fun x => p x && r.contains x) * number (fun x => p x && t.contains x)

private theorem full_sum (p : Nat → Bool) (r t : Row) :
    total V (fun x => total V (fun y => if p x ∧ p y then diffs x y r t else 0)) =
      inner p r t + inner p r t := by
  let I := indicator p
  let X := indicator (fun x => p x && r.contains x)
  let Y := indicator (fun x => p x && t.contains x)
  let Z := indicator (fun x => p x && r.contains x && t.contains x)
  have expand (x y : Nat) :
      (if p x ∧ p y then diffs x y r t else 0) =
        Z x * I y + I x * Z y - X x * Y y - Y x * X y := by
    have e (u : Nat) : X u = I u * bit u r ∧ Y u = I u * bit u t ∧
        Z u = I u * bit u r * bit u t := by
      by_cases a : p u = true <;> by_cases b : u ∈ r <;> by_cases c : u ∈ t <;>
        simp [a,b,c,X,Y,Z,I,indicator,bit]
    have a := e x
    have b := e y
    have i (u : Nat) : I u = if p u then 1 else 0 := rfl
    simp only [a.1,a.2.1,a.2.2,b.1,b.2.1,b.2.2,i,diffs]
    split <;> split <;> split <;> grind
  simp only [expand,tsum_sub,add,scale,scaleR]
  unfold X Y Z I inner
  simp only [sum_one]
  grind

def ds (p : Nat → Bool) := orderedPairs.filter fun q => q.1 < q.2 && p q.1 && p q.2

theorem inner_formula (p : Nat → Bool) (r t : Row) :
    total (ds p) (fun q => diffs q.1 q.2 r t) = inner p r t := by
  have a := half p r t
  dsimp only at a
  rw [full_sum] at a
  have eq : total V (fun x => total V (fun y =>
      if x < y ∧ p x ∧ p y then diffs x y r t else 0)) = inner p r t := by omega
  refine Eq.trans ?_ eq
  rw [ds,tsum_filter,orderedPairs,tsum_flat]
  apply Scores.congr; intro x _
  rw [tsum_map,tsum_filter]
  apply Scores.congr; intro y _
  simp only [Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq]
  split <;> split <;> grind

theorem pair_formula (i f : Nat) (w : List Int) (a b c d : Row)
    (h : count a b = i) (vf : f ≠ 4) :
    let z := lookup 5 i f w a b
    let p := fun x => category a b x == f
    total (vectors i f w a b) (fun v => sq 37 v c d) =
     z c * z c * inner p c c + 37 * z c * z d * inner p c d := by
  intro z p
  unfold vectors
  simp only [h,ne_eq,not_true_eq_false,ite_false,ite_eq_right vf]
  rw [tsum_map,← inner_formula,← inner_formula,← scale,← scale,← add]
  apply Scores.congr; intro q _
  dsimp only [sq,diffs,z]
  grind

theorem scalar_formula (i : Nat) (w : List Int) (a b c d : Row) (h : count a b = i) :
    total (vectors i 4 w a b) (fun v => sq 37 v c d) =
      sq 37 (lookup 5 i 4 w a b) c d := by simp [vectors,h]

end PropertyB41.Case28
