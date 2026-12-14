import PropertyB41.Window25
namespace PropertyB41.Window
open Scores Case28

theorem num_cons (x : Nat) (v : Row) (p : Nat → Bool) :
    num (x::v) p = num v p + (if p x then 1 else 0) := by
  simp [num,List.filter_cons]; split <;> simp

theorem num_append (w v : Row) (p : Nat → Bool) : num (w++v) p = num w p + num v p := by
  simp [num]

theorem num_sub {s v : Row} (p : Nat → Bool) (h : s.Sublist v) :
    num s p ≤ num v p := (h.filter p).length_le

-- Every f point must be selected, every g point avoided.
def locked (v : Row) (k : Nat) (f g : Nat → Bool) (F : Row → Int) :=
  pick v k fun s => if num s f = num v f ∧ num s g = 0 then F s else 0

def loose (v : Row) (f g : Nat → Bool) := v.filter fun x => !f x && !g x

def stripped (v : Row) (k : Nat) (f g : Nat → Bool) (F : Row → Int) :=
  let pre := v.filter f
  if pre.length ≤ k ∧ num pre g = 0 then
    pick (loose v f g) (k-pre.length) (fun s => F (pre ++ s))
  else 0

private theorem nilPick (v : Row) (k : Nat) : pick v k (fun _ => 0) = 0 := by simp [pick]

private theorem forced_front {x : Nat} {v : Row} {f g : Nat → Bool} (p : f x = true)
    (k : Nat) (F : Row → Int) :
    locked (x::v) (k+1) f g F =
      if g x then 0 else locked v k f g (fun s => F (x::s)) := by
  rw [locked,pick_cons]
  conv => lhs; lhs; rw [pick_congr _ _ _ (fun _ => 0) (by
    intro s h _
    have le := num_sub f h
    rw [num_cons,ite_eq_left p,ite_eq_right (by omega)])]
  simp only [nilPick,Int.zero_add,num_cons,p,ite_true]
  cases hg : g x <;> simp [locked,nilPick]

theorem strip (v : Row) (k : Nat) (f g : Nat → Bool) (F : Row → Int) (hf : Sym F) :
    locked v k f g F = stripped v k f g F := by
  induction v generalizing k F with
  | nil => cases k <;> simp [locked,stripped,loose,num,pick_zero,pick_nil]
  | cons x v ih =>
    have sym : Sym (fun s => F (x::s)) := fun e => hf (.cons x e)
    cases k with
    | zero =>
      simp only [locked,stripped,pick_zero,num,List.filter_nil,List.length_nil]
      cases (x::v).filter f <;> simp [pick_zero]
    | succ k =>
      by_cases h : f x = true
      · rw [forced_front h,ih _ _ sym]
        cases j : g x <;> simp [stripped,loose,h,j,num_cons]
      · have e : locked (x::v) (k+1) f g F = locked v (k+1) f g F +
            if g x then 0 else locked v k f g (fun s => F (x::s)) := by
          cases j : g x <;> simp [locked,pick_cons,num_cons,h,j,nilPick]
        rw [e,ih _ F hf,ih _ _ sym]
        cases j : g x
        · simp only [stripped,loose,List.filter_cons,h,j,Bool.not_false,Bool.and_self,
            ite_true,ite_false,Bool.false_eq_true]
          by_cases hc : num (v.filter f) g = 0
          · by_cases l : (v.filter f).length ≤ k
            · have l' : (v.filter f).length ≤ k+1 := by omega
              simp only [hc,l,l',and_self,ite_true,
                show k+1-(v.filter f).length = (k-(v.filter f).length)+1 by omega,pick_cons]
              congr 1
              apply pick_congr; intro s _ _
              exact hf List.perm_middle.symm
            · by_cases l' : (v.filter f).length ≤ k+1
              · have eq : (v.filter f).length = k+1 := by omega
                simp [eq,hc,pick_zero,show ¬k+1 ≤ k by omega]
              · simp [l,l']
          · simp [hc]
        · simp [stripped,loose,h,j]
end PropertyB41.Window
