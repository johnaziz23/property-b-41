import PropertyB41.Draw25
namespace PropertyB41.Window
open Scores Case28
variable {w s a b : Row} {H : Rows}

def order (H : Rows) (h : Legal w s) : Order H where
  red x := x ∈ s
  blue x := x ∉ s ∧ x ∉ w
  free := w
  nd := (List.nodup_append.mp h).1
  apart _ m n := n.1 m
  fresh x m := ⟨fun n => (List.nodup_append.mp h).2.2 x m x n rfl,fun n => n.2 m⟩
  partition := by
    intro _ _ x _
    by_cases hs : x ∈ s <;> by_cases hw : x ∈ w <;> simp [hs,hw]

theorem full (len : a.length = 5) : count a s = 5 ↔ ∀ x ∈ a, x ∈ s := by
  rw [← len]
  simp [count,meet,List.length_filter_eq_length_iff]

theorem empty : count a s = 0 ↔ ∀ x ∈ a, x ∉ s := by
  simp [count,meet,List.filter_eq_nil_iff]

def error (a w s : Row) : Int :=
  if count a s = 5 ∨ count a (w ++ s) = 0 then 1 else 0

theorem error_eq (h : Legal w s) (len : a.length = 5) :
    error a w s = (order H h).U a := by
  classical
  have iff : (count a s = 5 ∨ count a (w ++ s) = 0) ↔
      (Solid (order H h).red a ∨ Solid (order H h).blue a) := by
    simp only [full len,empty,Solid,order,List.mem_append,not_or,and_comm]
  unfold error Order.U
  split <;> split <;> first | rfl | grind

def Walk (a b w s : Row) :=
  ∃ l x r, w = l ++ x :: r ∧ x ∈ a ∧ x ∈ b ∧
    count a (x :: (l ++ s)) = 5 ∧ count b (l ++ s) = 0

theorem walk_eq (h : Legal w s) (len : a.length = 5) (nd : a.Nodup) :
    Walk a b w s ↔ a ≠ b ∧ Pivot a b (order H h).red (order H h).blue w := by
  simp only [Walk,full len,empty,order,Pivot]
  constructor
  · rintro ⟨l,x,r,eq,ax,bx,pa,pb⟩
    have unique : ∀ y ∈ a, y ∈ b → y = x := by
      intro y ya yb
      exact (List.mem_cons.mp (pa y ya)).resolve_right (pb y yb)
    have ne : a ≠ b := by
      intro ab
      have sub : a ⊆ [x] := fun y ya => List.mem_singleton.mpr (unique y ya (ab ▸ ya))
      have := nd.length_le_of_subset sub
      simp [len] at this
    refine ⟨ne,l,x,r,eq,ax,bx,unique,?_,?_⟩
    · intro y ya yx
      simpa [yx,or_comm] using pa y ya
    · intro y yb yx
      have q := pb y yb
      simp only [List.mem_append,not_or] at q
      by_cases yr : y ∈ r
      · exact Or.inr yr
      · exact Or.inl ⟨q.2,by simp [eq,q.1,yx,yr]⟩
  · rintro ⟨_,l,x,r,eq,ax,bx,_,pa,pb⟩
    refine ⟨l,x,r,eq,ax,bx,?_,?_⟩
    · intro y ya
      by_cases yx : y = x
      · simp [yx]
      · simpa [yx,or_comm] using pa y ya yx
    · intro y yb
      have all : (l ++ x :: (r ++ s)).Nodup := by
        simpa [Legal,eq] using h
      have left := (List.nodup_append.mp all).2.2
      have rest := (List.nodup_cons.mp (List.nodup_append.mp all).2.1)
      by_cases yx : y = x
      · subst y
        simp only [List.mem_append,not_or] at rest ⊢
        exact ⟨fun xl => left x xl x (by simp) rfl,rest.1.2⟩
      rcases pb y yb yx with q | yr
      · simp [eq] at q
        simp [q]
      · have nl : y ∉ l := fun yl => left y yl y (by simp [yr]) rfl
        have ns : y ∉ s := fun ys => (List.nodup_append.mp rest.2).2.2 y yr y ys rfl
        simp [nl,ns]

-- The pivot can be read from the two cumulative counts just before a slot.
def pivotB (f g : Nat → Bool) (u v : Nat) : Row → Bool
  | [] => false
  | x::xs => (f x && g x && u == 4 && v == 0) ||
      pivotB f g (u + (if f x then 1 else 0)) (v + (if g x then 1 else 0)) xs

theorem walk_cons (x : Nat) :
    Walk a b (x::w) s ↔
    (x ∈ a ∧ x ∈ b ∧ count a (x::s) = 5 ∧ count b s = 0) ∨ Walk a b w (x::s) := by
  have eq (t l : Row) : count t (x :: (l ++ s)) = count t (l ++ x :: s) := by
    simp [count,meet,List.mem_append,or_comm,or_assoc]
  have eq' (t l : Row) (y : Nat) :
      count t (y :: x :: (l ++ s)) = count t (y :: (l ++ x :: s)) := by
    simp [count,meet,List.mem_append,or_left_comm,or_comm,or_assoc]
  unfold Walk
  constructor
  · rintro ⟨l,y,r,h,p⟩
    cases l with
    | nil => simp at h; obtain ⟨rfl,rfl⟩ := h; exact Or.inl p
    | cons z l =>
      simp at h
      obtain ⟨rfl,h⟩ := h
      exact Or.inr ⟨l,y,r,h,by simpa only [List.cons_append,eq,eq'] using p⟩
  · rintro (p|⟨l,y,r,h,p⟩)
    · exact ⟨[],x,w,rfl,p⟩
    · exact ⟨x::l,y,r,by simp [h],by simpa only [List.cons_append,eq,eq'] using p⟩

private theorem count_cons (nd : a.Nodup) {x : Nat} (ds : (x::s).Nodup) :
    count a (x::s) = count a s + (if a.contains x then 1 else 0) := by
  rw [count_swap nd ds,count_swap nd (List.nodup_cons.mp ds).2]
  simp [count,meet,List.filter_cons]; split <;> simp_all

theorem pivotB_eq (nd : a.Nodup) (ne : b.Nodup) (h : Legal w s) :
    pivotB a.contains b.contains (count a s) (count b s) w = true ↔ Walk a b w s := by
  induction w generalizing s with
  | nil => simp [pivotB,Walk]
  | cons x w ih =>
    have t : Legal w (x::s) := (show (x::(w++s)).Nodup from h).perm List.perm_middle.symm
    have ds := (List.nodup_append.mp t).2.1
    rw [walk_cons,pivotB,← count_cons nd ds,← count_cons ne ds]
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,ih t]
    by_cases ha : x ∈ a <;> simp [ha,and_assoc,count_cons nd ds]

def cross (a b w s : Row) : Int :=
  if pivotB a.contains b.contains (count a s) (count b s) w then 1 else 0

theorem cross_eq (h : Legal w s) (len : a.length = 5) (nd : a.Nodup) (ne : b.Nodup) :
    cross a b w s = (order H h).P a b := by
  classical
  have iff := (pivotB_eq nd ne h).trans (walk_eq (H:=H) h len nd)
  unfold cross Order.P
  split
  next m => exact (ite_eq_left (iff.mp m)).symm
  next m => exact (ite_eq_right (mt iff.mpr m)).symm
end PropertyB41.Window
