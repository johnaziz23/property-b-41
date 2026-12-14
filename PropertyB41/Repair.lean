import PropertyB41.Core

namespace PropertyB41
variable {α : Type} {H : Board α}

def Solid (R : α → Prop) (A : List α) := ∀ y ∈ A, R y
def Error (H : Board α) (R B : α → Prop) :=
  ∃ A ∈ H, Solid R A ∨ Solid B A

/-- This is a positional test, not a condition on the eventual free colours. -/
def Pivot (A C : List α) (R B : α → Prop) (free : List α) :=
  ∃ l x r, free = l ++ x :: r ∧ x ∈ A ∧ x ∈ C ∧
    (∀ y ∈ A, y ∈ C → y = x) ∧
    (∀ y ∈ A, y ≠ x → R y ∨ y ∈ l) ∧
    (∀ y ∈ C, y ≠ x → B y ∨ y ∈ r)

private def addPoint (P : α → Prop) (x : α) := fun y => P y ∨ y = x

private theorem liftPivot {A C : List α} {R B R' B' : α → Prop}
    {L : List α} {x : α} (rr : ∀ y, R' y → R y ∨ y = x)
    (bb : ∀ y, B' y → B y) (p : Pivot A C R' B' L) :
    Pivot A C R B (x :: L) := by
  obtain ⟨l,z,r,rfl,az,cz,only,pa,pc⟩ := p
  refine ⟨x::l,z,r,rfl,az,cz,only,?_,?_⟩
  · intro y hy ne
    rcases pa y hy ne with h | h
    · exact (rr y h).imp_right (fun e => List.mem_cons.mpr (.inl e))
    · exact .inr (List.mem_cons.mpr (.inr h))
  · exact fun y hy ne => (pc y hy ne).imp_left (bb y)

-- A newly blue point is earlier than the pivot. Therefore liftPivot
-- alone is insufficient when blue is chosen. Instead take red unless
-- blocked; the blue endpoint of a later pivot may use this earlier
-- blue point. We need the earliest free point of a final blue row.

private theorem firstPivot {A C : List α} {R B : α → Prop}
    {L : List α} {x : α} (no : ¬ Solid R A) (a : Solid (addPoint R x) A)
    (cx : x ∈ C) (c : ∀ y ∈ C, y ≠ x → B y ∨ y ∈ L)
    (dis : ∀ y, R y → ¬ B y) (fresh : ∀ y ∈ L, ¬ R y) :
    Pivot A C R B (x :: L) := by
  have ax : x ∈ A := by
    apply Classical.byContradiction
    intro bad
    exact no (fun y hy => (a y hy).resolve_right (fun e => bad (e ▸ hy)))
  refine ⟨[],x,L,rfl,ax,cx,?_,fun y hy ne => .inl ((a y hy).resolve_right ne),c⟩
  intro y hy cy
  by_cases eq : y = x
  · exact eq
  have ry := (a y hy).resolve_right eq
  exact False.elim ((c y cy eq).elim (dis y ry) (fun m => fresh y m ry))

/-- Path and panel lemma, for each individual order. The proof needs no
uniformity or row count. The free list has no repeated points. -/
theorem error_or_pivot (bad : ¬ Colourable H) (L : List α) (R B : α → Prop)
    (nd : L.Nodup) (dis : ∀ y, R y → ¬ B y)
    (fresh : ∀ y ∈ L, ¬ R y ∧ ¬ B y)
    (all : ∀ A ∈ H, ∀ y ∈ A, R y ∨ B y ∨ y ∈ L) :
    Error H R B ∨ ∃ A ∈ H, ∃ C ∈ H, Pivot A C R B L := by
  classical
  induction L generalizing R B with
  | nil =>
    left
    apply Classical.byContradiction; intro none
    apply bad
    refine ⟨fun y => decide (R y),?_⟩
    intro A hA b mono
    apply none
    refine ⟨A,hA,?_⟩
    cases b with
    | true => exact .inl (fun y hy => of_decide_eq_true (mono y hy))
    | false =>
      right
      intro y hy
      rcases all A hA y hy with ry | byy | hy'
      · have := mono y hy
        simp [ry] at this
      · exact byy
      · simp at hy'
  | cons x L ih =>
    by_cases err : Error H R B
    · exact .inl err
    right
    obtain ⟨xn,tl⟩ := List.nodup_cons.mp nd
    have fx := fresh x (by simp)
    have ft : ∀ y ∈ L, ¬ R y ∧ ¬ B y := fun y hy => fresh y (by simp [hy])
    have ne : ∀ y ∈ L, y ≠ x := by
      intro y hy e
      exact xn (e ▸ hy)
    by_cases block : ∃ A ∈ H, Solid (addPoint R x) A
    · obtain ⟨A,hA,red⟩ := block
      have nr : ¬ Solid R A := fun m => err ⟨A,hA,.inl m⟩
      have blue := ih R (addPoint B x) tl
        (by unfold addPoint; grind)
        (by unfold addPoint; grind)
        (by intro E he y hy; specialize all E he y hy; simp only [List.mem_cons] at all
            unfold addPoint; grind)
      rcases blue with ⟨C,hC,r|b⟩ | ⟨D,hD,C,hC,l,z,t,split,dz,cz,only,da,cb⟩
      · exact (err ⟨C,hC,.inl r⟩).elim
      · have cx : x ∈ C := by
          apply Classical.byContradiction; intro q
          exact err ⟨C,hC,.inr (fun y hy => (b y hy).resolve_right (fun e => q (e ▸ hy)))⟩
        exact ⟨A,hA,C,hC,firstPivot nr red cx (fun y hy neq => .inl
          ((b y hy).resolve_right neq)) dis (fun y hy => (ft y hy).1)⟩
      · by_cases cx : x ∈ C
        · refine ⟨A,hA,C,hC,firstPivot nr red cx ?_ dis (fun y hy => (ft y hy).1)⟩
          intro y hy neq
          by_cases eq : y = z
          · right; simp [split,eq]
          rcases cb y hy eq with p | p
          · exact .inl (p.resolve_right neq)
          · right; simp [split,p]
        · refine ⟨D,hD,C,hC,liftPivot (R':=R) (B':=B) (fun _ p => .inl p)
            (fun _ p => p) ⟨l,z,t,split,dz,cz,only,da,?_⟩⟩
          intro y hy neq
          exact (cb y hy neq).imp_left (fun p => p.resolve_right (fun e => cx (e ▸ hy)))
    · have red := ih (addPoint R x) B tl
        (by unfold addPoint; grind)
        (by unfold addPoint; grind)
        (by intro E he y hy; specialize all E he y hy; simp only [List.mem_cons] at all
            unfold addPoint; grind)
      rcases red with ⟨C,hC,r|b⟩ | ⟨A,hA,C,hC,p⟩
      · exact (block ⟨C,hC,r⟩).elim
      · exact (err ⟨C,hC,.inr b⟩).elim
      · exact ⟨A,hA,C,hC,liftPivot (fun _ p => p) (fun _ p => p) p⟩

end PropertyB41
