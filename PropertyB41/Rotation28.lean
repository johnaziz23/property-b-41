import PropertyB41.Frame28
namespace PropertyB41.Case28
open Scores

abbrev Four := Nat × Nat × Nat × Nat
def readOrbit (f : Score Nat) (t : Four) :=
  orbit f t.1 t.2.1 t.2.2.1 t.2.2.2

def first : Four → Four | (a,b,c,d) => (b,a,c,d)
def middle : Four → Four | (a,b,c,d) => (a,c,b,d)
def finalTwo : Four → Four | (a,b,c,d) => (a,b,d,c)
def spread (ts : List Four) (f : Four → Four) := ts ++ ts.map f
def orders : List Four :=
  [first,middle,first,finalTwo,middle,first].foldl spread [(0,1,2,3)]

def Stable (s : Four → Four) := ∀ f t, readOrbit f (s t) = readOrbit f t
set_option maxHeartbeats 2000000 in
theorem moves : Stable first ∧ Stable middle ∧ Stable finalTwo := by
  refine ⟨?_,?_,?_⟩
  all_goals
    rintro f ⟨a,b,c,d⟩
    simp only [readOrbit,first,middle,finalTwo,orbit,sym3,sym2,s12,s23,s34,plus]
    ac_rfl

theorem unchanged (f : Score Nat) (t : Four) (m : t ∈ orders) :
    readOrbit f t = orbit f 0 1 2 3 := by
  have aux (fs : List (Four → Four)) (xs : List Four) (good : ∀ s ∈ fs, Stable s)
      (ok : ∀ z ∈ xs, readOrbit f z = orbit f 0 1 2 3) (ht : t ∈ fs.foldl spread xs) :
      readOrbit f t = orbit f 0 1 2 3 := by
    induction fs generalizing xs with
    | nil => exact ok t ht
    | cons s fs ih =>
      apply ih (spread xs s) (fun z h => good z (by simp [h])) _ ht
      intro z hz
      rcases List.mem_append.mp hz with h|h
      · exact ok z h
      · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
        exact (good s (by simp) f y).trans (ok y hy)
  apply aux [first,middle,first,finalTwo,middle,first] [(0,1,2,3)] _ _ m
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> exact (by first | exact moves.1 | exact moves.2.1 | exact moves.2.2)
  · intro z hz; simp at hz; subst z; rfl

def tracks (r : Row) (t : Four) : Bool :=
  (List.range 16).all fun n =>
    let y := r[n]?.getD 0
    [has t.1 y,has t.2.1 y,has t.2.2.1 y,has t.2.2.2 y] ==
      [has 0 n,has 1 n,has 2 n,has 3 n]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem routing : renamings.all (fun r =>
    decide (r.Perm (List.range 16)) && orders.any (tracks r)) = true := by decide +kernel

theorem decode (a b c d r : Row) (ha : RowAt 28 a) (hb : RowAt 28 b)
    (hc : RowAt 28 c) (hd : RowAt 28 d) (i j k l : Nat) (h : tracks r (i,j,k,l) = true) :
    let p := retag r [d,c,b,a]
    Axis p a i ∧ Axis p b j ∧ Axis p c k ∧ Axis p d l := by
  let p := retag r [d,c,b,a]
  have digits (x : Nat) :
      has i (p x) = a.contains x ∧ has j (p x) = b.contains x ∧
      has k (p x) = c.contains x ∧ has l (p x) = d.contains x := by
    have lt : place x [d,c,b,a] < 16 := by
      simp only [place,cellsOf,cut,List.length_append,List.length_map,List.length_cons,List.length_nil]
      split <;> split <;> split <;> split <;> decide
    have e := List.all_eq_true.mp h _ (List.mem_range.mpr lt)
    have v := place_digits x a b c d
    simp only [List.cons.injEq,and_true] at v
    simp only [beq_iff_eq,List.cons.injEq,and_true] at e
    unfold p retag
    rw [e.1,e.2.1,e.2.2.1,e.2.2.2]
    simp [has,v.1,v.2.1,v.2.2.1,v.2.2.2]
    have bit (s : Row) : ((if x ∈ s then 1 else 0 : Nat) == 1) = decide (x ∈ s) := by
      by_cases m : x ∈ s <;> simp [m]
    exact ⟨bit a,bit b,bit c,bit d⟩
  exact ⟨⟨ha,fun x => (digits x).1⟩,⟨hb,fun x => (digits x).2.1⟩,
    ⟨hc,fun x => (digits x).2.2.1⟩,⟨hd,fun x => (digits x).2.2.2⟩⟩

end PropertyB41.Case28
