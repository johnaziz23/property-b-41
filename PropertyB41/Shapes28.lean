import PropertyB41.Rules28
namespace PropertyB41.Case28

-- Describe four rows using membership cells. Including shapes with clones
-- at this stage is intentional. The sign test only needs distinct rows.
def sizes (B : Rows) := B.map List.length
def cut (B : Rows) (r : Row) : Rows :=
  B.map (List.filter fun x => !(r.contains x)) ++ B.map (List.filter r.contains)
def refineShape (d t : Row) : Row := List.zipWith Nat.sub d t ++ t
def grow (d : Row) : List Row := (choices d 5).map (refineShape d)
def allShapes : Nat → List Row
  | 0 => [[28]]
  | k+1 => (allShapes k).flatMap grow

private theorem perm_cut (B : Rows) (r : Row) :
    (cut B r).flatten.Perm B.flatten := by
  unfold cut
  rw [List.flatten_append,← List.filter_flatten,← List.filter_flatten]
  exact List.perm_append_comm.trans (List.filter_append_perm r.contains _)

private theorem in_choices (B : Rows) (p : Nat → Bool) :
    sizes (B.map (List.filter p)) ∈ choices (sizes B) (B.flatten.filter p).length := by
  induction B with
  | nil => simp [sizes,choices]
  | cons a B ih =>
    simp only [List.flatten_cons,List.filter_append,List.length_append,List.map_cons]
    change (a.filter p).length :: sizes (B.map (List.filter p)) ∈
      choices (a.length :: sizes B) ((a.filter p).length + (B.flatten.filter p).length)
    rw [choices]
    apply List.mem_flatMap.mpr
    refine ⟨(a.filter p).length,List.mem_range.mpr ?_,List.mem_map.mpr ⟨_,?_,rfl⟩⟩
    · have := List.length_filter_le p a
      omega
    · simpa only [Nat.add_sub_cancel_left] using ih

private theorem left_sizes (B : Rows) (p : Nat → Bool) :
    sizes (B.map (List.filter fun x => !(p x))) =
      List.zipWith Nat.sub (sizes B) (sizes (B.map (List.filter p))) := by
  induction B with
  | nil => rfl
  | cons a B ih =>
    simp only [sizes,List.map_cons,List.zipWith_cons_cons] at *
    rw [ih]
    have t := (List.filter_append_perm p a).length_eq
    rw [List.length_append] at t
    congr 1; change _ = a.length - (a.filter p).length; omega

theorem cut_complete {r : Row} (hr : RowAt 28 r) (B : Rows)
    (perm : B.flatten.Perm V) :
    sizes (cut B r) ∈ grow (sizes B) := by
  have plen := (perm.filter r.contains).length_eq
  have dd : (V.filter r.contains).Nodup := List.nodup_range.sublist List.filter_sublist
  have sub : V.filter r.contains ⊆ r := fun _ h =>
    List.contains_iff_mem.mp (List.mem_filter.mp h).2
  have back : r ⊆ V.filter r.contains := fun x h =>
    List.mem_filter.mpr ⟨hr.2.2.2 h,List.contains_iff_mem.mpr h⟩
  have a := dd.length_le_of_subset sub
  have b := hr.2.1.length_le_of_subset back
  have c := hr.1
  have len : (B.flatten.filter r.contains).length = 5 := by omega
  have good := in_choices B r.contains
  rw [len] at good
  refine List.mem_map.mpr ⟨_,good,?_⟩
  unfold refineShape
  rw [← left_sizes]
  simp only [sizes,cut,List.map_append]

def cellsOf : Rows → Rows
  | [] => [V]
  | a::rs => cut (cellsOf rs) a

theorem structure_complete (rs : Rows) (valid : ∀ r ∈ rs, RowAt 28 r) :
    (cellsOf rs).flatten.Perm V ∧ sizes (cellsOf rs) ∈ allShapes rs.length := by
  induction rs with
  | nil => simp [cellsOf,sizes,V,allShapes]
  | cons a rs ih =>
    obtain ⟨p,q⟩ := ih fun r h => valid r (by simp [h])
    rw [cellsOf,List.length_cons,allShapes]
    exact ⟨(perm_cut _ _).trans p,List.mem_flatMap.mpr
      ⟨_,q,cut_complete (valid a (by simp)) _ p⟩⟩

def shape (a b c d : Row) := sizes (cellsOf [d,c,b,a])
theorem complete {a b c d : Row} (ha : RowAt 28 a) (hb : RowAt 28 b)
    (hc : RowAt 28 c) (hd : RowAt 28 d) :
    shape a b c d ∈ allShapes 4 := by
  exact (structure_complete [d,c,b,a] (by simp [ha,hb,hc,hd])).2

end PropertyB41.Case28

namespace PropertyB41.Case28
def place (x : Nat) : Rows → Nat
  | [] => 0
  | a::rs => place x rs + if x ∈ a then (cellsOf rs).length else 0

theorem present (x : Nat) (hx : x ∈ V) (rs : Rows) :
    ∃ u, (cellsOf rs)[place x rs]? = some u ∧ x ∈ u := by
  induction rs with
  | nil => exact ⟨V,rfl,hx⟩
  | cons a rs ih =>
    obtain ⟨u,p,m⟩ := ih
    have lt := (List.getElem?_eq_some_iff.mp p).choose
    rw [cellsOf,place,cut]
    by_cases xa : x ∈ a
    · simp only [ite_eq_left xa]
      rw [List.getElem?_append_right (by rw [List.length_map]; omega),
          List.length_map,Nat.add_sub_cancel,List.getElem?_map,p]
      exact ⟨_,rfl,List.mem_filter.mpr ⟨m,List.contains_iff_mem.mpr xa⟩⟩
    · simp only [ite_eq_right xa,Nat.add_zero]
      rw [List.getElem?_append_left (by rw [List.length_map];exact lt),List.getElem?_map,p]
      exact ⟨_,rfl,List.mem_filter.mpr ⟨m,by simp [xa]⟩⟩

def column (p i : Nat) := (p / (2^i)) % 2
def clone (s : Row) (i j : Nat) := (List.range 16).all fun k =>
  s[k]?.getD 0 == 0 || column k i == column k j

theorem clone_at {a b c d : Row} {i j : Nat} (h : clone (shape a b c d) i j = true)
    {x : Nat} (hx : x ∈ V) :
    column (place x [d,c,b,a]) i = column (place x [d,c,b,a]) j := by
  obtain ⟨u,p,m⟩ := present x hx [d,c,b,a]
  have k := (List.getElem?_eq_some_iff.mp p).choose
  have len : ∀ rs, (cellsOf rs).length = 2^rs.length := by
    intro rs
    induction rs with
    | nil => rfl
    | cons r rs ih => simp [cellsOf,cut,ih,Nat.pow_succ,Nat.mul_two]
  rw [len] at k
  have eq := List.all_eq_true.mp h _ (List.mem_range.mpr k)
  have nz := Nat.ne_of_gt (List.length_pos_of_mem m)
  simpa [shape,sizes,List.getElem?_map,p,nz] using eq

theorem place_digits (x : Nat) (a b c d : Row) :
    let p := place x [d,c,b,a]
    [column p 0,column p 1,column p 2,column p 3] =
      [if x ∈ a then 1 else 0,if x ∈ b then 1 else 0,
       if x ∈ c then 1 else 0,if x ∈ d then 1 else 0] := by
  simp only [place,cellsOf,cut,List.length_append,List.length_map,List.length_cons,List.length_nil]
  split <;> split <;> split <;> split <;> decide

theorem not_clone {a b c d : Row} (ha : RowAt 28 a) (hb : RowAt 28 b)
    (hc : RowAt 28 c) (hd : RowAt 28 d) (nd : [a,b,c,d].Nodup)
    {i j : Nat} (lt : i < j) (hi : j < 4) :
    clone (shape a b c d) i j ≠ true := by
  intro h
  have different (r t : Row) (hr : RowAt 28 r) (ht : RowAt 28 t) (ne : r ≠ t)
      (eq : ∀ x ∈ V, (if x ∈ r then 1 else 0 : Nat) = (if x ∈ t then 1 else 0 : Nat)) :
      False := by
    apply ne
    rw [← hr.2.2.1,← ht.2.2.1]
    apply List.filter_congr
    intro x hx
    specialize eq x hx
    split at eq <;> split at eq <;> simp_all
  simp only [List.nodup_cons,List.mem_cons,not_or] at nd
  have diff : ∀ x ∈ V, column (place x [d,c,b,a]) i = column (place x [d,c,b,a]) j :=
    fun _ hx => clone_at h hx
  have cases : (i=0 ∧ j=1) ∨ (i=0 ∧ j=2) ∨ (i=0 ∧ j=3) ∨
      (i=1 ∧ j=2) ∨ (i=1 ∧ j=3) ∨ (i=2 ∧ j=3) := by omega
  rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  next => apply different _ _ ha hb nd.1.1; intro x hx; have digit := place_digits x a b c d; simp only [List.cons.injEq] at digit; specialize diff x hx; grind
  next => apply different _ _ ha hc nd.1.2.1; intro x hx; have digit := place_digits x a b c d; simp only [List.cons.injEq] at digit; specialize diff x hx; grind
  next => apply different _ _ ha hd nd.1.2.2.1; intro x hx; have digit := place_digits x a b c d; simp only [List.cons.injEq] at digit; specialize diff x hx; grind
  next => apply different _ _ hb hc nd.2.1.1; intro x hx; have digit := place_digits x a b c d; simp only [List.cons.injEq] at digit; specialize diff x hx; grind
  next => apply different _ _ hb hd nd.2.1.2.1; intro x hx; have digit := place_digits x a b c d; simp only [List.cons.injEq] at digit; specialize diff x hx; grind
  next => apply different _ _ hc hd nd.2.2.1.1; intro x hx; have digit := place_digits x a b c d; simp only [List.cons.injEq] at digit; specialize diff x hx; grind
  all_goals
    intro x hx
    have digit := place_digits x a b c d
    simp only [List.cons.injEq] at digit
    specialize diff x hx
    grind
end PropertyB41.Case28
