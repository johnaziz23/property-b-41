import PropertyB41.Compute28
namespace PropertyB41.Case28

theorem cell_index (rs : Rows) {i : Nat} (hi : i < (cellsOf rs).length)
    {x : Nat} (hx : x ∈ (cellsOf rs)[i]) : place x rs = i := by
  induction rs generalizing i with
  | nil => simp [cellsOf] at hi; simp [place,hi]
  | cons a rs ih =>
    simp only [cellsOf,cut] at hi hx
    rw [place]
    by_cases lo : i < (cellsOf rs).length
    · rw [List.getElem_append_left (by simpa using lo),List.getElem_map] at hx
      obtain ⟨m,n⟩ := List.mem_filter.mp hx
      have na : x ∉ a := by simpa using n
      rw [ih lo m,ite_eq_right na,Nat.add_zero]
    · rw [List.getElem_append_right (by simp;omega),List.getElem_map] at hx
      obtain ⟨m,n⟩ := List.mem_filter.mp hx
      have ma := List.contains_iff_mem.mp n
      rw [ite_eq_left ma,ih _ m,List.length_map,Nat.sub_add_cancel (by omega)]

def retag (r : Row) (rs : Rows) (x : Nat) := r[place x rs]?.getD 0

theorem expand (z : Runs) :
    unpack (z.filter (fun t => t.2 != 0)) = unpack z := by
  induction z with
  | nil => rfl
  | cons t ts ih =>
    change _ = List.replicate t.2 t.1 ++ unpack ts
    rw [List.filter_cons]
    split
    · exact congrArg (List.replicate t.2 t.1 ++ ·) ih
    next h =>
      have zero : t.2 = 0 := by simpa using h
      simp [zero,ih]

theorem build_frame (rs : Rows) (val : ∀ r ∈ rs, RowAt 28 r) (v r : Row)
    (perm : r.Perm (List.range 16)) (eq : relabel v r = sizes (cellsOf rs)) :
    Frame (runs v) (retag r rs) := by
  let copies := fun i : Nat => List.replicate (v[i]?.getD 0) i
  have rows : (cellsOf rs).map (List.map (retag r rs)) = r.map copies := by
    unfold relabel sizes at eq
    apply List.ext_getElem (by simpa using (congrArg List.length eq.symm))
    intro i ib ir
    simp only [List.length_map] at ib ir
    rw [List.getElem_map,List.getElem_map]
    have size : v[r[i]]?.getD 0 = (cellsOf rs)[i].length := by
      have m := congrArg (fun z : Row => z[i]?) eq
      simp only [List.getElem?_map,List.getElem?_eq_getElem ib,List.getElem?_eq_getElem ir,Option.map_some,
        Option.some.injEq] at m
      exact m
    unfold copies
    rw [size,List.map_eq_replicate_iff]
    intro x hx
    rw [retag,cell_index rs _ hx,List.getElem?_eq_getElem (by simpa using ir)]
    rfl
  have base := ((structure_complete rs val).1.symm.map (retag r rs))
  rw [List.map_flatten,rows] at base
  unfold Frame runs
  rw [expand,unpack,List.flatMap_map]
  exact base.trans ((perm.trans (List.reverse_perm _).symm).flatMap_right copies)

end PropertyB41.Case28
