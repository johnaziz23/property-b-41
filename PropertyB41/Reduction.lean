import PropertyB41.Counting

namespace PropertyB41
variable {α : Type} {V : List α} {H : Board α}

theorem finite_support (H : Board α) : ∃ V, V.Nodup ∧ Supported V H := by
  suffices h : ∀ L : List α, ∃ V : List α, V.Nodup ∧ L ⊆ V by
    obtain ⟨V,hd,hs⟩ := h H.flatten
    exact ⟨V,hd,fun e he x hx => hs (List.mem_flatten.mpr ⟨e,he,hx⟩)⟩
  intro L
  induction L with
  | nil => exact ⟨[], by simp, List.Subset.refl _⟩
  | cons x L ih =>
    obtain ⟨W,hd,hs⟩ := ih
    by_cases h : x ∈ W
    · refine ⟨W,hd,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | h'
      · exact h
      · exact hs h'
    · refine ⟨x::W,List.nodup_cons.mpr ⟨h,hd⟩,?_⟩
      intro y hy
      exact List.mem_cons.mpr ((List.mem_cons.mp hy).imp_right (fun hh => hs hh))

section Incidence
variable [DecidableEq α]

def degree (H : Board α) (x : α) := tally H (fun e => if x ∈ e then 1 else 0)

private theorem tally_mem (V e : List α) :
    tally V (fun x => if x ∈ e then 1 else 0) =
      (V.filter (fun x => decide (x ∈ e))).length := by
  induction V with
  | nil => rfl
  | cons x V ih =>
    by_cases h : x ∈ e <;> simp [h,ih,Nat.add_comm]

theorem incidence_cap (hd : V.Nodup) (hu : Uniform H) :
    tally V (degree H) ≤ H.length * 5 := by
  unfold degree
  rw [tally_swap V H (fun x e => if x ∈ e then 1 else 0)]
  apply tally_upper
  intro e he
  rw [tally_mem, ← (hu e he).1]
  apply (hd.sublist List.filter_sublist).length_le_of_subset
  intro x hx
  exact of_decide_eq_true (List.mem_filter.mp hx).2

def companions (x : α) (e : List α) : List α :=
  if x ∈ e then e.erase x else []

theorem link_data (hd : V.Nodup) (hu : Uniform H) (hc : Covered V H)
    {x : α} (hx : x ∈ V) : V.erase x ⊆ H.flatMap (companions x) ∧
    (H.flatMap (companions x)).length = 4 * degree H x := by
  let row := companions x
  have sub : V.erase x ⊆ H.flatMap row := by
    intro y hy
    obtain ⟨hne,hy'⟩ := hd.mem_erase_iff.mp hy
    obtain ⟨e,he,ex,ey⟩ := hc x hx y hy' (Ne.symm hne)
    apply List.mem_flatMap.mpr
    refine ⟨e,he,?_⟩
    simpa [row,companions,ex] using (List.mem_erase_of_ne hne).mpr ey
  have len : ∀ G : Board α, Uniform G → (G.flatMap row).length = 4 * degree G x := by
    intro G
    induction G with
    | nil => simp [degree]
    | cons e G ih =>
      intro u
      have uG : Uniform G := fun f hf => u f (by simp [hf])
      have he := (u e (by simp)).1
      have prev := ih uG
      unfold degree at prev ⊢
      rw [List.flatMap_cons,List.length_append,prev,tally_cons,Nat.mul_add]
      by_cases ex : x ∈ e
      · simp [row,companions,ex,List.length_erase_of_mem ex,he]
      · simp [row,companions,ex]
  exact ⟨sub,len H hu⟩

/-- All other guests must fit in the four companion slots of each incidence. -/
theorem degree_floor (hd : V.Nodup) (hu : Uniform H) (hc : Covered V H)
    {x : α} (hx : x ∈ V) : V.length ≤ 4 * degree H x + 1 := by
  obtain ⟨sub,len⟩ := link_data hd hu hc hx
  have h := (hd.erase x).length_le_of_subset sub
  rw [List.length_erase_of_mem hx,len] at h
  omega

end Incidence

theorem support_cap (hd : V.Nodup) (hu : Uniform H) (hc : Covered V H)
    (hm : H.length ≤ 40) : V.length ≤ 28 := by
  classical
  apply Classical.byContradiction
  intro hg
  have lo : ∀ x ∈ V, 7 ≤ degree H x := by
    intro x hx
    have := degree_floor hd hu hc hx
    omega
  have h₁ := tally_lower lo
  have h₂ := incidence_cap hd hu
  omega

/-- Merge two points that never share a group, retaining any duplicate rows.
The colour lift works even if the image has fewer distinct groups. -/
theorem reduce (bounded : BoundedCase) (V : List α) (H : Board α)
    (hd : V.Nodup) (hs : Supported V H) (hu : Uniform H) (hm : H.length ≤ 40) :
    Colourable H := by
  classical
  by_cases hc : Covered V H
  · exact bounded α V H hd (support_cap hd hu hc hm) hs hu hm hc
  unfold Covered at hc
  obtain ⟨x,hx⟩ := Classical.not_forall.mp hc
  obtain ⟨vx,hx'⟩ := not_imp.mp hx
  obtain ⟨y,hy⟩ := Classical.not_forall.mp hx'
  obtain ⟨vy,hy'⟩ := not_imp.mp hy
  obtain ⟨hne,hnever⟩ := not_imp.mp hy'
  let f := fun z => if z = x then y else z
  apply lift_colouring f
  apply reduce bounded (V.erase x) _ (hd.erase x)
  · intro g hg w hw
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hg
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hw
    apply hd.mem_erase_iff.mpr
    by_cases hz' : z = x
    · simpa [f,hz'] using And.intro (Ne.symm hne) vy
    · simpa [f,hz'] using And.intro hz' (hs e he z hz)
  · intro g hg
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hg
    refine ⟨by simpa using (hu e he).1, ?_⟩
    unfold List.Nodup
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ (hu e he).2
    intro a b ha hb hab
    have hno : ¬(x ∈ e ∧ y ∈ e) := fun h => hnever ⟨e,he,h⟩
    dsimp [f]
    split <;> split <;> grind
  · simpa using hm
termination_by V.length
decreasing_by
  classical
  rw [List.length_erase_of_mem vx]
  have := List.length_pos_of_mem vx
  omega

theorem bounded_iff : LowerBound41 ↔ BoundedCase := by
  constructor
  · exact fun h α _ H _ _ _ hu hm _ => h α H hu hm
  · intro bounded α H hu hm
    obtain ⟨V,hd,hs⟩ := finite_support H
    exact reduce bounded V H hd hs hu hm

end PropertyB41
