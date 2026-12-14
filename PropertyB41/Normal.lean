import PropertyB41.Reduction

namespace PropertyB41
abbrev Rows := Board Nat
def canon (e : List Nat) := (List.range 28).filter (fun x => decide (x ∈ e))
def Ordered (H : Rows) := ∀ e ∈ H, canon e = e

structure Normal (n : Nat) (H : Rows) : Prop where
  size : H.length = 40
  uniform : Uniform H
  distinct : H.Nodup
  ordered : Ordered H
  supp : Supported (List.range n) H
  covered : n > 21 → Covered (List.range n) H

def NormalCase := ∀ n, 21 ≤ n → n ≤ 28 → ∀ H, Normal n H → Colourable H

private theorem thin (H : Rows) :
    ∃ D : Rows, D.Nodup ∧ D.length ≤ H.length ∧ ∀ e, e ∈ D ↔ e ∈ H := by
  induction H with
  | nil => exact ⟨[],by simp⟩
  | cons e H ih =>
    obtain ⟨D,hd,hl,hm⟩ := ih
    by_cases he : e ∈ D
    · refine ⟨D,hd,by simp; omega,?_⟩
      intro f
      rw [List.mem_cons, ← hm]
      grind
    · exact ⟨e::D,by simp [he,hd],by simpa using hl,by simp [hm]⟩

-- A concrete reserve avoids importing a binomial-coefficient library.
private def reserve : Rows :=
  (List.range 40).map fun i => [0,1,2,3+i/6,10+i%6]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem stock : reserve.Nodup ∧ reserve.length = 40 ∧
    ∀ e ∈ reserve, (e.length = 5 ∧ e.Nodup) ∧ canon e = e ∧ ∀ x ∈ e, x < 21 := by
  unfold reserve
  decide +kernel

private theorem pad (D : Rows) (hd : D.Nodup) (hl : D.length ≤ 40) :
    ∃ H : Rows, H.Nodup ∧ H.length = 40 ∧ D ⊆ H ∧ ∀ e ∈ H, e ∈ D ∨ e ∈ reserve := by
  by_cases done : D.length = 40
  · exact ⟨D,hd,done,List.Subset.refl _,fun _ h => .inl h⟩
  have more : ¬ reserve ⊆ D := by
    intro sub
    have := stock.1.length_le_of_subset sub
    rw [stock.2.1] at this
    omega
  unfold List.Subset at more
  obtain ⟨e,h⟩ := Classical.not_forall.mp more
  obtain ⟨he,hn⟩ := not_imp.mp h
  obtain ⟨H,d,l,s,m⟩ := pad (e::D) (List.nodup_cons.mpr ⟨hn,hd⟩) (by simp; omega)
  refine ⟨H,d,l,fun f hf => s (List.mem_cons.mpr (.inr hf)),?_⟩
  intro f hf
  rcases m f hf with h|h
  · rcases List.mem_cons.mp h with rfl|h
    · exact .inr he
    · exact .inl h
  · exact .inr h
termination_by 40-D.length
decreasing_by simp; omega

theorem normal_iff : LowerBound41 ↔ NormalCase := by
  constructor
  · exact fun h n _ _ H hn => h Nat H hn.uniform (Nat.le_of_eq hn.size)
  intro small
  apply bounded_iff.mpr
  intro α V G hv limit supp unif len cov
  classical
  let n := max 21 V.length
  have low : 21 ≤ n := by unfold n; omega
  have high : n ≤ 28 := by unfold n; omega
  let f := fun x => V.idxOf x
  let C := (G.map (List.map f)).map canon
  have mem : ∀ e ∈ G, ∀ x ∈ e, f x < V.length :=
    fun e he x hx => List.idxOf_lt_length_iff.mpr (supp e he x hx)
  have info : ∀ e ∈ G, let t := e.map f
      (t.length = 5 ∧ t.Nodup) ∧ ∀ z, z ∈ canon t ↔ z ∈ t := by
    intro e he
    refine ⟨⟨by simpa using (unif e he).1,?_⟩,?_⟩
    · apply List.pairwise_map.mpr
      refine List.Pairwise.imp_of_mem ?_ (unif e he).2
      intro x y hx hy ne eq
      have ax := List.getElem_idxOf (mem e he x hx)
      have ay := List.getElem_idxOf (mem e he y hy)
      exact ne (ax.symm.trans ((getElem_congr (Eq.refl V) eq (mem e he x hx)).trans ay))
    · intro z
      simp only [canon,List.mem_filter,List.mem_range,decide_eq_true_eq,and_iff_right_iff_imp]
      intro h
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
      exact Nat.lt_of_lt_of_le (mem e he x hx) limit
  obtain ⟨D,hd,hl,hm⟩ := thin C
  have clen : C.length ≤ 40 := by simpa [C] using len
  obtain ⟨H,dist,size,sub,src⟩ := pad D hd (Nat.le_trans hl clen)
  have keep : ∀ e ∈ G, canon (e.map f) ∈ H := by
    intro e he
    exact sub ((hm _).mpr (List.mem_map.mpr ⟨e.map f,List.mem_map.mpr ⟨e,he,rfl⟩,rfl⟩))
  have data : ∀ t ∈ H, (t.length = 5 ∧ t.Nodup) ∧ canon t = t ∧ ∀ z ∈ t, z < n := by
    intro t ht
    rcases src t ht with h|h
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ((hm t).mp h)
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hu
      obtain ⟨⟨l,d⟩,m⟩ := info e he
      have dn : (canon (e.map f)).Nodup := List.nodup_range.sublist List.filter_sublist
      refine ⟨⟨?_,dn⟩,?_,?_⟩
      · exact (Nat.le_antisymm (dn.length_le_of_subset (fun x h => (m x).mp h))
          (d.length_le_of_subset (fun x h => (m x).mpr h))).trans l
      · unfold canon at *
        apply List.filter_congr
        intro x _
        simp only [m x]
      · intro z hz
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ((m z).mp hz)
        exact Nat.lt_of_lt_of_le (mem e he x hx) (Nat.le_max_right _ _)
    · obtain ⟨t1,t2,t3⟩ := stock.2.2 t h
      exact ⟨t1,t2,fun x hx => Nat.lt_of_lt_of_le (t3 x hx) low⟩
  have hc : n > 21 → Covered (List.range n) H := by
    intro hn x hx y hy ne
    have ax := List.mem_range.mp hx
    have ay := List.mem_range.mp hy
    have lx : x < V.length := by unfold n at *; omega
    have ly : y < V.length := by unfold n at *; omega
    have fx : f V[x] = x := hv.idxOf_getElem x lx
    have fy : f V[y] = y := hv.idxOf_getElem y ly
    obtain ⟨e,he,ex,ey⟩ := cov _ (List.getElem_mem lx) _ (List.getElem_mem ly)
      (fun h => ne (fx.symm.trans ((congrArg f h).trans fy)))
    exact ⟨_,keep e he,((info e he).2 x).mpr (List.mem_map.mpr ⟨_,ex,fx⟩),
      ((info e he).2 y).mpr (List.mem_map.mpr ⟨_,ey,fy⟩)⟩
  obtain ⟨c,ok⟩ := small n low high H ⟨size,fun e he => (data e he).1,dist,
    fun e he => (data e he).2.1,fun e he x hx => List.mem_range.mpr ((data e he).2.2 x hx),hc⟩
  apply lift_colouring f
  refine ⟨c,?_⟩
  intro u hu b bad
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hu
  exact ok _ (keep e he) b (fun z hz => bad z (((info e he).2 z).mp hz))

end PropertyB41
