import PropertyB41.ReduceOrders
namespace PropertyB41.Engine
open Case28 Scores Surplus
variable {n : Nat} {H : Rows}

-- The incidence floor of seven cannot be used at order 25.
def safeSmall : Rule → Bool
  | .anchor s _ _ => s != 1
  | .probe _ (.degreeAt _) => false
  | _ => true

theorem twoSmall (lo : 22 ≤ n) (h : Normal n H) {x y} (hx : x ∈ List.range n)
    (hy : y ∈ List.range n) (ne : x ≠ y) : Valid H (both x y) := by
  obtain ⟨e,he,ex,ey⟩ := h.covered (by omega) x hx y hy ne
  unfold Valid both
  apply witness _ _ he
  · simp [ex,ey]
  · intro j; dsimp only; split <;> decide

theorem probeSmall (lo : 22 ≤ n) (h : Normal n H) (bad : ¬Colourable H)
    (key : Row) (probe : Probe) (ok : safeSmall (.probe key probe) = true) (a b c : Row) (t) (m : t ∈ atTriple n key probe a b c) :
    Valid H t := by
  unfold atTriple at m
  split at m
  · cases probe with
    | colour v =>
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp m
      exact hit_valid bad s
    | degreeAt i => contradiction
    | two i j =>
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp m
      obtain ⟨hp,e⟩ := List.mem_filter.mp hq
      simp only [region,active,Bool.and_eq_true,decide_eq_true_eq] at e
      exact twoSmall lo h (List.mem_range.mpr e.1.2) (List.mem_range.mpr e.2.2) (pair_mem hp).2.2
  · simp at m

private theorem doubleSmall (x y : Nat) : subtest 2 [x,y] = both x y := by
  unfold subtest both
  simp only [show (2:Nat) ≠ 14 by decide,show (2:Nat) ≠ 1 by decide,ite_false]
  congr 1
  funext r
  unfold count meet
  by_cases m : x ∈ r <;> by_cases n : y ∈ r <;> simp [m,n]

theorem anchorSmall {n H} (lo : 22 ≤ n) (h : Normal n H) (bad : ¬Colourable H)
    (s e : Nat) (w : List Int) (ok : safeSmall (.anchor s e w) = true) (a : Row) (t) (m : t ∈ anchored n s e w a) :
    Valid H t.1 := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp m
  obtain ⟨sub,len⟩ := List.mem_filter.mp (List.mem_filter.mp hr).1
  have sub' := subset_sub sub
  have nd := List.nodup_range.sublist sub'
  have within := sub'.subset
  have eq := beq_iff_eq.mp len
  change Valid H (subtest (mode s) r)
  have one : s ≠ 1 := bne_iff_ne.mp ok
  by_cases two : s = 2
  · subst two
    match r with
    | [x,y] =>
      rw [show mode 2 = 2 by rfl,doubleSmall]
      exact twoSmall lo h (within (by simp)) (within (by simp)) (by simpa using nd)
    | [] | [_] | _::_::_::_ => simp at eq
  · rw [show mode s = 14 by simp [mode,one,two]]
    exact hit_valid bad r

theorem small_rule {n H} (lo : 22 ≤ n) (h : Normal n H) (bad : ¬Colourable H) (r : Rule) (ok : safeSmall r = true) :
    0 ≤ quad H (meaning n r) := by
  cases r with
  | probe key k => exact triple_ok H h.distinct h.size _ (probeSmall lo h bad key k ok)
  | pair m f w => exact pair_ok H h.distinct h.size (features n m f w)
  | anchor s e w => exact rooted_ok H h.distinct h.size _ (anchorSmall lo h bad s e w ok)
  | old w =>
    apply global_ok H h.distinct h.size (prior n w)
    intro q m
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp m
    exact hit_valid bad s


def Small (rs : Plan) := rs.entries.all (fun r => safeSmall r.2) = true

theorem small_plan (lo : 22 ≤ n) (hi : n ≤ 28) {rs : Plan} (ok : Small rs) :
    SoundAt n (compilePlan n rs) := by
  intro H h bad t ht
  rcases List.mem_append.mp ht with m|m
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp m
    exact small_rule lo h bad r.2 (List.all_eq_true.mp ok r hr)
  · obtain ⟨r,_,rfl⟩ := List.mem_map.mp m
    exact limit_ok hi h r.2.1 r.2.2
end PropertyB41.Engine
