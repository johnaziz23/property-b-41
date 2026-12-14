import PropertyB41.SmallLogic
namespace PropertyB41.SmallOrders
open Case28 Scores Engine Surplus

-- At 21, no constraint may spend coverage of a point or a pair.
def free : Rule → Bool
  | .probe _ (.colour _) => true
  | .pair _ _ _ => true
  | .anchor s _ _ => mode s == 14
  | _ => false

theorem free_ok {n H} (h : Normal n H) (bad : ¬ Colourable H) (r : Rule)
    (ok : free r = true) : 0 ≤ quad H (meaning n r) := by
  cases r with
  | old => contradiction
  | pair m f w => exact pair_ok H h.distinct h.size (features n m f w)
  | probe key q =>
    cases q with
    | degreeAt | two => contradiction
    | colour x =>
      apply triple_ok H h.distinct h.size
      intro a b c t ht
      unfold atTriple at ht
      split at ht
      · obtain ⟨z,_,rfl⟩ := List.mem_map.mp ht
        exact hit_valid bad z
      · simp at ht
  | anchor s e w =>
    apply rooted_ok H h.distinct h.size
    intro a t ht
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp ht
    change Valid H (subtest (mode s) z)
    rw [show mode s = 14 from beq_iff_eq.mp ok]
    exact hit_valid bad z

structure Allowed (s : Data) : Prop where
  lo : 21 ≤ s.n
  hi : s.n ≤ 23
  ready : Ready s.plan
  small : Small s.plan
  noPairs : s.n < 22 → s.plan.entries.all (fun t => free t.2) = true ∧
    s.points = [] ∧ s.guests = []

def degreeTests (s : Data) : Tests :=
  s.points.map (fun t => (t.1,pointScore s.n t.2.1 t.2.2)) ++
  s.guests.map (fun t => (t.1,guestScore s.n t.2.1 t.2.2))
def repairTests (s : Data) : Tests :=
  s.draws.map fun t => (t.1,drawScore s.n t.2.1 t.2.2.1 t.2.2.2)
def certificate (s : Data) : Tests :=
  compilePlan s.n s.plan ++ Order24.extend 1482 (degreeTests s ++ repairTests s)

theorem sound (s : Data) (a : Allowed s) : SoundAt s.n (certificate s) := by
  have hi : s.n ≤ 28 := Nat.le_trans a.hi (by decide)
  intro H h bad t ht
  rcases List.mem_append.mp ht with m|m
  · by_cases lo : 22 ≤ s.n
    · exact small_plan lo hi a.small H h bad t m
    rcases List.mem_append.mp m with r|r
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp r
      exact free_ok h bad q.2 (List.all_eq_true.mp (a.noPairs (by omega)).1 q hq)
    · obtain ⟨q,_,rfl⟩ := List.mem_map.mp r
      exact limit_ok hi h _ _
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp m
  rcases List.mem_append.mp hq with r|r
  · by_cases lo : 22 ≤ s.n
    · rcases List.mem_append.mp r with u|u
      · obtain ⟨z,_,rfl⟩ := List.mem_map.mp u
        exact point_ok lo h _ _
      · obtain ⟨z,_,rfl⟩ := List.mem_map.mp u
        exact guest_ok lo h _ _
    · obtain ⟨_,p,g⟩ := a.noPairs (by omega)
      simp [degreeTests,p,g] at r
  · obtain ⟨z,_,rfl⟩ := List.mem_map.mp r
    exact draw_ok h bad _ _ _
end PropertyB41.SmallOrders
