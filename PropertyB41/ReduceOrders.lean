import PropertyB41.Meaning
namespace PropertyB41.Engine
open Case28 Scores Surplus

def compilePlan (n : Nat) (rs : Plan) : Tests :=
  (rs.entries.map fun r => (price r, meaning n r.2)) ++
  (rs.capacities.map fun r => (1482*r.1, limitScore n r.2.1 r.2.2))

theorem sound_plan {n : Nat} (lo : 26 ≤ n) (hi : n ≤ 28) (rs : Plan) :
    SoundAt n (compilePlan n rs) := by
  intro H h bad t ht
  rcases List.mem_append.mp ht with m|m
  · obtain ⟨r,_,rfl⟩ := List.mem_map.mp m
    exact sound_rule lo h bad r.2
  · obtain ⟨r,_,rfl⟩ := List.mem_map.mp m
    exact limit_ok hi h r.2.1 r.2.2

def Ready (rs : Plan) := rs.entries.all (fun r => supported r.2) = true

theorem unfold_plan (n : Nat) (rs : Plan) (a b c d : Row) :
    weighted (compilePlan n rs) a b c d =
    total rs.entries (fun r => (price r : Int) * meaning n r.2 a b c d) +
    total rs.capacities (fun r => ((1482*r.1 : Nat) : Int) * limitScore n r.2.1 r.2.2 a b c d) := by
  simp only [weighted,compilePlan,total,List.map_append,List.sum_append,List.map_map,Function.comp_def]

theorem agree {n u p} {rs : Plan} (h : Ready rs) (t : Live n u p) :
    Related p (weighted (compilePlan n rs)) (score n rs u) := by
  intro a b c d i j k l A B C D nd
  rw [unfold_plan,score]
  congr 1
  · apply Scores.congr
    intro r m
    rw [ruleN t A B C D nd r.2 (List.all_eq_true.mp h r m)]
  · apply Scores.congr
    intro r _
    rw [cap_eq t A B C D nd]

theorem zero_plan (n : Nat) (rs : Plan) : ZeroOnClones (weighted (compilePlan n rs)) := by
  intro a b c d nd
  rw [unfold_plan]
  have z (r : Rule) : meaning n r a b c d = 0 := by
    cases r <;> simp only [meaning,guarded,ite_eq_right nd]
  simp only [z,limitScore,guarded,ite_eq_right nd,Int.mul_zero,zero,Int.add_zero]

private theorem plus_z {f g : Score Row} (x : ZeroOnClones f) (y : ZeroOnClones g) :
    ZeroOnClones (plus f g) := by
  intro a b c d h
  rw [plus,x _ _ _ _ h,y _ _ _ _ h]; rfl

private theorem x12 {f : Score Row} (x : ZeroOnClones f) : ZeroOnClones (s12 f) := by
  intro a b c d h
  exact x b a c d (fun p => h ((List.Perm.swap a b [c,d]).nodup_iff.mp p))
private theorem x23 {f : Score Row} (x : ZeroOnClones f) : ZeroOnClones (s23 f) := by
  intro a b c d h
  exact x a c b d (fun p => h (((List.Perm.swap b c [d]).cons a).nodup_iff.mp p))
private theorem x34 {f : Score Row} (x : ZeroOnClones f) : ZeroOnClones (s34 f) := by
  intro a b c d h
  exact x a b d c (fun p => h ((((List.Perm.swap c d []).cons b).cons a).nodup_iff.mp p))

theorem orbit_zero {f : Score Row} (x : ZeroOnClones f) : ZeroOnClones (orbit f) := by
  have h2 := plus_z x (x12 x)
  have h3 := plus_z (plus_z h2 (x23 h2)) (x12 (x23 h2))
  exact plus_z (plus_z h3 (x34 h3)) (plus_z (x23 (x34 h3)) (x12 (x23 (x34 h3))))

theorem extend_row {n a} (hi : n ≤ 28) (h : RowAt n a) : RowAt 28 a :=
  ⟨h.1,h.2.1,h.2.2.1,fun _ m => (List.range_sublist.mpr hi).subset (h.2.2.2 m)⟩

theorem negative_plan {n : Nat} {rs : Plan} (lo : 26 ≤ n) (hi : n ≤ 28)
    (ready : Ready rs) (checked : ledger.all (negative n rs) = true) :
    NegativeAt n (compilePlan n rs) := by
  intro a b c d ha hb hc hd
  by_cases nd : [a,b,c,d].Nodup
  · have A := extend_row hi ha
    have B := extend_row hi hb
    have C := extend_row hi hc
    have D := extend_row hi hd
    obtain ⟨v,m,r,hr,eq⟩ := represented A B C D nd
    have route := List.all_eq_true.mp routing r hr
    simp only [Bool.and_eq_true] at route
    obtain ⟨⟨i,j,k,l⟩,order,bits⟩ := List.any_eq_true.mp route.2
    obtain ⟨x,y,z,w⟩ := decode a b c d r A B C D i j k l bits
    have h : ∀ s ∈ [d,c,b,a], RowAt 28 s := by
      intro s hs
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl|rfl|rfl|rfl <;> assumption
    have outside : ∀ x, n ≤ x → retag r [d,c,b,a] x = 0 := by
      intro q hq
      have off {s} (t : RowAt n s) : q ∉ s :=
        fun h' => Nat.not_lt_of_ge hq (List.mem_range.mp (t.2.2.2 h'))
      have blank : place q [d,c,b,a] = 0 := by
        simp [place,off ha,off hb,off hc,off hd]
      rw [retag,blank]
      exact beq_iff_eq.mp (List.all_eq_true.mp ren_zero r hr)
    have enough : 7 ≤ v.1[0]?.getD 0 := of_decide_eq_true (List.all_eq_true.mp spare v m)
    have t := trimmed hi outside v.1 (by omega) (build_frame _ h _ _ (of_decide_eq_true route.1) eq)
    have sem := orbit_related (agree ready t) x y z w nd
    have val : orbit (weighted (compilePlan n rs)) a b c d = value n rs v :=
      sem.trans (unchanged _ _ order)
    have lt : value n rs v < 0 := of_decide_eq_true (List.all_eq_true.mp checked v m)
    rw [← val] at lt
    exact ⟨Int.le_of_lt lt,fun _ => lt⟩
  · exact ⟨Int.le_of_eq (orbit_zero (zero_plan n rs) a b c d nd),fun h => (nd h).elim⟩

theorem close {n : Nat} {rs : Plan} (lo : 26 ≤ n) (hi : n ≤ 28)
    (ready : Ready rs) (checked : ledger.all (negative n rs) = true) :
    ∀ H, Normal n H → Colourable H :=
  exclude (sound_plan lo hi rs) (negative_plan lo hi ready checked)

end PropertyB41.Engine
