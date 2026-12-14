import PropertyB41.Assemble28

namespace PropertyB41.Case28
open Scores

private theorem found {α : Type} {L : List (List α)} {j k : Nat} {v : α}
    (m : (L[j]?.getD [])[k]? = some v) : v ∈ L.flatten := by
  cases h : L[j]? with
  | none => simp [h] at m
  | some b =>
    rw [h] at m
    exact List.mem_flatten.mpr ⟨b,List.mem_of_getElem? h,List.mem_of_getElem? m⟩

-- No faith in the external permutation or class finder is required.
theorem represented {a b c d : Row} (ha : RowAt 28 a) (hb : RowAt 28 b)
    (hc : RowAt 28 c) (hd : RowAt 28 d) (nd : [a,b,c,d].Nodup) :
    ∃ v ∈ ledger, ∃ r ∈ renamings, relabel v.1 r = shape a b c d := by
  obtain ⟨k,yes⟩ := certified _ (complete ha hb hc hd)
  unfold matchesRow at yes
  split at yes
  next lt =>
    have small : ∀ j ∈ List.range 6,
        let p := duplicateCodes[j]?.getD (4,4)
        p.1 < p.2 ∧ p.2 < 4 := by decide +kernel
    obtain ⟨u,v⟩ := small k (List.mem_range.mpr lt)
    exact False.elim (not_clone ha hb hc hd nd u v yes)
  next =>
    dsimp only at yes
    split at yes
    next v r m h =>
      have entry := found m
      rw [flatten_batches] at entry
      exact ⟨v,entry,r,List.mem_of_getElem? h,of_decide_eq_true (by simpa using yes)⟩
    next => contradiction

def ZeroOnClones (f : Score Row) : Prop := ∀ a b c d, ¬[a,b,c,d].Nodup → f a b c d = 0

theorem repeated (rs : List (Nat × Rule)) : ZeroOnClones (weighted (compile rs)) := by
  intro a b c d nd
  induction rs with
  | nil => rfl
  | cons t rs ih =>
    have z : t.2.score a b c d = 0 := by
      cases t.2 <;> simp only [Rule.score,guarded,ite_eq_right nd]
    unfold weighted compile at *
    simp only [List.map_cons,cons,z,Int.mul_zero,Int.zero_add,ih]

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

theorem repeated_orbit : ZeroOnClones (orbit (weighted tests28)) := by
  have h2 := plus_z (repeated rules) (x12 (repeated rules))
  have h3 := plus_z (plus_z h2 (x23 h2)) (x12 (x23 h2))
  exact plus_z (plus_z h3 (x34 h3)) (plus_z (x23 (x34 h3)) (x12 (x23 (x34 h3))))

/-- The agreement theorem in Finish28 shows that the 24 stored scores per class give the same sum
as the direct uncompressed semantic evaluation. No sign hypothesis. -/
def EvaluationAgreement : Prop :=
  ∀ a b c d, RowAt 28 a → RowAt 28 b → RowAt 28 c → RowAt 28 d →
    [a,b,c,d].Nodup → ∀ v ∈ ledger, ∀ r ∈ renamings,
    relabel v.1 r = shape a b c d → orbit (weighted tests28) a b c d = v.2.sum

theorem close28 (eval : EvaluationAgreement) : ∀ H, Normal 28 H → Colourable H := by
  apply from_negative
  intro a b c d ha hb hc hd
  by_cases nd : [a,b,c,d].Nodup
  · obtain ⟨v,m,r,k,p⟩ := represented ha hb hc hd nd
    have g := List.all_eq_true.mp ledger_signs v m
    simp only [good,Bool.and_eq_true,decide_eq_true_eq] at g
    have lt : v.2.sum < 0 := g.2
    have eq := eval a b c d ha hb hc hd nd v m r k p
    rw [← eq] at lt
    exact ⟨Int.le_of_lt lt,fun _ => lt⟩
  · exact ⟨Int.le_of_eq (repeated_orbit a b c d nd),fun h => (nd h).elim⟩

end PropertyB41.Case28
