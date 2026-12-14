import PropertyB41.Scores

namespace PropertyB41
open Scores
abbrev Row := List Nat
abbrev Tests := List (Nat × Score Row)

/-- Integer scores after clearing common positive denominators. A score
on a repeated row must be zero in the intended instantiation. -/
def SoundAt (n : Nat) (T : Tests) : Prop :=
  ∀ H, Normal n H → ¬ Colourable H → ∀ t ∈ T, 0 ≤ quad H t.2

def RowAt (n : Nat) (e : Row) :=
  e.length = 5 ∧ e.Nodup ∧ canon e = e ∧ e ⊆ List.range n

/-- A pointwise statement about four rows only; no hypothesis about a
non-colourable board is part of this obligation. -/
def NegativeAt (n : Nat) (T : Tests) : Prop :=
  ∀ a b c d, RowAt n a → RowAt n b → RowAt n c → RowAt n d →
    let v := orbit (weighted T) a b c d
    v ≤ 0 ∧ ([a,b,c,d].Nodup → v < 0)

theorem exclude {n : Nat} {T : Tests} (sound : SoundAt n T) (neg : NegativeAt n T)
    (H : Rows) (h : Normal n H) : Colourable H := by
  apply Classical.byContradiction
  intro bad
  have nn := weighted_ok H T (sound H h bad)
  have ok : ∀ a ∈ H, RowAt n a := fun a ha =>
    ⟨(h.uniform a ha).1, (h.uniform a ha).2, h.ordered a ha, h.supp a ha⟩
  have le : ∀ a ∈ H, ∀ b ∈ H, ∀ c ∈ H, ∀ d ∈ H, orbit (weighted T) a b c d ≤ 0 :=
    fun a ha b hb c hc d hd => (neg a b c d (ok a ha) (ok b hb) (ok c hc) (ok d hd)).1
  have ex : ∃ a b c d tail, H = a::b::c::d::tail := by
    have sz := h.size
    match H with
    | [] | [_] | [_,_] | [_,_,_] => simp at sz
    | a::b::c::d::tl => exact ⟨a,b,c,d,tl,rfl⟩
  obtain ⟨a,b,c,d,tl,eq⟩ := ex
  have ma : a ∈ H := by simp [eq]
  have mb : b ∈ H := by simp [eq]
  have mc : c ∈ H := by simp [eq]
  have md : d ∈ H := by simp [eq]
  have nd : [a,b,c,d].Nodup := by
    have : (H.take 4).Nodup := h.distinct.take
    rw [eq] at this
    exact this
  have lt := (neg a b c d (ok a ma) (ok b mb) (ok c mc) (ok d md)).2 nd
  have q := negative le ma mb mc md lt
  rw [orbit_sum] at q
  omega

/-- Conditional: the eight witnesses must still be supplied and verified. -/
theorem from_certificates
    (checks : ∀ n, 21 ≤ n → n ≤ 28 → ∃ T, SoundAt n T ∧ NegativeAt n T) :
    LowerBound41 := by
  apply normal_iff.mpr
  intro n lo hi
  obtain ⟨T,s,g⟩ := checks n lo hi
  exact exclude s g

end PropertyB41
