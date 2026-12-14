import PropertyB41.Repair
import PropertyB41.Weights
namespace PropertyB41
open Scores
variable {α : Type}

private theorem unit_hit {L : List α} {f : α → Int}
    (nn : ∀ x ∈ L, 0 ≤ f x) {y} (mem : y ∈ L) (hit : 1 ≤ f y) :
    1 ≤ total L f := by
  classical
  rw [splitOff mem f]
  have tail : 0 ≤ total (L.erase y) f := nonneg (fun x h => nn x (List.mem_of_mem_erase h))
  omega

structure Order (H : Board α) where
  red : α → Prop
  blue : α → Prop
  free : List α
  nd : free.Nodup
  apart : ∀ y, red y → ¬ blue y
  fresh : ∀ y ∈ free, ¬ red y ∧ ¬ blue y
  partition : ∀ A ∈ H, ∀ y ∈ A, red y ∨ blue y ∨ y ∈ free

def rest {β : Type} [DecidableEq β] (L : List β) (e : β) := L.erase e

private theorem step {β : Type} [DecidableEq β] {L : List β} (sz : L.length = 40)
    (u : β → Int) (v : β → β → Int) (diag : ∀ x, v x x = 0) {e f : β}
    (he : e ∈ L) (hf : f ∈ L.erase e) :
    pairs ((L.erase e).erase f) (path u v e f) = 38 * 37 * mixedCount L u v := by
  have p := (List.perm_cons_erase he).trans ((List.perm_cons_erase hf).cons e)
  rw [path_identity e f _ _ u v diag, ← invariant p]
  rw [List.length_erase_of_mem hf,List.length_erase_of_mem he,sz]

namespace Order
variable {H : Board α} (π : Order H)
open Classical in
noncomputable def U (e : List α) : Int :=
  if Solid π.red e ∨ Solid π.blue e then 1 else 0
open Classical in
noncomputable def P (e f : List α) : Int :=
  if e ≠ f ∧ Pivot e f π.red π.blue π.free then 1 else 0

theorem budget (uniform : Uniform H) (bad : ¬ Colourable H) :
    0 ≤ mixedCount H π.U π.P := by
  have a : ∀ e ∈ H, 0 ≤ π.U e := by intros; unfold U; split <;> decide
  have b : ∀ e, ∀ f ∈ H, 0 ≤ π.P e f := by intros; unfold P; split <;> decide
  have c : ∀ e ∈ H, 0 ≤ total H (π.P e) := fun e _ => nonneg (b e)
  unfold mixedCount
  rcases error_or_pivot bad π.free π.red π.blue π.nd π.apart π.fresh π.partition with
    ⟨e,m,h⟩ | ⟨e,m,f,o,h⟩
  · have := unit_hit a m (by simp [U,h])
    have := nonneg c
    omega
  · have ne : e ≠ f := by
      intro eq
      subst f
      obtain ⟨_,x,_,_,_,_,only,_⟩ := h
      have sub : e ⊆ [x] := fun z hz => List.mem_singleton.mpr (only z hz hz)
      have len := (uniform e m).2.length_le_of_subset sub
      rw [(uniform e m).1] at len
      simp at len
    have inner := unit_hit (b e) o (by simp [P,ne,h])
    have := unit_hit c m inner
    have := nonneg a
    omega

variable [DecidableEq α]

noncomputable def conditional (e f : List α) :=
  pairs (rest (rest H e) f) (path π.U π.P e f)

theorem conditional_eq (sz : H.length = 40) {e f : List α} (he : e ∈ H) (hf : f ∈ rest H e) :
    π.conditional e f = 38 * 37 * mixedCount H π.U π.P := by
  exact step sz π.U π.P (by intro x; simp [P]) he hf

theorem panel (sz : H.length = 40) (uniform : Uniform H) (bad : ¬ Colourable H)
    (z : List α → Int) :
    0 ≤ pairs H (fun e f => (z e * z e + 39 * z e * z f) * π.conditional e f) := by
  apply panel_nonneg H z 39 (by decide) (by omega) π.conditional
    (38 * 37 * mixedCount H π.U π.P)
  · exact Int.mul_nonneg (by decide) (π.budget uniform bad)
  · exact fun _ h _ j => π.conditional_eq sz h j
end Order
end PropertyB41
