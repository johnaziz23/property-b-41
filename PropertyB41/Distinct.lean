import PropertyB41.Panel
import PropertyB41.Assembly

namespace PropertyB41.Scores
variable {α : Type} [DecidableEq α]

def guarded (f : Score α) : Score α := fun e g h j =>
  if [e,g,h,j].Nodup then f e g h j else 0

private theorem omit_point {L : List α} (nd : L.Nodup) (e : α) (f : α → Int) :
    total L (fun x => if x ≠ e then f x else 0) = total (L.erase e) f := by
  by_cases he : e ∈ L
  · rw [splitOff he]
    simp only [ne_eq,not_true_eq_false,ite_false,Int.zero_add]
    exact congr _ _ fun x hx => ite_eq_left (nd.mem_erase_iff.mp hx).1
  · rw [List.erase_of_not_mem he]
    exact congr _ _ fun x hx => ite_eq_left (fun eq : x = e => he (eq ▸ hx))

private theorem omit_two {L : List α} (nd : L.Nodup) (e g : α) (f : α → Int) :
    total L (fun x => if x ≠ e then if x ≠ g then f x else 0 else 0) =
      total ((L.erase e).erase g) f := by
  rw [omit_point nd,omit_point (nd.erase _)]

theorem quad_guard {L : List α} (nd : L.Nodup) (f : Score α) :
    quad L (guarded f) =
    pairs L (fun e g => pairs ((L.erase e).erase g) (f e g)) := by
  unfold quad pairs
  apply congr
  intro e he
  rw [← omit_point nd]
  apply congr
  intro g hg
  by_cases ge : g = e
  · subst g; simp [guarded]
  simp only [ite_eq_left ge]
  rw [← omit_two nd]
  apply congr
  intro h hh
  by_cases eh : h = e
  · subst h; simp [guarded]
  by_cases gh : h = g
  · subst h; simp [guarded,ge]
  simp only [ite_eq_left eh,ite_eq_left gh]
  rw [← omit_point ((nd.erase e).erase g),← omit_two nd]
  apply congr
  intro j hj
  simp only [guarded,List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]
  split <;> split <;> grind

end PropertyB41.Scores

namespace PropertyB41.Order
open Scores
variable {α : Type} [DecidableEq α] {H : Board α} (π : Order H)

/-- One permutation's signed panel contribution, without any compressed
counting. The weight function can depend on the whole permutation. -/
noncomputable def score (z : List α → Int) : Score (List α) :=
  guarded fun e f g h => (z e * z e + 39 * z e * z f) * path π.U π.P e f g h

theorem score_ok (sz : H.length = 40) (nd : H.Nodup) (uniform : Uniform H)
    (bad : ¬ Colourable H) (z : List α → Int) :
    0 ≤ quad H (π.score z) := by
  unfold score
  rw [quad_guard nd]
  have ok := π.panel sz uniform bad z
  unfold conditional rest pairs at *
  simp only [scale]
  exact ok

end PropertyB41.Order
