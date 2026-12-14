import PropertyB41.Scores
namespace PropertyB41.Scores
variable {α : Type} {L : List α}

theorem perm {K : List α} (p : L.Perm K) (f : α → Int) :
    total L f = total K f := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [cons,ih]
  | swap => simp only [cons]; omega
  | trans _ _ ih ij => exact ih.trans ij

theorem constant (L : List α) (z : Int) :
    total L (fun _ => z) = (L.length : Int) * z := by
  induction L with
  | nil => simp
  | cons x L ih => simp only [cons,ih,List.length_cons]; grind

theorem congr (f g : α → Int) (h : ∀ x ∈ L, f x = g x) : total L f = total L g :=
  congrArg List.sum (List.map_congr_left h)

theorem scaleR (L : List α) (f : α → Int) (z : Int) :
    total L (fun x => f x * z) = total L f * z := by
  rw [Int.mul_comm (total L f),← scale]
  exact congr _ _ (fun x _ => Int.mul_comm _ _)

variable [DecidableEq α]
def pairs (L : List α) (g : α → α → Int) :=
  total L fun x => total (L.erase x) (g x)

theorem splitOff {x : α} (hx : x ∈ L) (z : α → Int) :
    total L z = z x + total (L.erase x) z :=
  (perm (List.perm_cons_erase hx) z).trans (cons x _ _)

/-- Exact expectation identity underlying the pair, local, old and panel
tests. The entries can have either sign. Use once per feature coordinate. -/
theorem square_identity (L : List α) (z : α → Int) (k : Int)
    (len : (L.length : Int) = k + 1) :
    pairs L (fun x y => z x * z x + k * z x * z y) =
    k * (total L z * total L z) := by
  unfold pairs
  rw [← scaleR L z, ← scale]
  apply congr
  intro x hx
  rw [add,constant,scale]
  have eq : ((L.erase x).length : Int) = k := by
    have pos := List.length_pos_of_mem hx
    rw [List.length_erase_of_mem hx]; omega
  have s := splitOff hx z
  rw [eq,s]
  grind

theorem square_nonneg (L : List α) (z : α → Int) (k : Int) (hk : 0 ≤ k)
    (len : (L.length : Int) = k + 1) :
    0 ≤ pairs L (fun x y => z x * z x + k * z x * z y) := by
  rw [square_identity L z k len]
  apply Int.mul_nonneg hk
  by_cases h : 0 ≤ total L z
  · exact Int.mul_nonneg h h
  · have a : 0 ≤ -total L z := by omega
    have := Int.mul_nonneg a a; grind

def mixedCount (L : List α) (U : α → Int) (P : α → α → Int) : Int :=
  total L U + total L (fun x => total L (P x)) - 1

def incident (P : α → α → Int) (x y : α) := P x y + P y x

def path (U : α → Int) (P : α → α → Int) (e f g h : α) : Int :=
  U e + U f - 1 + incident P e f +
    38 * (U g + incident P e g + incident P f g) + 38 * 37 * P g h

omit [DecidableEq α] in
private theorem peel (e : α) (R : List α) (U : α → Int) (P : α → α → Int)
    (d : P e e = 0) :
    mixedCount (e :: R) U P =
      U e + total R (incident P e) + mixedCount R U P := by
  unfold mixedCount incident
  simp only [cons,d,add]
  omega

theorem path_identity (e f : α) (R : List α) (len : R.length = 38)
    (U : α → Int) (P : α → α → Int) (diag : ∀ x, P x x = 0) :
    pairs R (path U P e f) = 38 * 37 * mixedCount (e::f::R) U P := by
  have row : ∀ x ∈ R, total (R.erase x) (path U P e f x) =
      37 * (U e + U f - 1 + incident P e f) +
      38 * 37 * ((U x + incident P e x + incident P f x) + total R (P x)) := by
    intro x hx
    unfold path
    rw [add,constant,scale,List.length_erase_of_mem hx,len,splitOff hx (P x),diag]
    omega
  unfold pairs
  rw [congr _ _ row,add,constant,len,scale,add,add,add,peel e _ U P (diag e),
      peel f _ U P (diag f),cons]
  unfold mixedCount
  omega

omit [DecidableEq α] in
theorem invariant (p : L.Perm (e::f::R)) (U : α → Int) (P : α → α → Int) :
    mixedCount L U P = mixedCount (e::f::R) U P := by
  unfold mixedCount
  rw [perm p U,perm p (fun x => total L (P x))]
  simp only [perm p]

/-- Multiplying by signed weights is safe only after taking both outer
rows. Every conditional inner sum has the same value. -/
theorem panel_nonneg (L : List α) (z : α → Int) (k : Int) (hk : 0 ≤ k)
    (len : (L.length : Int) = k + 1) (V : α → α → Int) (B : Int)
    (b : 0 ≤ B) (agree : ∀ e ∈ L, ∀ f ∈ L.erase e, V e f = B) :
    0 ≤ pairs L (fun e f => (z e * z e + k * z e * z f) * V e f) := by
  have s := Int.mul_nonneg (square_nonneg L z k hk len) b
  refine Int.le_trans s (Int.le_of_eq ?_)
  unfold pairs
  rw [← scaleR]
  apply congr
  intro e he
  rw [← scaleR]
  apply congr
  intro f hf
  simp only [agree e he f hf]

end PropertyB41.Scores
