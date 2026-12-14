import PropertyB41.Distinct
namespace PropertyB41.Surplus
open Scores
variable {α β : Type}

-- The same observation covers a colouring, a vertex or a vertex pair.
structure Test (α : Type) where
  value : α → Int
  target : Int

def Valid (L : List α) (t : Test α) := t.target ≤ total L t.value
def gap (t : Test α) (L : List α) := total L t.value - t.target

def last (t : Test α) (e f g h : α) :=
  37 * t.value h + (t.value e + t.value f + t.value g - t.target)

def sq (k : Int) (z : α → Int) (x y : α) := z x * z x + k * z x * z y

theorem zeros (L : List α) (f : α → Int) (h : ∀ x, f x = 0) :
    total L f = 0 := by rw [funext h,zero]

variable [DecidableEq α]
theorem rest_sum (L : List α) (t : Test α) (len : L.length = 40)
    {e f g : α} (he : e ∈ L) (hf : f ∈ L.erase e) (hg : g ∈ (L.erase e).erase f) :
    total (((L.erase e).erase f).erase g) (last t e f g) = 37 * gap t L := by
  unfold last gap
  rw [add,scale,constant,List.length_erase_of_mem hg,List.length_erase_of_mem hf,
    List.length_erase_of_mem he,len,splitOff he,splitOff hf,splitOff hg]
  omega

-- Any subcollection of tests may be chosen after the first three rows.
theorem triple_ok (L : List α) (nd : L.Nodup) (len : L.length = 40)
    (bank : α → α → α → List (Test α))
    (ok : ∀ e f g, ∀ t ∈ bank e f g, Valid L t) :
    0 ≤ quad L (guarded fun e f g h => total (bank e f g) fun t => last t e f g h) := by
  rw [quad_guard nd]
  unfold pairs
  apply nonneg; intro e he
  apply nonneg; intro f hf
  apply nonneg; intro g hg
  rw [swap]
  apply nonneg; intro t ht
  rw [rest_sum L t len he hf hg]
  have := ok e f g t ht
  unfold Valid at this
  unfold gap; omega

theorem pairs_swap (L : List α) (K : List β) (f : α → α → β → Int) :
    pairs L (fun x y => total K (f x y)) =
      total K (fun z => pairs L (fun x y => f x y z)) := by
  unfold pairs
  rw [swap K]
  exact Scores.congr _ _ fun x _ => swap (L.erase x) K (f x)

-- Any vector feature, computed in a common frame once e,f are fixed.
theorem pair_ok (L : List α) (nd : L.Nodup) (len : L.length = 40)
    (bank : α → α → List (α → Int)) :
    0 ≤ quad L (guarded fun e f g h => total (bank e f) fun z => sq 37 z g h) := by
  rw [quad_guard nd]
  unfold pairs
  apply nonneg; intro e he
  apply nonneg; intro f hf
  change 0 ≤ pairs ((L.erase e).erase f) (fun g h => total (bank e f) fun z => sq 37 z g h)
  rw [pairs_swap]
  apply nonneg; intro z _
  apply square_nonneg _ z 37 (by decide)
  rw [List.length_erase_of_mem hf,List.length_erase_of_mem he,len]
  decide

def rooted (t : Test α) (z : α → Int) (e f g h : α) :=
  sq 38 z f g * last t e f g h

theorem one_root (L : List α) (len : L.length = 40)
    (t : Test α) (ok : Valid L t) (z : α → Int) {e : α} (he : e ∈ L) :
    0 ≤ total (L.erase e) (fun f =>
      pairs ((L.erase e).erase f) (rooted t z e f)) := by
  have nn := square_nonneg (L.erase e) z 38 (by decide)
    (by rw [List.length_erase_of_mem he,len]; decide)
  have cost : 0 ≤ 37 * gap t L := by unfold Valid at ok; unfold gap; omega
  refine Int.le_trans (Int.mul_nonneg nn cost) (Int.le_of_eq ?_)
  unfold pairs rooted
  rw [← scaleR]
  apply Scores.congr; intro f hf
  rw [← scaleR]
  apply Scores.congr; intro g hg
  dsimp only
  rw [scale,rest_sum L t len he hf hg]
  rfl

theorem rooted_ok (L : List α) (nd : L.Nodup) (len : L.length = 40)
    (bank : α → List (Test α × (α → Int)))
    (ok : ∀ e, ∀ p ∈ bank e, Valid L p.1) :
    0 ≤ quad L (guarded fun e f g h => total (bank e) fun p => rooted p.1 p.2 e f g h) := by
  rw [quad_guard nd]
  unfold pairs
  apply nonneg; intro e he
  have eq : ∀ f, total ((L.erase e).erase f) (fun g =>
      total (((L.erase e).erase f).erase g) fun h =>
      total (bank e) fun p => rooted p.1 p.2 e f g h) =
      total (bank e) fun p => pairs ((L.erase e).erase f) (rooted p.1 p.2 e f) :=
    fun f => pairs_swap ((L.erase e).erase f) (bank e) (fun g h p => rooted p.1 p.2 e f g h)
  simp only [eq]
  rw [swap]
  exact nonneg fun p hp => one_root L len p.1 (ok e p hp) p.2 he

-- 38*39 times the "old" test to clear both denominators.
def globalScore (t : Test α) (z : α → Int) (e f g _h : α) :=
  sq 39 z e f * (38 * t.value g + (t.value e + t.value f - t.target))

theorem global_ok (L : List α) (nd : L.Nodup) (len : L.length = 40)
    (bank : List (Test α × (α → Int))) (ok : ∀ p ∈ bank, Valid L p.1) :
    0 ≤ quad L (guarded fun e f g h => total bank fun p => globalScore p.1 p.2 e f g h) := by
  rw [quad_guard nd]
  have eq : ∀ e f, pairs ((L.erase e).erase f) (fun g h => total bank
      fun p => globalScore p.1 p.2 e f g h) =
      total bank fun p => pairs ((L.erase e).erase f) (globalScore p.1 p.2 e f) :=
    fun e f => pairs_swap ((L.erase e).erase f) bank (fun g h p => globalScore p.1 p.2 e f g h)
  simp only [eq]
  rw [pairs_swap]
  apply nonneg; intro p hp
  have nn := square_nonneg L p.2 39 (by decide) (by rw [len]; decide)
  have cost : 0 ≤ 37 * (38 * gap p.1 L) := by
    have := ok p hp
    unfold Valid at this; unfold gap; omega
  refine Int.le_trans (Int.mul_nonneg nn cost) (Int.le_of_eq ?_)
  unfold pairs
  rw [← scaleR]
  apply Scores.congr; intro e he
  rw [← scaleR]
  apply Scores.congr; intro f hf
  have size : ((L.erase e).erase f).length = 38 := by
    rw [List.length_erase_of_mem hf,List.length_erase_of_mem he,len]
  have aux : ∀ g ∈ (L.erase e).erase f,
      total (((L.erase e).erase f).erase g) (globalScore p.1 p.2 e f g) =
      37 * (sq 39 p.2 e f * (38 * p.1.value g + (p.1.value e + p.1.value f - p.1.target))) := by
    intro g hg
    unfold globalScore
    rw [constant,List.length_erase_of_mem hg,size]
    rfl
  dsimp only
  rw [Scores.congr _ _ aux,scale,scale,add,scale,constant,size]
  unfold gap sq
  rw [splitOff he,splitOff hf]
  have n : ((38 : Nat) : Int) = 38 := rfl
  rw [n]
  grind
end PropertyB41.Surplus
