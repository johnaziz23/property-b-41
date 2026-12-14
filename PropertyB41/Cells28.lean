import PropertyB41.Shapes28
import PropertyB41.Rules28

namespace PropertyB41.Case28
open Scores Surplus
variable {α β : Type}

theorem tsum_map (L : List α) (f : α → β) (g : β → Int) :
    total (L.map f) g = total L (fun x => g (f x)) := by
  simp [total,Function.comp_def]

theorem tsum_flat (L : List α) (f : α → List β) (g : β → Int) :
    total (L.flatMap f) g = total L (fun x => total (f x) g) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [cons,← ih,List.flatMap_cons]
    simp only [total,List.map_append,List.sum_append]

theorem tsum_filter (L : List α) (p : α → Bool) (g : α → Int) :
    total (L.filter p) g = total L (fun x => if p x then g x else 0) := by
  induction L with
  | nil => rfl
  | cons x L ih => cases h : p x <;> simp [h,ih]

theorem tsum_sub (L : List α) (f g : α → Int) :
    total L (fun x => f x - g x) = total L f - total L g := by
  induction L with
  | nil => rfl
  | cons x L ih => simp only [cons,ih]; omega

def indicator (p : Nat → Bool) (x : Nat) : Int := if p x then 1 else 0
def number (p : Nat → Bool) := ((V.filter p).length : Int)
theorem sum_one (p : Nat → Bool) : total V (indicator p) = number p := by
  have h := tsum_filter V p (fun _ => 1)
  rw [constant,Int.mul_one] at h
  exact h.symm

-- Count ordered pairs in two selected sets, excluding the diagonal.
theorem sum_two (p q : Nat → Bool) :
    total orderedPairs (fun r => if p r.1 && q r.2 then 1 else 0) =
      number p * number q - number (fun x => p x && q x) := by
  unfold orderedPairs
  rw [tsum_flat,← sum_one,← sum_one,← sum_one,← scaleR,← tsum_sub]
  apply Scores.congr; intro x hx
  rw [tsum_map]
  have h := splitOff hx (indicator q)
  rw [(show V.Nodup from List.nodup_range).erase_eq_filter] at h
  by_cases m : p x = true
  · have eq : V.filter (fun y => x != y) = V.filter (fun y => y != x) := by
      apply List.filter_congr; intro y _
      exact bne_comm
    rw [eq]
    simp only [m,Bool.true_and]
    change total _ (indicator q) = _
    have px : indicator p x = 1 := by simp [indicator,m]
    have pq : indicator (fun t => p t && q t) x = indicator q x := by simp [indicator,m]
    rw [px,pq,Int.one_mul]; omega
  · simp [indicator,m]

def belongs (a b c : Row) (i : Nat) := fun x => cell a b c x == i
def inside (a b c : Row) (i : Nat) (r : Row) :=
  fun x => belongs a b c i x && r.contains x
def occupancy (a b c : Row) (i : Nat) (r : Row) := number (inside a b c i r)
def population (a b c : Row) (i : Nat) := number (belongs a b c i)

private theorem count_point (a b c r : Row) (i : Nat) :
    total (probes (.degreeAt i) a b c) (fun t => t.value r) = occupancy a b c i r := by
  unfold occupancy
  rw [probes,tsum_map,tsum_filter,← sum_one]
  apply Scores.congr; intro x _
  simp [point,bit,indicator,inside,belongs]
  split <;> split <;> simp_all

theorem point_formula (a b c d : Row) (i : Nat) :
    let N := occupancy a b c i
    total (probes (.degreeAt i) a b c) (fun t => last t a b c d) =
      37 * N d + (N a + N b + N c - population a b c i * 7) := by
  have price : total (probes (.degreeAt i) a b c) (fun t => t.target) =
      population a b c i * 7 := by
    rw [probes,tsum_map]
    exact constant _ 7
  simp only [last,add,scale,tsum_sub,price,count_point]

private theorem fee_two (i j : Nat) (a b c : Row) :
    total (probes (.two i j) a b c) (fun t => t.target) =
      total orderedPairs (fun r => if belongs a b c i r.1 && belongs a b c j r.2 then 1 else 0) := by
  rw [probes,tsum_map,tsum_filter]; rfl
end PropertyB41.Case28

namespace PropertyB41.Case28
open Scores Surplus
private theorem overlap (i j : Nat) (a b c : Row) (p : Nat → Bool) :
    number (fun x => (belongs a b c i x && p x) && (belongs a b c j x && p x)) =
      if i = j then number (fun x => belongs a b c i x && p x) else 0 := by
  by_cases h : i = j
  · subst j; simp
  rw [ite_eq_right h]
  have no : (fun x => (belongs a b c i x && p x) && (belongs a b c j x && p x)) =
      (fun _ => false) := by
    funext x
    simp [belongs]
    grind
  rw [no]; simp [number]

private theorem count_both (a b c r : Row) (i j : Nat) :
    total (probes (.two i j) a b c) (fun t => t.value r) =
      occupancy a b c i r * occupancy a b c j r -
      (if i = j then occupancy a b c i r else 0) := by
  rw [probes,tsum_map,tsum_filter]
  have main := sum_two (inside a b c i r) (inside a b c j r)
  unfold inside at main
  rw [overlap] at main
  refine Eq.trans ?_ main
  apply Scores.congr
  intro xy _
  simp only [both,belongs,Bool.and_eq_true,List.contains_iff_mem]
  split <;> split <;> grind

def prod (i j : Nat) (f : Nat → Int) := f i * f j - if i = j then f i else 0

theorem both_formula (a b c d : Row) (i j : Nat) :
    let N := fun r => prod i j (fun k => occupancy a b c k r)
    total (probes (.two i j) a b c) (fun t => last t a b c d) =
      37 * N d + (N a + N b + N c - prod i j (population a b c)) := by
  have fee := fee_two i j a b c
  rw [sum_two] at fee
  have h := overlap i j a b c (fun _ => true)
  simp only [Bool.and_true] at h
  rw [h] at fee
  simp only [last,add,scale,tsum_sub,fee,count_both,prod,population]

-- Known incidences follow from the three bits of the selected cell.
private theorem fixed (a b c r : Row) (i k : Nat)
    (digit : ∀ x, column (cell a b c x) k = if x ∈ r then 1 else 0) :
    occupancy a b c i r = population a b c i * (column i k : Int) := by
  unfold occupancy population
  rw [← sum_one,← sum_one,← scaleR]
  apply Scores.congr
  intro x _
  by_cases z : cell a b c x = i
  · subst i
    by_cases u : x ∈ r <;> simp [indicator,inside,belongs,digit,u]
  · simp [indicator,inside,belongs,z]

private theorem digits (a b c : Row) (x : Nat) :
    let i := cell a b c x
    column i 0 = (if x ∈ a then 1 else 0) ∧
    column i 1 = (if x ∈ b then 1 else 0) ∧
    column i 2 = (if x ∈ c then 1 else 0) := by
  unfold cell
  split <;> split <;> split <;> decide

theorem point_short (a b c d : Row) (i : Nat) :
    total (probes (.degreeAt i) a b c) (fun t => last t a b c d) =
      37 * occupancy a b c i d -
      population a b c i * (7 - (column i 0 : Int) - column i 1 - column i 2) := by
  rw [point_formula]
  rw [fixed a b c a i 0 (fun x => (digits a b c x).1),
      fixed a b c b i 1 (fun x => (digits a b c x).2.1),
      fixed a b c c i 2 (fun x => (digits a b c x).2.2)]
  grind

theorem both_short (a b c d : Row) (i j : Nat)
    (dis : ∀ k, k < 3 → column i k = 0 ∨ column j k = 0) :
    total (probes (.two i j) a b c) (fun t => last t a b c d) =
      37 * prod i j (fun k => occupancy a b c k d) - prod i j (population a b c) := by
  have known (r : Row) (k : Nat) (hk : k < 3)
      (digit : ∀ x, column (cell a b c x) k = if x ∈ r then 1 else 0) :
      prod i j (fun z => occupancy a b c z r) = 0 := by
    unfold prod
    dsimp only
    rw [fixed a b c r i k digit,fixed a b c r j k digit]
    rcases dis k hk with t|t
    · simp [t]
    · by_cases eq : i = j
      · subst j; simp [t]
      · simp [eq,t]
  have A := known a 0 (by decide) fun x => (digits a b c x).1
  have B := known b 1 (by decide) fun x => (digits a b c x).2.1
  have C := known c 2 (by decide) fun x => (digits a b c x).2.2
  simp only [both_formula,A,B,C]
  omega

end PropertyB41.Case28
