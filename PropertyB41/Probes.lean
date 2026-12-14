import PropertyB41.Live
namespace PropertyB41.Engine
open Scores Surplus Case28
variable {n : Nat} {H : Rows}

-- These three reduced orders have the same minimum degree.
theorem point_ok (lo : 26 ≤ n) (h : Normal n H) {x} (hx : x ∈ List.range n) :
    Valid H (point x) := by
  have d := degree_floor List.nodup_range h.uniform (h.covered (by omega)) hx
  rw [List.length_range] at d
  change 7 ≤ total H (bit x)
  rw [degree_count]; omega

theorem pair_ok' (lo : 26 ≤ n) (h : Normal n H) {x y} (hx : x ∈ List.range n)
    (hy : y ∈ List.range n) (ne : x ≠ y) : Valid H (both x y) := by
  obtain ⟨e,he,ex,ey⟩ := h.covered (by omega) x hx y hy ne
  unfold Valid both
  apply witness _ _ he
  · simp [ex,ey]
  · intro j; dsimp only; split <;> decide

def region (n : Nat) (a b c : Row) (i : Nat) := active n (belongs a b c i)
def tests (n : Nat) (a b c : Row) : Probe → List (Test Row)
  | .colour v => ((subsets (List.range n)).filter fun s => counts a b c s == v).map hit
  | .degreeAt i => (V.filter (region n a b c i)).map point
  | .two i j => (orderedPairs.filter fun q =>
      region n a b c i q.1 && region n a b c j q.2).map fun q => both q.1 q.2
def atTriple (n : Nat) (key : Row) (probe : Probe) (a b c : Row) :=
  if tripleKey a b c = key then tests n a b c probe else []

theorem probes_ok (lo : 26 ≤ n) (h : Normal n H) (bad : ¬Colourable H)
    (key : Row) (probe : Probe) (a b c : Row) (t) (m : t ∈ atTriple n key probe a b c) :
    Valid H t := by
  unfold atTriple at m
  split at m
  · cases probe with
    | colour v =>
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp m
      exact hit_valid bad s
    | degreeAt i =>
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
      have e := (List.mem_filter.mp hx).2
      simp only [region,active,Bool.and_eq_true,decide_eq_true_eq] at e
      exact point_ok lo h (List.mem_range.mpr e.2)
    | two i j =>
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp m
      obtain ⟨hp,e⟩ := List.mem_filter.mp hq
      simp only [region,active,Bool.and_eq_true,decide_eq_true_eq] at e
      exact pair_ok' lo h (List.mem_range.mpr e.1.2) (List.mem_range.mpr e.2.2) (pair_mem hp).2.2
  · simp at m

section
variable (N : Nat)
def taken (a b c : Row) (i : Nat) (r : Row) :=
  fun x => region N a b c i x && r.contains x
def occN (a b c : Row) (i : Nat) (r : Row) := number (taken N a b c i r)
def popN (a b c : Row) (i : Nat) := number (region N a b c i)
private theorem count_point (a b c r : Row) (i : Nat) :
    total (tests N a b c (.degreeAt i)) (fun t => t.value r) = occN N a b c i r := by
  unfold occN
  rw [tests,tsum_map,tsum_filter,← sum_one]
  apply Scores.congr; intro x _
  simp [point,bit,indicator,taken,region,active,belongs]
  split <;> split <;> simp_all

theorem point_formula (a b c d : Row) (i : Nat) :
    let F := occN N a b c i
    total (tests N a b c (.degreeAt i)) (fun t => last t a b c d) =
      37 * F d + (F a + F b + F c - popN N a b c i * 7) := by
  have price : total (tests N a b c (.degreeAt i)) (fun t => t.target) =
      popN N a b c i * 7 := by
    rw [tests,tsum_map]
    exact constant _ 7
  simp only [last,add,scale,tsum_sub,price,count_point]

private theorem fee_two (i j : Nat) (a b c : Row) :
    total (tests N a b c (.two i j)) (fun t => t.target) =
      total orderedPairs (fun r => if region N a b c i r.1 && region N a b c j r.2 then 1 else 0) := by
  rw [tests,tsum_map,tsum_filter]; rfl

private theorem overlap (i j : Nat) (a b c : Row) (p : Nat → Bool) :
    number (fun x => (region N a b c i x && p x) && (region N a b c j x && p x)) =
      if i = j then number (fun x => region N a b c i x && p x) else 0 := by
  by_cases h : i = j
  · subst j; simp
  rw [ite_eq_right h]
  have no : (fun x => (region N a b c i x && p x) && (region N a b c j x && p x)) =
      (fun _ => false) := by
    funext x
    simp [region,active,belongs]
    grind
  rw [no]; simp [number]

private theorem count_both (a b c r : Row) (i j : Nat) :
    total (tests N a b c (.two i j)) (fun t => t.value r) =
      occN N a b c i r * occN N a b c j r -
      (if i = j then occN N a b c i r else 0) := by
  rw [tests,tsum_map,tsum_filter]
  have main := sum_two (taken N a b c i r) (taken N a b c j r)
  unfold taken at main
  rw [overlap] at main
  refine Eq.trans ?_ main
  apply Scores.congr
  intro xy _
  simp only [both,Bool.and_eq_true,List.contains_iff_mem]
  split <;> split <;> grind



theorem both_formula (a b c d : Row) (i j : Nat) :
    let F := fun r => prod i j (fun k => occN N a b c k r)
    total (tests N a b c (.two i j)) (fun t => last t a b c d) =
      37 * F d + (F a + F b + F c - prod i j (popN N a b c)) := by
  have fee := fee_two N i j a b c
  rw [sum_two] at fee
  have h := overlap N i j a b c (fun _ => true)
  simp only [Bool.and_true] at h
  rw [h] at fee
  simp only [last,add,scale,tsum_sub,fee,count_both,prod,popN]

-- Known incidences follow from the three bits of the selected cell.
private theorem fixed (a b c r : Row) (i k : Nat)
    (digit : ∀ x, column (cell a b c x) k = if x ∈ r then 1 else 0) :
    occN N a b c i r = popN N a b c i * (column i k : Int) := by
  unfold occN popN
  rw [← sum_one,← sum_one,← scaleR]
  apply Scores.congr
  intro x _
  by_cases z : cell a b c x = i
  · subst i
    by_cases u : x ∈ r <;> simp [indicator,taken,region,active,belongs,digit,u]
  · simp [indicator,taken,region,active,belongs,z]

private theorem digits (a b c : Row) (x : Nat) :
    let i := cell a b c x
    column i 0 = (if x ∈ a then 1 else 0) ∧
    column i 1 = (if x ∈ b then 1 else 0) ∧
    column i 2 = (if x ∈ c then 1 else 0) := by
  unfold cell
  split <;> split <;> split <;> decide

theorem shortPoint (a b c d : Row) (i : Nat) :
    total (tests N a b c (.degreeAt i)) (fun t => last t a b c d) =
      37 * occN N a b c i d -
      popN N a b c i * (7 - (column i 0 : Int) - column i 1 - column i 2) := by
  rw [point_formula N]
  rw [fixed N a b c a i 0 (fun x => (digits a b c x).1),
      fixed N a b c b i 1 (fun x => (digits a b c x).2.1),
      fixed N a b c c i 2 (fun x => (digits a b c x).2.2)]
  grind

theorem shortBoth (a b c d : Row) (i j : Nat)
    (dis : ∀ k, k < 3 → column i k = 0 ∨ column j k = 0) :
    total (tests N a b c (.two i j)) (fun t => last t a b c d) =
      37 * prod i j (fun k => occN N a b c k d) - prod i j (popN N a b c) := by
  have known (r : Row) (k : Nat) (hk : k < 3)
      (digit : ∀ x, column (cell a b c x) k = if x ∈ r then 1 else 0) :
      prod i j (fun z => occN N a b c z r) = 0 := by
    unfold prod
    dsimp only
    rw [fixed N a b c r i k digit,fixed N a b c r j k digit]
    rcases dis k hk with t|t
    · simp [t]
    · by_cases eq : i = j
      · subst j; simp [t]
      · simp [eq,t]
  have A := known a 0 (by decide) fun x => (digits a b c x).1
  have B := known b 1 (by decide) fun x => (digits a b c x).2.1
  have C := known c 2 (by decide) fun x => (digits a b c x).2.2
  simp only [both_formula N,A,B,C]
  omega


end
end PropertyB41.Engine
