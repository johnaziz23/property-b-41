import PropertyB41.Surplus
namespace PropertyB41.Case28
open Scores Surplus

def V := List.range 28
def bit (x : Nat) (e : Row) : Int := if x ∈ e then 1 else 0
def point (x : Nat) : Test Row := ⟨bit x,7⟩
def both (x y : Nat) : Test Row :=
  ⟨fun e => if x ∈ e ∧ y ∈ e then 1 else 0,1⟩
def hit (s : Row) : Test Row :=
  ⟨fun e => if e.all (fun x => s.contains x) || e.all (fun x => !(s.contains x)) then 1 else 0,1⟩

theorem witness {H : Rows} (f : Row → Int) (nn : ∀ e, 0 ≤ f e)
    {e} (he : e ∈ H) (pos : f e = 1) : 1 ≤ total H f := by
  rw [splitOff he f,pos]
  have r : 0 ≤ total (rest H e) f := nonneg fun x _ => nn x
  exact Int.le_add_of_nonneg_right r

theorem hit_valid {H : Rows} (bad : ¬Colourable H) (s : Row) :
    Valid H (hit s) := by
  classical
  have ex : ∃ e ∈ H, ∃ b, Mono (fun x => s.contains x) e b := by
    apply Classical.byContradiction; intro h
    exact bad ⟨_,fun e he b m => h ⟨e,he,b,m⟩⟩
  obtain ⟨e,he,b,m⟩ := ex
  unfold Valid hit
  apply witness _ _ he
  · dsimp only
    cases b with
    | true =>
      have t : e.all (fun x => s.contains x) = true := List.all_eq_true.mpr m
      rw [t]; rfl
    | false =>
      have t : e.all (fun x => !(s.contains x)) = true :=
        List.all_eq_true.mpr fun x hx => by simpa using (m x hx)
      rw [t]; simp
  · intro j; dsimp only; split <;> decide

theorem both_valid {H : Rows} (n : Normal 28 H) {x y} (hx : x ∈ V)
    (hy : y ∈ V) (ne : x ≠ y) : Valid H (both x y) := by
  obtain ⟨e,he,ex,ey⟩ := n.covered (by decide) x hx y hy ne
  unfold Valid both
  apply witness _ _ he
  · simp [ex,ey]
  · intro j; dsimp only; split <;> decide

theorem degree_count (x : Nat) (H : Rows) : total H (bit x) = (degree H x : Int) := by
  unfold degree
  induction H with
  | nil => rfl
  | cons e H ih =>
    rw [cons,tally_cons,ih,Int.natCast_add]
    by_cases h : x ∈ e <;> simp [bit,h]

theorem point_valid {H : Rows} (n : Normal 28 H) {x} (hx : x ∈ V) :
    Valid H (point x) := by
  have lo := degree_floor List.nodup_range n.uniform (n.covered (by decide)) hx
  rw [List.length_range] at lo
  change 7 ≤ total H (bit x)
  rw [degree_count]
  omega

def meet (a b : Row) := a.filter fun x => b.contains x
def count (a b : Row) := (meet a b).length
def tripleKey (a b c : Row) :=
  [count a b,count a c,count b c,count (meet a b) c]

-- A row with the desired occupancy in the eight cells of a,b,c.
def cell (a b c : Row) (x : Nat) : Nat :=
  (if x ∈ a then 1 else 0) + (if x ∈ b then 2 else 0) + (if x ∈ c then 4 else 0)
def counts (a b c s : Row) := (List.range 8).map fun i =>
  (s.filter fun x => cell a b c x == i).length

def subsets : List Nat → List Row
  | [] => [[]]
  | x::xs => let rest := subsets xs; rest ++ rest.map (x :: ·)

def orderedPairs := V.flatMap fun x =>
  ((V.filter fun y => x != y).map fun y => (x,y))

theorem pair_mem {p : Nat × Nat} (m : p ∈ orderedPairs) :
    p.1 ∈ V ∧ p.2 ∈ V ∧ p.1 ≠ p.2 := by
  obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp m
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
  exact ⟨hx,(List.mem_filter.mp hy).1,by simpa using (List.mem_filter.mp hy).2⟩

inductive Probe where
  | colour (b : Row)
  | degreeAt (i : Nat)
  | two (i j : Nat)

def probes (k : Probe) (a b c : Row) : List (Test Row) :=
  match k with
  | .colour v => ((subsets V).filter fun s => counts a b c s == v).map hit
  | .degreeAt i => (V.filter fun x => cell a b c x == i).map point
  | .two i j => (orderedPairs.filter fun p =>
      cell a b c p.1 == i && cell a b c p.2 == j).map fun p => both p.1 p.2

def bank (key : Row) (k : Probe) (a b c : Row) :=
  if tripleKey a b c = key then probes k a b c else []

theorem bank_ok {H} (n : Normal 28 H) (bad : ¬ Colourable H)
    (key : Row) (k : Probe) (a b c : Row) (t) (m : t ∈ bank key k a b c) :
    Valid H t := by
  unfold bank at m
  split at m
  · cases k with
    | colour v =>
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp m
      exact hit_valid bad s
    | degreeAt i =>
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
      exact point_valid n (List.mem_filter.mp hx).1
    | two i j =>
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp m
      obtain ⟨hx,hy,d⟩ := pair_mem (List.mem_filter.mp hp).1
      exact both_valid n hx hy d
  · simp at m

-- Enumerate each 2-subset only once in a guest test.
def guests (s : Nat) : List (Row × Test Row) :=
  if s = 1 then V.map fun x => ([x],point x)
  else (orderedPairs.filter fun p => p.1 < p.2).map fun p => ([p.1,p.2],both p.1 p.2)

def observations (s : Nat) : List (Row × Test Row) :=
  if s = 14 then ((subsets V).filter fun r => r.length == 14).map fun r => (r,hit r)
  else guests s

theorem observations_ok {H} (n : Normal 28 H) (bad : ¬ Colourable H)
    (s : Nat) (p) (m : p ∈ observations s) : Valid H p.2 := by
  unfold observations at m
  split at m
  · obtain ⟨r,_,rfl⟩ := List.mem_map.mp m
    exact hit_valid bad r
  · unfold guests at m
    split at m
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
      exact point_valid n hx
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp m
      obtain ⟨hx,hy,d⟩ := pair_mem (List.mem_filter.mp hq).1
      exact both_valid n hx hy d

end PropertyB41.Case28
