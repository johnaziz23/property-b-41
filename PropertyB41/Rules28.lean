import PropertyB41.Observation

namespace PropertyB41.Case28
open Scores Surplus

-- All four-cell coordinates are in order: both, first only, second only, neither.
def occ (e f g : Row) : Row :=
  let x := count (meet e f) g
  let y := count e g - x
  let z := count f g - x
  [x,y,z,g.length-x-y-z]

def layout (i j : Nat) : Row := [i,5-i,j-i,28-5-j+i]

-- Lexicographic enumeration, excluding the row(s) already fixed.
def choices (d : Row) : Nat → List Row
  | k => match d with
    | [] => if k = 0 then [[]] else []
    | c::cs => (List.range (min k c + 1)).flatMap fun x =>
        (choices cs (k-x)).map (x :: ·)

def menu (s i feature : Nat) : List Row :=
  let d := layout i s
  (choices d 5).filter fun a =>
    a != [i,5-i,0,0] && (s != 5 || a != [i,0,5-i,0]) &&
      (feature == 4 || (0 < a[feature]! && a[feature]! < d[feature]!))

def lookup (s i feature : Nat) (w : List Int) (e f g : Row) : Int :=
  w[(menu s i feature).idxOf (occ e f g)]?.getD 0

def category (e f : Row) (x : Nat) : Nat :=
  (if x ∈ e then 0 else 2) + (if x ∈ f then 0 else 1)

def vectors (i feature : Nat) (w : List Int) (e f : Row) : List (Row → Int) :=
  let z := lookup 5 i feature w e f
  if count e f ≠ i then []
  else if feature = 4 then [z]
  else (orderedPairs.filter fun p =>
    p.1 < p.2 && category e f p.1 == feature && category e f p.2 == feature).map
    fun p g => z g * (bit p.1 g - bit p.2 g)

def selection (s i : Nat) (w : List Int) (e : Row) :=
  ((observations s).filter fun p => count e p.1 == i).map
    fun p => (p.2, lookup s i 4 w e p.1)

def older (w : List Int) :=
  (observations 14).map fun p => (p.2,fun e => w[count e p.1]?.getD 0)

inductive Rule where
  | probe (key : Row) (k : Probe)
  | pair (i feature : Nat) (z : List Int)
  | anchor (s i : Nat) (z : List Int)
  | old (z : List Int)

def Rule.score : Rule → Score Row
  | .probe key k => guarded fun e f g h =>
      total (bank key k e f g) fun t => last t e f g h
  | .pair i feature z => guarded fun e f g h =>
      total (vectors i feature z e f) fun v => sq 37 v g h
  | .anchor s i z => guarded fun e f g h =>
      total (selection s i z e) fun p => rooted p.1 p.2 e f g h
  | .old z => guarded fun e f g h =>
      total (older z) fun p => globalScore p.1 p.2 e f g h

theorem Rule.ok {H} (n : Normal 28 H) (bad : ¬Colourable H) (r : Rule) :
    0 ≤ quad H r.score := by
  cases r with
  | probe key k => exact triple_ok H n.distinct n.size (bank key k) (bank_ok n bad key k)
  | pair i f z => exact pair_ok H n.distinct n.size (vectors i f z)
  | anchor s i z =>
    apply rooted_ok H n.distinct n.size (selection s i z)
    intro e p hp
    obtain ⟨q,m,rfl⟩ := List.mem_map.mp hp
    exact observations_ok n bad s q (List.mem_filter.mp m).1
  | old z =>
    apply global_ok H n.distinct n.size (older z)
    intro p hp
    obtain ⟨q,m,rfl⟩ := List.mem_map.mp hp
    exact observations_ok n bad 14 q m

-- The old test is already multiplied by 38*39. Scale the remaining
-- coefficients, so the entire certificate has the same positive factor.
def compile (rs : List (Nat × Rule)) : Tests :=
  rs.map fun p => ((match p.2 with | .old _ => 1 | _ => 1482) * p.1, p.2.score)

theorem compiled_sound (rs : List (Nat × Rule)) : SoundAt 28 (compile rs) := by
  intro H n bad t ht
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp ht
  exact Rule.ok n bad q.2

end PropertyB41.Case28
