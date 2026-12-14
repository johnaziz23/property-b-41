import PropertyB41.Kernel28
import PropertyB41.Bridge28

namespace PropertyB41.Case28
open Surplus Scores

def disjointBits (i j : Nat) : Bool :=
  (List.range 3).all fun k => column i k == 0 || column j k == 0

def shortened : Rule → Bool
  | .probe _ (.degreeAt _) => true
  | .probe _ (.two i j) => disjointBits i j
  | .pair .. => true
  | _ => false

theorem how_many : (rules.filter (fun r => shortened r.2)).length = 92 := by
  decide +kernel

def pointShort (i : Nat) (a b c d : Row) :=
  37 * occupancy a b c i d -
      population a b c i * (7 - (column i 0 : Int) - column i 1 - column i 2)
def bothShort (i j : Nat) (a b c d : Row) :=
  37 * prod i j (fun k => occupancy a b c k d) - prod i j (population a b c)
def vectorShort (i f : Nat) (w : List Int) (a b c d : Row) :=
  let z := lookup 5 i f w a b
  let p := fun x => category a b x == f
  if count a b = i then
    if f = 4 then sq 37 z c d
    else z c * z c * inner p c c + 37 * z c * z d * inner p c d
  else 0

def short : Rule → Score Row
  | .probe t (.degreeAt i) => guarded fun a b c d =>
      if tripleKey a b c = t then pointShort i a b c d else 0
  | .probe t (.two i j) => if disjointBits i j then guarded fun a b c d =>
      if tripleKey a b c = t then bothShort i j a b c d else 0
    else (Rule.probe t (.two i j)).score
  | .pair i f w => guarded (vectorShort i f w)
  | .probe t (.colour b) => (Rule.probe t (.colour b)).score
  | .anchor s i w => (Rule.anchor s i w).score
  | .old w => (Rule.old w).score

theorem short_eq (t : Rule) : short t = t.score := by
  cases t with
  | probe t k =>
    cases k with
    | degreeAt i =>
      rw [short,Rule.score]; apply congrArg guarded
      funext a b c d
      by_cases h : tripleKey a b c = t <;> simp [bank,h,point_short,pointShort]
    | two i j =>
      rw [short]
      split
      next ok =>
        have dis : ∀ k, k < 3 → column i k = 0 ∨ column j k = 0 :=
          fun k m => by simpa using List.all_eq_true.mp ok k (List.mem_range.mpr m)
        rw [Rule.score]; apply congrArg guarded
        funext a b c d
        by_cases h : tripleKey a b c = t <;>
          simp [bank,h,both_short a b c d i j dis,bothShort]
      next => rfl
    | colour => rfl
  | pair i f w =>
    rw [short,Rule.score]; apply congrArg guarded
    funext a b c d
    by_cases h : count a b = i
    · by_cases vf : f = 4
      · subst f; simp only [vectorShort,h,ite_true,scalar_formula i w a b c d h]
      · simp only [vectorShort,h,ite_true,ite_eq_right vf,pair_formula i f w a b c d h vf]
    · simp [vectorShort,vectors,h]
  | anchor => rfl
  | old => rfl

def fastTests : Tests :=
  rules.map fun p => ((match p.2 with | .old _ => 1 | _ => 1482) * p.1, short p.2)
theorem fast_eq : fastTests = tests28 := by
  simp only [fastTests,tests28,compile,short_eq]
  apply List.map_congr_left; intro p _; cases p with
  | mk a t => cases t <;> rfl

end PropertyB41.Case28
