import PropertyB41.Compute28
namespace PropertyB41.Engine
open Case28 Scores

-- The catalogue is built on 28 labels. The missing labels all have tag zero.
def trim (n : Nat) (shape : Row) := (shape[0]?.getD 0 - (28 - n)) :: shape.tail

-- 14 is the legacy "test a colouring" mode in byCell; the selected size
-- is a separate argument of grouped, so e.g. size 13 also uses that mode.
def mode (s : Nat) := if s = 1 ∨ s = 2 then s else 14

structure Plan where
  entries : List (Nat × Rule)
  capacities : List (Nat × Row × Row)

def regular (n : Nat) (u : Runs) (v sig : Row) (i j k l : Nat) : Rule → Int
  | .anchor s e w => grouped u s
      (byCell (mode s) e w (menu s e 4) i j k l (joint i j v) (joint i k v))
  | .old w => grouped u (n/2) (previous w i j k)
  | r => evalRule u v sig i j k l r

def matchCost (i j k : Nat) (z s : Row) : Int :=
  if tagCounts i j k s = z then 1 else 0

def cap (u : Runs) (v sig : Row) (i j k l : Nat) (key z : Row) : Int :=
  if sig = key then
    let cost := matchCost i j k z
    let used := fun t => cost (v.filter (has t))
    grouped u 5 cost - (used i + used j + used k + 37 * used l)
  else 0

def score (n : Nat) (rs : Plan) (u : Runs) : Score Nat := fun i j k l =>
  let v := unpack u
  let sig := sig3 v i j k
  total rs.entries (fun r => (price r : Int) * regular n u v sig i j k l r.2) +
  total rs.capacities (fun r => ((1482*r.1 : Nat) : Int) * cap u v sig i j k l r.2.1 r.2.2)

def value (n : Nat) (rs : Plan) (e : Entry) :=
  orbit (score n rs (runs (trim n e.1))) 0 1 2 3

def negative (n : Nat) (rs : Plan) (e : Entry) := decide (value n rs e < 0)

def parallel (test : Entry → Bool) (xs : List (List Entry)) :=
  (xs.map fun b => Task.spawn fun _ => b.all test).all Task.get
theorem schedule (test : Entry → Bool) :
    parallel test batches = ledger.all test := by
  rw [← flatten_batches,parallel,List.all_map,List.all_flatten]; rfl

def supported : Rule → Bool
  | .probe _ (.two i j) => disjointBits i j
  | _ => true

def plan28 : Plan := ⟨rules,[]⟩
end PropertyB41.Engine
