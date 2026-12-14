import PropertyB41.Select28
import PropertyB41.Short28
namespace PropertyB41.Case28
open Scores Surplus

def runs (v : Row) : Runs :=
  (((List.range 16).reverse.map fun x => (x,v[x]?.getD 0)).filter fun t => t.2 != 0)

def mask (v : Row) (i j k n : Nat) : Int :=
  num v (fun x => idx i j k x == n)
def withLast (v : Row) (i j k l n : Nat) : Int :=
  num v (fun x => idx i j k x == n && has l x)
def part (i j x : Nat) :=
  (if has i x then 0 else 2) + (if has j x then 0 else 1)
def kernel (v : Row) (i j f k l : Nat) : Int :=
  let q := fun x => part i j x == f
  (num v q : Int) * num v (fun x => q x && has k x && has l x) -
    (num v (fun x => q x && has k x) : Int) * num v (fun x => q x && has l x)
def coord (v : Row) (i j k : Nat) : Row :=
  let x := third i j k v
  let y := joint i k v - x
  let z := joint j k v - x
  [x,y,z,5-x-y-z]
def vScore (v : Row) (i j k l n f : Nat) (w : List Int) : Int :=
  if joint i j v = n then
    let keys := menu 5 n f
    let z := fun t => w[keys.idxOf (coord v i j t)]?.getD 0
    if f = 4 then sq 37 z k l
    else z k * z k * kernel v i j f k k + 37 * z k * z l * kernel v i j f k l
  else 0

def evalRule (u : Runs) (v sig : Row) (i j k l : Nat) : Rule → Int
  | .probe key probe => if sig = key then
      match probe with
      | .degreeAt z => 37 * withLast v i j k l z -
          mask v i j k z * (7 - (column z 0 : Int) - column z 1 - column z 2)
      | .two x y => 37 * prod x y (withLast v i j k l) - prod x y (mask v i j k)
      | .colour z => grouped u z.sum (dye i j k l z)
    else 0
  | .pair n f w => vScore v i j k l n f w
  | .anchor s n w => grouped u s
      (byCell s n w (menu s n 4) i j k l (joint i j v) (joint i k v))
  | .old w => grouped u 14 (previous w i j k)

def price (r : Nat × Rule) : Nat := (match r.2 with | .old _ => 1 | _ => 1482) * r.1

def calculate (u : Runs) : Score Nat := fun i j k l =>
  let v := unpack u
  let sig := sig3 v i j k
  total rules fun r => (price r : Int) * evalRule u v sig i j k l r.2

def checkEntry (e : Entry) : Bool :=
  orbit (calculate (runs e.1)) 0 1 2 3 == e.2.sum

def allowed : Rule → Bool
  | .probe _ (.two i j) => disjointBits i j
  | .anchor s _ _ => s == 1 || s == 2 || s == 14
  | _ => true
theorem allowed_all : rules.all (fun t => allowed t.2) = true := by decide +kernel
end PropertyB41.Case28
