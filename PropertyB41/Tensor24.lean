import PropertyB41.ReduceOrders
namespace PropertyB41.Tensor
open Case28 Engine Surplus Scores

-- A vector is a list of signed functions on rows. Take all products of
-- coordinates. No assumption of probabilistic independence is involved.
abbrev Vector := List (Row → Int)
def tensor (X Y : Vector) : Vector :=
  X.flatMap fun f => Y.map fun g r => f r * g r
def dot (X : Vector) (c d : Row) := total X fun f => f c * f d

theorem dot_tensor (X Y : Vector) (c d : Row) :
    dot (tensor X Y) c d = dot X c d * dot Y c d := by
  rw [tensor,dot,tsum_flat,dot,← scaleR]
  apply Scores.congr; intro f _
  rw [tsum_map,dot,← scale]
  apply Scores.congr; intro g _
  change (f c * g c) * (f d * g d) = _
  ac_rfl

def diff (p : Nat → Bool) : Vector :=
  (ds p).map fun q r => bit q.1 r - bit q.2 r

theorem dot_diff (p : Nat → Bool) (c d : Row) :
    dot (diff p) c d = inner p c d := by
  rw [dot,diff,tsum_map,← inner_formula]; rfl

def directions (n : Nat) (a b : Row) : Row → Vector
  | [] => [fun _ => 1]
  | x::xs => tensor (diff (direction n a b x)) (directions n a b xs)

def gram (v : Row) (i j k l : Nat) : Row → Int
  | [] => 1
  | x::xs => kernel v i j x k l * gram v i j k l xs

variable {n : Nat} {u : Runs} {p : Nat → Nat} {a b c d : Row} {i j k l : Nat}

theorem gram_eq (t : Live n u p) (A : Axis p a i) (B : Axis p b j) (C : Axis p c k)
    (D : Axis p d l) (xs : Row) :
    gram (unpack u) i j k l xs = dot (directions n a b xs) c d := by
  induction xs with
  | nil => simp [gram,directions,dot]
  | cons x xs ih =>
    rw [gram,directions,dot_tensor,dot_diff,restrict_inner t A B C D,ih]

-- Weights are padded with zero on omitted occupancies. The proof
-- works for arbitrary integer weights, so the indexing is not trusted.
structure Term where
  overlap : Nat
  axes : Row
  weights : List Int

def feature (n : Nat) (q : Term) (a b : Row) : Vector :=
  if count a b = q.overlap then
    let z := lookup 5 q.overlap 4 q.weights a b
    tensor [z] (directions n a b q.axes)
  else []

def meaning (n : Nat) (q : Term) : Score Row :=
  guarded fun a b c d => total (feature n q a b) fun f => sq 37 f c d

theorem sound (q : Term) {H : Rows} (h : Normal n H) : 0 ≤ quad H (meaning n q) :=
  pair_ok H h.distinct h.size (feature n q)

def evaluate (v : Row) (q : Term) : Score Nat := fun i j k l =>
  if joint i j v = q.overlap then
    let keys := menu 5 q.overlap 4
    let z := fun t => q.weights[keys.idxOf (coord v i j t)]?.getD 0
    z k * z k * gram v i j k k q.axes + 37 * (z k * z l * gram v i j k l q.axes)
  else 0

theorem agreement (t : Live n u p) (q : Term) :
    Related p (meaning n q) (evaluate (unpack u) q) := by
  intro a b c d i j k l A B C D nd
  rw [meaning,guarded,ite_eq_left nd,evaluate,live_joint t A B]
  have eq (v : Vector) : (total v fun f => sq 37 f c d) =
      dot v c c + 37 * dot v c d := by
    simp only [sq,dot,Int.mul_assoc,add,scale]
  rw [eq,feature]
  split
  · rw [dot_tensor,dot_tensor,← gram_eq t A B C C,← gram_eq t A B C D]
    simp only [dot,cons,nil,Int.add_zero,lookup,coordN t A B C,coordN t A B D]
  · simp [dot]
end PropertyB41.Tensor
