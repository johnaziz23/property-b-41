import PropertyB41.Payments25
namespace PropertyB41.Window
open Case28 Scores

def pricesAt (p : Prices) := ((List.range 48).map fun x =>
  ((List.range 48).map fun y => cost p x y).toArray).toArray

def table (p : Prices) (a : Array (Array Int)) (x y : Nat) :=
  if x < 48 ∧ y < 48 then ((a[x]?.getD #[])[y]?).getD 0 else cost p x y

theorem table_eq (p : Prices) : table p (pricesAt p) = cost p := by
  funext x y
  unfold table; split
  next h => simp [pricesAt,h.1,h.2]
  next => rfl

def piece (v w : Row) (i j k l : Nat) (F : Nat → Nat → Int) : Int :=
  let U := onePay v w i j F
  let P := pairPay v w i j F
  U i + U j - pay v 11 i j blank blank F + incident P i j +
    38 * (U k + incident P i k + incident P j k) + 38 * 37 * P k l

theorem pick_sub (v : Row) (k : Nat) (f g : Row → Int) :
    pick v k f - pick v k g = pick v k (fun s => f s - g s) := by
  simp only [pick,← tsum_sub]
  apply Scores.congr; intro s _; split <;> simp

theorem pick_mul (v : Row) (k : Nat) (z : Int) (f : Row → Int) :
    z * pick v k f = pick v k (fun s => z * f s) := by
  simp only [pick,← scale]
  apply Scores.congr; intro s _; split <;> simp

theorem piece_eq (v w : Row) (i j k l : Nat) (F : Nat → Nat → Int)
    (a : cnt i (w++v) = 5) (b : cnt j (w++v) = 5) (c : cnt k (w++v) = 5) :
    piece v w i j k l F =
      pick v 11 fun s => bill i j F s * path (unary w s) (binary w s) i j k l := by
  simp only [piece,incident,basePay_eq,onePay_eq _ _ _ _ _ _ a,onePay_eq _ _ _ _ _ _ b,
    onePay_eq _ _ _ _ _ _ c,pairPay_eq _ _ _ _ _ _ _ a,pairPay_eq _ _ _ _ _ _ _ b,
    pairPay_eq _ _ _ _ _ _ _ c,pick_add,pick_sub,pick_mul]
  apply pick_congr; intro s _ _
  simp only [path,incident,Int.mul_sub,Int.mul_add,Int.mul_one]
  ac_rfl

-- Charge all copies of a repeated tag at once.
def blocks : Row → (Nat → Int) → Int
  | [],_ => 0
  | x::t,F => loop x 1 t F
where
  loop (x n : Nat) : Row → (Nat → Int) → Int
    | [],F => (n : Int) * F x
    | y::t,F => if x = y then loop x (n+1) t F else (n : Int) * F x + loop y 1 t F

theorem blocks_eq (v : Row) (F : Nat → Int) : blocks v F = total v F := by
  have aux (x n : Nat) (s : Row) : blocks.loop x n s F = (n : Int) * F x + total s F := by
    induction s generalizing x n with
    | nil => simp [blocks.loop]
    | cons y s ih =>
      rw [blocks.loop,cons]
      split <;> simp_all [Int.add_mul,Int.add_assoc,Int.add_comm,Int.add_left_comm]
  cases v <;> simp [blocks,aux]

def quick (Z : Nat → Nat → Int) (v : Row) (i j k l : Nat) : Int :=
  blocks v fun x =>
    let r := v.erase x
    blocks r fun y =>
      let t := r.erase y
      blocks t fun z =>
        let w := [x,y,z]
        let a := bits (has i) w
        let b := bits (has j) w
        piece (t.erase z) w i j k l fun u q => Z (8*u+a) (8*q+b)

theorem quick_eq (p : Prices) (v : Row) (i j k l : Nat)
    (a : cnt i v = 5) (b : cnt j v = 5) (c : cnt k v = 5) :
    quick (cost p) v i j k l = raw p v i j k l := by
  simp only [quick,blocks_eq,raw,sample,draw]
  apply Scores.congr; intro x hx
  apply Scores.congr; intro y hy
  apply Scores.congr; intro z hz
  have eq := (List.perm_cons_erase hx).trans
      (((List.perm_cons_erase hy).trans ((List.perm_cons_erase hz).cons y)).cons x)
  have len (t : Nat) (h : cnt t v = 5) := (num_perm eq (has t)).symm.trans h
  exact piece_eq _ [x,y,z] i j k l
    (fun u q => cost p (8*u+bits (has i) [x,y,z]) (8*q+bits (has j) [x,y,z]))
    (len i a) (len j b) (len k c)
end PropertyB41.Window
