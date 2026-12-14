import PropertyB41.RepairCheck
namespace PropertyB41.RepairCalc
open Scores Case28 Window Order24

-- A batch is legal only if its expansion is exactly the ordered list being certified.
def expand (h r : Nat) (P : Prices) : Menu :=
  P.map fun p => (p.1,h,r,Charge.panel p.2)

def matrix (p : Prices) := ((List.range 96).map fun x =>
  ((List.range 96).map fun y => cost p x y).toArray).toArray
def lookupPrice (p : Prices) (a : Array (Array Int)) (x y : Nat) :=
  if x < 96 ∧ y < 96 then ((a[x]?.getD #[])[y]?).getD 0 else cost p x y

theorem price_ok (p : Prices) : lookupPrice p (matrix p) = cost p := by
  funext x y
  unfold lookupPrice; split
  next h => simp [matrix,h.1,h.2]
  next => rfl

def invoice (F : Nat → Nat → Int) (i j k l : Nat) (w s : Row) :=
  F (readIx i w s) (readIx j w s) * path (unary w s) (binary w s) i j k l

private theorem linear (r h : Nat) (v : Row) (f g : Row → Row → Int) (z : Int) :
    sampleN r h v (fun w s => z * f w s + g w s) =
      z * sampleN r h v f + sampleN r h v g := by
  induction h generalizing v f g with
  | zero => simp only [sampleN,pick_add,pick_mul]
  | succ h ih => simp only [sampleN,draw,ih,add,scale]

private theorem nothing (r h : Nat) (v : Row) : sampleN r h v (fun _ _ => 0) = 0 := by
  induction h generalizing v with
  | zero => simp [sampleN,pick]
  | succ h ih => simp [sampleN,draw,ih]

theorem batch_eq (h r : Nat) (v : Row) (i j k l : Nat) (P : Prices) :
    exactSum (expand h r P) v i j k l =
      sampleN r h v (invoice (cost P) i j k l) := by
  induction P with
  | nil =>
    have eq : invoice (cost []) i j k l = fun _ _ => 0 := by funext w s; simp [invoice,cost]
    simp [exactSum,expand,eq,nothing]
  | cons p ps ih =>
    have eq : invoice (cost (p::ps)) i j k l = fun w s =>
        (p.1 : Int) * Order24.body v (.panel p.2) i j k l w s +
          invoice (cost ps) i j k l w s := by
      funext w s
      simp only [invoice,Order24.body,readCharge,cost,cons,Int.add_mul,Int.mul_assoc]
      rfl
    rw [eq,linear,← ih]
    simp only [exactSum,expand,List.map_cons,cons,readDraw]

def panelVisit (r i j k l : Nat) (F : Nat → Nat → Int) : Nat → Row → Row → Int
  | 0, rem, w =>
    let a := bits (has i) w
    let b := bits (has j) w
    piece r rem w i j k l (fun x y _ => F (16*x+a) (16*y+b))
  | h+1, rem, w => blocks rem fun x => panelVisit r i j k l F h (rem.erase x) (w ++ [x])

theorem panelVisit_eq (r i j k l : Nat) (F : Nat → Nat → Int) (h : Nat) (rem w : Row)
    (a : cnt i (w++rem) = 5) (b : cnt j (w++rem) = 5) (c : cnt k (w++rem) = 5) :
    panelVisit r i j k l F h rem w =
      sampleN r h rem (fun z => invoice F i j k l (w ++ z)) := by
  induction h generalizing rem w with
  | zero => simp only [panelVisit,sampleN,List.append_nil,piece_eq _ _ _ _ _ _ _ _ a b c]
            rfl
  | succ h ih =>
    rw [panelVisit,blocks_eq,sampleN,draw]
    apply Scores.congr; intro x hx
    have eq := (List.perm_cons_erase hx).append_left w
    have len (t : Nat) (p : cnt t (w++rem) = 5) :
        cnt t (w ++ [x] ++ rem.erase x) = 5 := by
      rw [List.append_assoc]; exact (num_perm eq (has t)).symm.trans p
    rw [ih _ _ (len i a) (len j b) (len k c)]
    simp only [List.append_assoc,List.singleton_append]

structure Bundle where
  routes : Menu
  h : Nat
  r : Nat
  panels : Prices

def Bundle.list (B : Bundle) := B.routes ++ expand B.h B.r B.panels
def merged (B : Bundle) (F : Nat → Nat → Int) (v : Row) : Score Nat := fun i j k l =>
  quickSum B.routes v i j k l + panelVisit B.r i j k l F B.h v []

theorem merged_eq (B : Bundle) (v : Row) (i j k l : Nat)
    (a : cnt i v = 5) (b : cnt j v = 5) (c : cnt k v = 5) :
    exactSum B.list v i j k l = merged B (cost B.panels) v i j k l := by
  have sep : exactSum B.list v i j k l = exactSum B.routes v i j k l +
      exactSum (expand B.h B.r B.panels) v i j k l := by
    simp only [Bundle.list,exactSum,total,List.map_append,List.sum_append]
  rw [sep,batch_eq,merged,panelVisit_eq _ _ _ _ _ _ _ _ _ a b c]
  congr 1
  apply Scores.congr; intro t _
  rw [compute_eq _ _ _ _ _ _ _ _ a b c]
end PropertyB41.RepairCalc
