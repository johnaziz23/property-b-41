import PropertyB41.FreePay
namespace PropertyB41.RepairCalc
open Case28 Window Scores Order24

-- In code order 00,10,01,11. Subtract after adding back the shared count.
def split (r a b c : Nat) := [r+c-(a+b),a-c,b-c,c]

theorem counts (i j : Nat) (s : Row) :
    (List.range 4).map (fun b => num s (fun x => readCode i j x == b)) =
      split s.length (cnt i s) (cnt j s) (joint i j s) := by
  have aux (v : Row) :
      (num v (fun x => readCode i j x == 3) = joint i j v) ∧
      (num v (fun x => readCode i j x == 2) + joint i j v = cnt j v) ∧
      (num v (fun x => readCode i j x == 1) + joint i j v = cnt i v) ∧
      (num v (fun x => readCode i j x == 0) + (cnt i v + cnt j v) = v.length + joint i j v) := by
    induction v with
    | nil => simp [cnt,joint,num]
    | cons x v ih =>
      cases e : has i x <;> cases f : has j x <;>
        simp [cnt,joint,num_cons,readCode,e,f] at * <;> omega
  have h := aux s
  rw [show List.range 4 = [0,1,2,3] by rfl]
  simp only [split,List.map_cons,List.map_nil,List.cons.injEq]
  refine ⟨?_,?_,?_,?_,trivial⟩ <;> omega

def fee (r : Nat) (v : Row) (i j : Nat) (w : Row) (q : Charge) :
    Nat → Nat → Nat → Int :=
  match q with
  | .panel z =>
    let x := bits (has i) w
    let y := bits (has j) w
    fun a b _ =>
      let t := z[16*a+x]?.getD 0
      t*t + 39*t*(z[16*b+y]?.getD 0)
  | .route t u m =>
    fun a b c => if joint i j v == t && split r a b c == u && w.map (readCode i j) == m then 1 else 0

def activeFee (v : Row) (i j : Nat) (w : Row) : Charge → Bool
  | .panel _ => true
  | .route t _ m => joint i j v == t && w.map (readCode i j) == m

def pieceFor (r : Nat) (v rem w : Row) (i j k l : Nat) (q : Charge) :=
  if activeFee v i j w q then piece r rem w i j k l (fee r v i j w q) else 0

theorem priced (r : Nat) (v rem w : Row) (i j k l : Nat) (q : Charge)
    (a : cnt i (w++rem) = 5) (b : cnt j (w++rem) = 5) (c : cnt k (w++rem) = 5) :
    pieceFor r v rem w i j k l q = pick rem r (Order24.body v q i j k l w) := by
  rw [pieceFor]
  split
  · rw [piece_eq _ _ _ _ _ _ _ _ a b c]
    apply pick_congr; intro s _ len
    cases q <;> simp only [Order24.body,bill,fee,readCharge,readIx,counts,len] <;> rfl
  next off =>
    symm
    refine Eq.trans (pick_congr _ _ _ (fun _ => 0) ?_) (by simp [pick])
    intro s _ _
    cases q <;> simp [activeFee,Order24.body,readCharge] at *
    grind

-- Identical tags are grouped, never discarded. Even after noninjective
-- relabelling, each draw still removes just one occurrence.
def visit (r i j k l : Nat) (v : Row) (q : Charge) : Nat → Row → Row → Int
  | 0, rem, w => pieceFor r v rem w i j k l q
  | h+1, rem, w => blocks rem fun x => visit r i j k l v q h (rem.erase x) (w ++ [x])

theorem visit_eq (r i j k l : Nat) (v : Row) (q : Charge) (h : Nat) (rem w : Row)
    (a : cnt i (w++rem) = 5) (b : cnt j (w++rem) = 5) (c : cnt k (w++rem) = 5) :
    visit r i j k l v q h rem w =
      sampleN r h rem (fun z => Order24.body v q i j k l (w ++ z)) := by
  induction h generalizing rem w with
  | zero => simp only [visit,sampleN,List.append_nil,priced _ _ _ _ _ _ _ _ _ a b c]
  | succ h ih =>
    rw [visit,blocks_eq,sampleN,draw]
    apply Scores.congr; intro x hx
    have eq := (List.perm_cons_erase hx).append_left w
    have len (t : Nat) (p : cnt t (w++rem) = 5) :
        cnt t (w ++ [x] ++ rem.erase x) = 5 := by
      rw [List.append_assoc]; exact (num_perm eq (has t)).symm.trans p
    rw [ih _ _ (len i a) (len j b) (len k c)]
    simp only [List.append_assoc,List.singleton_append]

def fast (v : Row) (h r : Nat) (q : Charge) (i j k l : Nat) :=
  match q with
  | .route t _ _ => if joint i j v == t then visit r i j k l v q h v [] else 0
  | .panel _ => visit r i j k l v q h v []

theorem fast_eq (v : Row) (h r : Nat) (q : Charge) (i j k l : Nat)
    (a : cnt i v = 5) (b : cnt j v = 5) (c : cnt k v = 5) :
    fast v h r q i j k l = readDraw v h r q i j k l := by
  have main : visit r i j k l v q h v [] = readDraw v h r q i j k l :=
    visit_eq r i j k l v q h v [] a b c
  rw [← main]
  cases q with
  | panel => rfl
  | route t y m =>
    simp only [fast]
    split
    · rfl
    next off =>
      clear main
      suffices ∀ rem w, visit r i j k l v (.route t y m) h rem w = 0 from (this v []).symm
      induction h with
      | zero => simp [visit,pieceFor,activeFee,off]
      | succ h ih => simp [visit,blocks_eq,ih]

end PropertyB41.RepairCalc
