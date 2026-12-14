import PropertyB41.Transfer24
import PropertyB41.Bank24

namespace PropertyB41.Order24
open Case28 Scores Surplus Engine Window

variable {u : Runs} {p : Nat → Nat} {a b c d : Row} {i j k l : Nat}

def readSix (x : Nat) : Test Nat := ⟨fun i => if has i x then 1 else 0, 6⟩
def readPoint (v key : Row) (t : Nat) : Score Nat := fun i j k l =>
  if sig3 v i j k = key then
    total v fun x => if idx i j k x == t then last (readSix x) i j k l else 0
  else 0

def readZ (e : Nat) (z : List Int) (v : Row) (i x j : Nat) :=
  let m := joint i j v
  let r := cnt j [x]
  let t := joint i j [x]
  z[(menu 1 e 4).idxOf [t,m-t,r-t,5-t-(m-t)-(r-t)]]?.getD 0

def readGuest (v : Row) (e : Nat) (z : List Int) : Score Nat := fun i j k l =>
  total v fun x => if cnt i [x] == e then
    rooted (readSix x) (readZ e z v i x) i j k l else 0

theorem point_agrees (t : Live 24 u p) (key : Row) (r : Nat) :
    Related p (pointScore key r) (readPoint (unpack u) key r) := by
  intro a b c d i j k l A B C D nd
  rw [pointScore,guarded,ite_eq_left nd,readPoint,live_sig t A B C,atPoint]
  split
  · rw [tsum_map,tsum_filter,← perm t.frame,tsum_map]
    apply Scores.congr; intro x hx
    simp [region,active,belongs,List.mem_range.mp hx,idx_eq A B C,last,
      readSix,six,bit,A.read,B.read,C.read,D.read]
  · simp

theorem readZ_eq (t : Live 24 u p) (A : Axis p a i) (B : Axis p b j)
    (e : Nat) (z : List Int) (x : Nat) :
    readZ e z (unpack u) i (p x) j = lookup 1 e 4 z a [x] b := by
  have eq : count (meet a [x]) b = count (meet a b) [x] := by
    simp [count,meet,List.filter_filter,Bool.and_comm]
  rw [readZ,live_joint t A B,show [p x] = [x].map p from rfl,
    tag_cnt B _ (by simp),tag_joint A B _ (by simp),lookup,occ,eq,B.valid.1,
    count_swap B.valid.2.1 (show [x].Nodup by simp)]

theorem guest_agrees (t : Live 24 u p) (e : Nat) (z : List Int) :
    Related p (guestScore e z) (readGuest (unpack u) e z) := by
  intro a b c d i j k l A B C D nd
  rw [guestScore,guarded,ite_eq_left nd,atGuest,tsum_map,tsum_filter,readGuest]
  rw [← perm t.frame (fun x => if cnt i [x] == e then
    rooted (readSix x) (readZ e z (unpack u) i x) i j k l else 0),tsum_map]
  apply Scores.congr; intro x _
  have e' : cnt i [p x] = count a [x] := tag_cnt A [x] (by simp)
  simp only [e',rooted,sq,readZ_eq t A B,readZ_eq t A C]
  simp [last,readSix,six,bit,A.read,B.read,C.read,D.read]

end PropertyB41.Order24
