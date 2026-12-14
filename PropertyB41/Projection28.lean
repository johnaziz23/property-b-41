import PropertyB41.Binomial28
namespace PropertyB41.Case28
open Scores Surplus

def has (i x : Nat) := column x i == 1
structure Axis (p : Nat → Nat) (a : Row) (i : Nat) : Prop where
  valid : RowAt 28 a
  read : ∀ x, has i (p x) = a.contains x
def Frame (u : Runs) (p : Nat → Nat) := (V.map p).Perm (unpack u)
def num (s : Row) (f : Nat → Bool) := (s.filter f).length
def cnt (i : Nat) (s : Row) := num s (has i)
def joint (i j : Nat) (s : Row) := num s (fun x => has i x && has j x)
def third (i j k : Nat) (s : Row) :=
  num s (fun x => has i x && has j x && has k x)

variable {u : Runs} {p : Nat → Nat} {a b c d : Row} {i j k l : Nat}

theorem transfer (t : Frame u p) (f : Row → Int) (h : Sym f) (m : Nat) :
    grouped u m f = pick V m (fun s => f (s.map p)) := by
  rw [grouped_eq,← pick_perm t m f h,pick_map]

theorem num_perm {s r : Row} (e : s.Perm r) (f : Nat → Bool) :
    num s f = num r f := (e.filter f).length_eq

theorem num_map (s : Row) (p : Nat → Nat) (f : Nat → Bool) :
    num (s.map p) f = num s (fun x => f (p x)) := by
  simp [num,List.filter_map,Function.comp_def]

theorem num_frame (t : Frame u p) (f : Nat → Bool) :
    num (unpack u) f = num V (fun x => f (p x)) := by
  rw [← num_perm t,num_map]

theorem count_swap {r s : Row} (dr : r.Nodup) (ds : s.Nodup) :
    count r s = count s r := by
  have a1 : (meet r s).Nodup := dr.sublist List.filter_sublist
  have a2 : (meet s r).Nodup := ds.sublist List.filter_sublist
  apply Nat.le_antisymm
  · apply a1.length_le_of_subset
    intro x hx
    simpa [meet,and_comm] using hx
  · apply a2.length_le_of_subset
    intro x hx
    simpa [meet,and_comm] using hx

theorem tag_cnt (A : Axis p a i) (s : Row) (nd : s.Nodup) :
    cnt i (s.map p) = count a s := by
  rw [cnt,num_map,count_swap A.valid.2.1 nd]
  simp only [A.read]; rfl

theorem tag_joint (A : Axis p a i) (B : Axis p b j) (s : Row) (nd : s.Nodup) :
    joint i j (s.map p) = count (meet a b) s := by
  have n : (meet a b).Nodup := A.valid.2.1.sublist List.filter_sublist
  rw [joint,num_map,count_swap n nd]
  unfold count meet num
  apply congrArg List.length
  apply List.filter_congr
  intro x _
  simp [A.read,B.read]

theorem on_first (A : Axis p a i) (q : Nat → Bool) :
    num V (fun x => has i (p x) && q x) = num a q := by
  have base : V.filter a.contains = a := by
    have eq : (List.range 28).filter (fun x => decide (x ∈ a)) = a := A.valid.2.2.1
    refine Eq.trans ?_ eq
    apply List.filter_congr; intro x _; simp
  simp only [num,A.read,Bool.and_comm (a.contains _),← List.filter_filter,base]

theorem joint_eq (t : Frame u p) (A : Axis p a i) (B : Axis p b j) :
    joint i j (unpack u) = count a b := by
  rw [joint,num_frame t, on_first A (fun x => has j (p x))]
  simp only [B.read]; rfl

theorem third_eq (t : Frame u p) (A : Axis p a i) (B : Axis p b j) (C : Axis p c k) :
    third i j k (unpack u) = count (meet a b) c := by
  rw [third,num_frame t]
  simp only [Bool.and_assoc]
  rw [on_first A (fun x => has j (p x) && has k (p x))]
  simp only [B.read,C.read,num,Bool.and_comm (b.contains _),← List.filter_filter]; rfl

def sig3 (v : Row) (i j k : Nat) :=
  [joint i j v, joint i k v, joint j k v, third i j k v]

theorem sig_eq (t : Frame u p) (A : Axis p a i) (B : Axis p b j) (C : Axis p c k) :
    sig3 (unpack u) i j k = tripleKey a b c := by
  rw [sig3,joint_eq t A B,joint_eq t A C,joint_eq t B C,third_eq t A B C]; rfl

def completeFive (n : Nat) : Int := if n = 0 ∨ n = 5 then 1 else 0
theorem hit_eq (A : Axis p a i) (s : Row) (nd : s.Nodup) :
    completeFive (cnt i (s.map p)) = (hit s).value a := by
  rw [tag_cnt A s nd]
  have all : count a s = 5 ↔ a.all (fun x => s.contains x) = true := by
    have len := A.valid.1
    simp only [count,meet,← len,List.length_filter_eq_length_iff,List.all_eq_true]
  have no : count a s = 0 ↔ a.all (fun x => !(s.contains x)) = true := by
    simp [count,meet,List.filter_eq_nil_iff]
  simp only [completeFive,hit,Bool.or_eq_true,all,no,or_comm]

end PropertyB41.Case28
