import PropertyB41.Projection28
namespace PropertyB41.Case28
open Scores Surplus

theorem pick_one (v : Row) (f : Row → Int) :
    pick v 1 f = total v (fun x => f [x]) := by
  induction v with
  | nil => simp [pick_nil]
  | cons x v ih =>
    rw [pick_cons,pick_zero,cons,ih,Int.add_comm]

def upper (v : Row) (f : Row → Int) :=
  total v fun x => total v fun y => if x < y then f [x,y] else 0

theorem pick_two (v : Row) (sort : v.Pairwise (· < ·)) (f : Row → Int) :
    pick v 2 f = upper v f := by
  induction v with
  | nil => simp [pick_nil,upper]
  | cons x v ih =>
    obtain ⟨lo,tl⟩ := List.pairwise_cons.mp sort
    rw [pick_cons,pick_one,ih tl]
    have off : total v (fun y => if x < y then f [x,y] else 0) =
        total v (fun y => f [x,y]) :=
      Scores.congr _ _ fun y hy => ite_eq_left (lo y hy)
    have no : total v (fun y => if y < x then f [y,x] else 0) = 0 := by
      refine Eq.trans ?_ (zero v)
      apply Scores.congr; intro y hy
      rw [ite_eq_right (Nat.not_lt_of_ge (Nat.le_of_lt (lo y hy)))]
    unfold upper
    simp only [cons,add,off,no,Nat.lt_irrefl,ite_false]
    omega

def subtest (s : Nat) (x : Row) : Test Row :=
  if s = 14 then hit x else
    ⟨fun r => if count x r = s then 1 else 0, if s = 1 then 7 else 1⟩

private theorem singleton_test (x : Nat) : subtest 1 [x] = point x := by
  unfold subtest point
  simp only [show (1:Nat) ≠ 14 by decide,ite_false,ite_true]
  congr 1
  funext r
  unfold count meet bit
  by_cases m : x ∈ r <;> simp [m]

private theorem double_test (x y : Nat) : subtest 2 [x,y] = both x y := by
  unfold subtest both
  simp only [show (2:Nat) ≠ 14 by decide,show (2:Nat) ≠ 1 by decide,ite_false]
  congr 1
  funext r
  unfold count meet
  by_cases m : x ∈ r <;> by_cases n : y ∈ r <;> simp [m,n]

def admissible (s : Nat) := s = 1 ∨ s = 2 ∨ s = 14

theorem observations_pick {s} (hs : admissible s) (f : Row × Test Row → Int) :
    total (observations s) f = pick V s (fun r => f (r,subtest s r)) := by
  rcases hs with rfl|rfl|rfl
  · simp [observations,guests,tsum_map,pick_one,singleton_test]
  · rw [pick_two V List.pairwise_lt_range]
    simp only [observations,guests,show (2:Nat) ≠ 1 by decide,show (2:Nat) ≠ 14 by decide,
      ite_false,tsum_map,tsum_filter,orderedPairs,tsum_flat,upper]
    apply Scores.congr; intro x _
    apply Scores.congr; intro y _
    simp only [bne_iff_ne,decide_eq_true_eq,double_test]
    split <;> split <;> grind
  · simp [observations,tsum_map,tsum_filter,pick,subtest]

variable {u : Runs} {p : Nat → Nat} {a b c d : Row} {i j k l : Nat}

def event (s n : Nat) : Int :=
  if s = 14 then completeFive n else if n = s then 1 else 0

theorem event_eq (A : Axis p a i) (s : Nat) (r : Row) (nd : r.Nodup) :
    event s (cnt i (r.map p)) = (subtest s r).value a := by
  by_cases h : s = 14
  · simp only [event,subtest,h,ite_true,hit_eq A r nd]
  · simp only [event,subtest,h,ite_false,tag_cnt A r nd,count_swap A.valid.2.1 nd]

def byCell (s e : Nat) (w : List Int) (keys : List Row) (i j k l ij ik : Nat) (r : Row) : Int :=
  let ne := cnt i r
  if ne ≠ e then 0 else
    let ny := cnt j r
    let nz := cnt k r
    let get := fun (x y t : Nat) =>
      w[keys.idxOf [t,x-t,y-t,5-t-(x-t)-(y-t)]]?.getD 0
    let f := get ij ny (joint i j r)
    let g := get ik nz (joint i k r)
    (f*f + 38*f*g) * (37*event s (cnt l r) +
      (event s ne + event s ny + event s nz - (if s = 1 then 7 else 1)))

def previous (w : List Int) (i j k : Nat) (r : Row) :=
  let x := cnt i r
  let y := cnt j r
  let f := w[x]?.getD 0
  let g := w[y]?.getD 0
  (f*f + 39*f*g) * (38*completeFive (cnt k r) + (completeFive x + completeFive y - 1))

theorem previous_eq (t : Frame u p) (A : Axis p a i) (B : Axis p b j)
    (C : Axis p c k) (w : List Int) (d : Row) :
    grouped u 14 (previous w i j k) =
    total (older w) (fun q => globalScore q.1 q.2 a b c d) := by
  have sym : Sym (previous w i j k) := by
    intro r s e; simp only [previous,cnt,num_perm e]
  rw [transfer t _ sym,older,tsum_map,observations_pick (Or.inr (Or.inr rfl))]
  apply pick_congr
  intro r h len
  have nd := (show V.Nodup from List.nodup_range).sublist h
  simp only [previous,globalScore,subtest,ite_true,sq,hit,tag_cnt A r nd,tag_cnt B r nd,
    tag_cnt C r nd]
  have m (x : Row) (y : Nat) (hx : Axis p x y) :
      completeFive (count x r) = (hit r).value x := by
    rw [← tag_cnt hx r nd,hit_eq hx r nd]
  rw [m a i A,m b j B,m c k C]; rfl

theorem anchor_eq (t : Frame u p) (A : Axis p a i) (B : Axis p b j)
    (C : Axis p c k) (D : Axis p d l) (s e : Nat) (hs : admissible s) (w : List Int) :
    grouped u s (byCell s e w (menu s e 4) i j k l (joint i j (unpack u)) (joint i k (unpack u))) =
    total (selection s e w a) (fun q => rooted q.1 q.2 a b c d) := by
  have sym (x y) : Sym (byCell s e w (menu s e 4) i j k l x y) := by
    intro r q h; simp only [byCell,cnt,joint,num_perm h] <;> rfl
  rw [transfer t _ (sym _ _),selection,tsum_map,tsum_filter,observations_pick hs]
  apply pick_congr
  intro r h _
  have nd := (show V.Nodup from List.nodup_range).sublist h
  have fee : (subtest s r).target = if s=1 then 7 else 1 := by
    rcases hs with rfl|rfl|rfl <;> rfl
  have rot (b : Row) : count (meet a b) r = count (meet a r) b := by
    simp only [count,meet,List.filter_filter,Bool.and_comm (r.contains _)]
  simp only [byCell,rooted,sq,last,event_eq A s r nd,event_eq B s r nd,event_eq C s r nd]
  simp only [
    event_eq D s r nd,fee,tag_cnt A r nd,tag_cnt B r nd,tag_cnt C r nd,
    tag_joint A B r nd,tag_joint A C r nd,joint_eq t A B,joint_eq t A C,
    count_swap B.valid.2.1 nd,count_swap C.valid.2.1 nd,rot b,rot c,
    lookup,occ,B.valid.1,C.valid.1,beq_iff_eq,ite_not]

def idx (i j k x : Nat) :=
  (if has i x then 1 else 0) + (if has j x then 2 else 0) + (if has k x then 4 else 0)
theorem idx_eq (A : Axis p a i) (B : Axis p b j) (C : Axis p c k) (x : Nat) :
    idx i j k (p x) = cell a b c x := by simp [idx,cell,A.read,B.read,C.read]

def tagCounts (i j k : Nat) (r : Row) :=
  (List.range 8).map fun n => num r (fun x => idx i j k x == n)
def dye (i j k l : Nat) (v r : Row) : Int :=
  if tagCounts i j k r = v then
    37 * completeFive (cnt l r) + (completeFive (cnt i r) + completeFive (cnt j r)
      + completeFive (cnt k r) - 1)
  else 0

theorem counts_size (a b c r : Row) : (counts a b c r).sum = r.length := by
  induction r with
  | nil => rfl
  | cons x xs ih =>
    let f := fun i => (xs.filter fun y => cell a b c y == i).length
    have h (i : Nat) : ((x::xs).filter fun y => cell a b c y == i).length =
        (if cell a b c x = i then 1 else 0) + f i := by
      simp [List.filter_cons,f]; split <;> simp [Nat.add_comm]
    have one : ((List.range 8).map fun i => if cell a b c x = i then 1 else 0).sum = 1 := by
      unfold cell; split <;> split <;> split <;> decide
    have plus (z : Row) (g : Nat → Nat) :
        (z.map fun i => g i + f i).sum = (z.map g).sum + (z.map f).sum := by
      induction z <;> simp_all only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil] <;> omega
    unfold counts at ⊢
    simp only [h,plus _ (fun i => if cell a b c x = i then 1 else 0),one]
    change 1 + (counts a b c xs).sum = xs.length+1
    rw [ih,Nat.add_comm]

theorem subset_sub {s r : Row} (h : s ∈ subsets r) : s.Sublist r := by
  induction r generalizing s with
  | nil => simp [subsets] at h; subst s; exact .slnil
  | cons x r ih =>
    rw [subsets,List.mem_append] at h
    rcases h with m|m
    · exact (ih m).cons x
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp m
      exact (ih hz).cons_cons x

theorem colour_eq (t : Frame u p) (A : Axis p a i) (B : Axis p b j)
    (C : Axis p c k) (D : Axis p d l) (v : Row) :
    grouped u v.sum (dye i j k l v) =
    total (probes (.colour v) a b c) (fun q => last q a b c d) := by
  have sym : Sym (dye i j k l v) := by
    intro r q h; simp only [dye,tagCounts,cnt,num_perm h] <;> rfl
  rw [transfer t _ sym,probes,tsum_map,tsum_filter,pick]
  apply Scores.congr; intro r h
  have nd := (show V.Nodup from List.nodup_range).sublist (subset_sub h)
  have tags : tagCounts i j k (r.map p) = counts a b c r := by
    simp only [tagCounts,num_map,idx_eq A B C]; rfl
  simp only [dye,tags,beq_iff_eq,hit_eq A r nd,hit_eq B r nd,hit_eq C r nd,hit_eq D r nd]
  by_cases m : counts a b c r = v
  · rw [ite_eq_left (by rw [← m,counts_size]),ite_eq_left m,ite_eq_left m]; rfl
  · simp [m]

end PropertyB41.Case28
