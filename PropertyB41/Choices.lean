import PropertyB41.Probes
namespace PropertyB41.Engine
open Case28 Scores Surplus

def samples (n s : Nat) :=
  (subsets (List.range n)).filter fun r => r.length == s
def anchored (n s e : Nat) (w : List Int) (a : Row) :=
  ((samples n s).filter fun r => count a r == e).map
    fun r => (subtest (mode s) r,lookup s e 4 w a r)
def prior (n : Nat) (w : List Int) :=
  (samples n (n/2)).map fun r => (hit r,fun a => w[count a r]?.getD 0)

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

theorem anchored_ok {n H} (lo : 26 ≤ n) (h : Normal n H) (bad : ¬Colourable H)
    (s e : Nat) (w : List Int) (a : Row) (t) (m : t ∈ anchored n s e w a) :
    Valid H t.1 := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp m
  obtain ⟨sub,len⟩ := List.mem_filter.mp (List.mem_filter.mp hr).1
  have sub' := subset_sub sub
  have nd := List.nodup_range.sublist sub'
  have within := sub'.subset
  have eq := beq_iff_eq.mp len
  change Valid H (subtest (mode s) r)
  by_cases one : s = 1
  · subst one
    match r with
    | [x] =>
      rw [show mode 1 = 1 by rfl,singleton_test]
      exact point_ok lo h (within (by simp))
    | [] | _::_::_ => simp at eq
  by_cases two : s = 2
  · subst two
    match r with
    | [x,y] =>
      rw [show mode 2 = 2 by rfl,double_test]
      exact pair_ok' lo h (within (by simp)) (within (by simp)) (by simpa using nd)
    | [] | [_] | _::_::_::_ => simp at eq
  · rw [show mode s = 14 by simp [mode,one,two]]
    exact hit_valid bad r

variable {n : Nat} {u : Runs} {p : Nat → Nat} {a b c d : Row} {i j k l : Nat}

theorem prior_eq (t : Live n u p) (A : Axis p a i) (B : Axis p b j)
    (C : Axis p c k) (w : List Int) (d : Row) :
    grouped u (n/2) (previous w i j k) =
    total (prior n w) (fun q => globalScore q.1 q.2 a b c d) := by
  have sym : Sym (previous w i j k) := by
    intro r s e; simp only [previous,cnt,num_perm e]
  rw [transferN t _ sym,prior,tsum_map,samples,tsum_filter,pick]
  apply Scores.congr; intro r h
  have nd := List.nodup_range.sublist (subset_sub h)
  simp only [previous,globalScore,sq,hit_eq A r nd,hit_eq B r nd,hit_eq C r nd,beq_iff_eq]
  simp only [tag_cnt A r nd,tag_cnt B r nd] <;> rfl

theorem anchored_eq (t : Live n u p) (A : Axis p a i) (B : Axis p b j)
    (C : Axis p c k) (D : Axis p d l) (s e : Nat) (w : List Int) :
    grouped u s (byCell (mode s) e w (menu s e 4) i j k l
        (joint i j (unpack u)) (joint i k (unpack u))) =
    total (anchored n s e w a) (fun q => rooted q.1 q.2 a b c d) := by
  have sym (x y) : Sym (byCell (mode s) e w (menu s e 4) i j k l x y) := by
    intro r q h; simp only [byCell,cnt,joint,num_perm h] <;> rfl
  rw [transferN t _ (sym _ _),anchored,tsum_map,tsum_filter,samples,tsum_filter,pick]
  apply Scores.congr
  intro r h
  have nd := List.nodup_range.sublist (subset_sub h)
  have fee : (subtest (mode s) r).target = if mode s = 1 then 7 else 1 := by
    unfold subtest; split
    next eq => rw [eq]; rfl
    next => rfl
  have rot (b : Row) : count (meet a b) r = count (meet a r) b := by
    simp only [count,meet,List.filter_filter,Bool.and_comm (r.contains _)]
  simp only [byCell,rooted,sq,last,event_eq A (mode s) r nd,event_eq B (mode s) r nd,
    event_eq C (mode s) r nd,event_eq D (mode s) r nd,fee]
  simp only [tag_cnt A r nd,tag_cnt B r nd,tag_cnt C r nd,
    tag_joint A B r nd,tag_joint A C r nd,live_joint t A B,live_joint t A C,
    count_swap B.valid.2.1 nd,count_swap C.valid.2.1 nd,rot b,rot c,
    lookup,occ,B.valid.1,C.valid.1,beq_iff_eq,ite_not] <;> rfl

end PropertyB41.Engine
