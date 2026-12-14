import PropertyB41.Engine
import PropertyB41.Rotation28
namespace PropertyB41.Engine
open Case28 Scores
variable {n : Nat} {u : Runs} {p : Nat → Nat} {a b c : Row} {i j k : Nat}

/-- The active points have exactly the claimed tags. All other labels
of the catalogue have tag zero, in every orientation. -/
structure Live (n : Nat) (u : Runs) (p : Nat → Nat) : Prop where
  bound : n ≤ 28
  frame : ((List.range n).map p).Perm (unpack u)
  blank : ∀ x, n ≤ x → p x = 0

def active (n : Nat) (f : Nat → Bool) := fun x => f x && decide (x < n)

theorem active_range (le : n ≤ 28) : (V.filter fun x => decide (x < n)) = List.range n := by
  unfold V
  have aux (m : Nat) (h : n ≤ m) : ((List.range m).filter fun x => decide (x < n)) = List.range n := by
    induction m with
    | zero => have : n = 0 := by omega
              subst n; rfl
    | succ m ih =>
      by_cases e : n = m+1
      · subst n; exact List.filter_eq_self.mpr (fun x hx => decide_eq_true (List.mem_range.mp hx))
      rw [List.range_succ,List.filter_append,ih (by omega)]
      simp [show ¬ m < n by omega]
  exact aux _ le

theorem live_num (t : Live n u p) (f : Nat → Bool) :
    num (unpack u) f = num V (active n (fun x => f (p x))) := by
  rw [← num_perm t.frame,num_map]
  rw [num,num,← active_range t.bound,List.filter_filter]; rfl

theorem live_axis (t : Live n u p) (A : Axis p a i) (q : Nat → Bool) :
    num V (active n (fun x => has i (p x) && q x)) = num a q := by
  have e : active n (fun x => has i (p x) && q x) = fun x => has i (p x) && q x := by
    funext x
    by_cases h : x < n
    · simp [active,h]
    · simp [active,h,t.blank x (by omega),has,column]
  rw [e,on_first A]

theorem live_joint (t : Live n u p) (A : Axis p a i) (B : Axis p b j) :
    joint i j (unpack u) = count a b := by
  rw [joint,live_num t,live_axis t A (fun x => has j (p x))]
  simp only [B.read]; rfl

theorem live_third (t : Live n u p) (A : Axis p a i) (B : Axis p b j) (C : Axis p c k) :
    third i j k (unpack u) = count (meet a b) c := by
  rw [third,live_num t]
  simp only [Bool.and_assoc]
  rw [live_axis t A (fun x => has j (p x) && has k (p x))]
  simp only [B.read,C.read,num,Bool.and_comm (b.contains _),← List.filter_filter]; rfl

theorem live_sig (t : Live n u p) (A : Axis p a i) (B : Axis p b j) (C : Axis p c k) :
    sig3 (unpack u) i j k = tripleKey a b c := by
  rw [sig3,live_joint t A B,live_joint t A C,live_joint t B C,live_third t A B C]; rfl

theorem real_row (t : Live n u p) (A : Axis p a i) :
    (List.range n).filter a.contains = a := by
  have e : active n a.contains = a.contains := by
    funext x
    by_cases h : x < n
    · simp [active,h]
    · simp only [active,← A.read x,t.blank x (by omega)]
      simp [has,column]
  rw [← active_range t.bound,List.filter_filter]
  change V.filter (active n a.contains) = _
  rw [e]
  refine Eq.trans ?_ A.valid.2.2.1
  apply List.filter_congr; intro x _; simp

theorem transferN (t : Live n u p) (f : Row → Int) (h : Sym f) (m : Nat) :
    grouped u m f = pick (List.range n) m (fun s => f (s.map p)) := by
  rw [grouped_eq,← pick_perm t.frame m f h,pick_map]

private theorem remove_zero (s : Row) (ok : 28-n ≤ s[0]?.getD 0) :
    unpack (runs s) = unpack (runs (trim n s)) ++ List.replicate (28-n) 0 := by
  let blocks := fun (v : Row) => ((List.range 15).map Nat.succ).reverse.flatMap
    (fun x => List.replicate (v[x]?.getD 0) x)
  have parts (v : Row) : unpack (runs v) = blocks v ++ List.replicate (v[0]?.getD 0) 0 := by
    rw [runs,expand,unpack,List.flatMap_map,show List.range 16 = 0 :: (List.range 15).map Nat.succ
      from List.range_succ_eq_map,List.reverse_cons,List.flatMap_append]
    simp [blocks]
  have keep : blocks (trim n s) = blocks s := by
    simp only [blocks,← List.map_reverse,List.flatMap_map,trim,List.getElem?_cons_succ]
    cases s <;> simp
  have join (x y : Nat) : List.replicate (x+y) 0 = List.replicate x 0 ++ List.replicate y 0 := by
    induction x with
    | zero => simp
    | succ x ih => rw [Nat.succ_add,List.replicate_succ,ih,List.replicate_succ,List.cons_append]
  rw [parts,parts,keep,List.append_assoc,← join]
  simp [trim,Nat.sub_add_cancel ok]

theorem trimmed (le : n ≤ 28) (zero : ∀ x, n ≤ x → p x = 0)
    (s : Row) (ok : 28-n ≤ s[0]?.getD 0) (f : Frame (runs s) p) :
    Live n (runs (trim n s)) p := by
  refine ⟨le,(List.perm_append_right_iff (List.replicate (28-n) 0)).mp ?_,zero⟩
  have eq : V.map p = (List.range n).map p ++ List.replicate (28-n) 0 := by
    have h : V = List.range n ++ (List.range (28-n)).map (fun i => n+i) := by
      rw [← List.range_add,Nat.add_sub_of_le le]; rfl
    rw [h,List.map_append,List.map_map]
    congr 1
    have m := List.map_eq_replicate_iff.mpr
      (show ∀ x ∈ List.range (28-n), (p ∘ (fun i => n+i)) x = 0 from fun x _ => zero (n+x) (by omega))
    simpa using m
  rw [← eq,← remove_zero s ok]
  exact f

set_option maxHeartbeats 3000000 in
theorem spare : ledger.all (fun v => 7 ≤ v.1[0]?.getD 0) = true := by decide +kernel
theorem ren_zero : renamings.all (fun r => r[0]?.getD 0 == 0) = true := by decide +kernel

end PropertyB41.Engine
