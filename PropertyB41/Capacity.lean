import PropertyB41.Live
namespace PropertyB41.Engine
open Case28 Scores Surplus

-- Enumerate five-subsets, NOT sequences of five labels. Canonical rows
-- of a normal family occur here, and distinct rows use distinct slots.
def pool (n : Nat) := (subsets (List.range n)).filter fun x => x.length == 5
def fits (a b c z : Row) := fun r => counts a b c r == z
def limitTest (n : Nat) (a b c z : Row) : Test Row :=
  ⟨fun r => -(if fits a b c z r then 1 else 0 : Int),
    -(((pool n).filter (fits a b c z)).length : Int)⟩

theorem sub_mem {x v : Row} (h : x.Sublist v) : x ∈ subsets v := by
  induction h with
  | slnil => simp [subsets]
  | cons _ _ ih => rw [subsets]; exact List.mem_append_left _ ih
  | cons_cons a _ ih =>
    rw [subsets]; exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩)

theorem pool_mem {n : Nat} (le : n ≤ 28) {x : Row} (h : RowAt n x) : x ∈ pool n := by
  apply List.mem_filter.mpr
  refine ⟨sub_mem ?_,by simp [h.1]⟩
  have e : (List.range n).filter (fun y => decide (y ∈ x)) = x := by
    rw [← active_range le,List.filter_filter]
    refine Eq.trans ?_ h.2.2.1
    apply List.filter_congr; intro y _
    by_cases m : y ∈ x
    · simp [m,List.mem_range.mp (h.2.2.2 m)]
    · simp [m]
  exact e ▸ (show ((List.range n).filter fun y => decide (y ∈ x)).Sublist
    (List.range n) from List.filter_sublist)

theorem counted (xs : Rows) (f : Row → Bool) :
    total xs (fun r => if f r then 1 else 0) = ((xs.filter f).length : Int) := by
  have h := tsum_filter xs f (fun _ => 1)
  rw [constant,Int.mul_one] at h
  exact h.symm

theorem valid_limit {n H} (le : n ≤ 28) (h : Normal n H) (a b c z : Row) :
    Valid H (limitTest n a b c z) := by
  let f := fits a b c z
  have sub : H.filter f ⊆ (pool n).filter f := by
    intro x hx
    obtain ⟨m,q⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨pool_mem le ⟨(h.uniform x m).1,(h.uniform x m).2,
      h.ordered x m,h.supp x m⟩,q⟩
  have le' := List.Nodup.length_le_of_subset (h.distinct.filter f) sub
  have neg (xs : Rows) :
      total xs (fun r => -(if f r then 1 else 0 : Int)) = -((xs.filter f).length : Int) := by
    rw [← counted]
    induction xs with
    | nil => rfl
    | cons _ _ ih => rw [cons,cons,ih]; omega
  change -(((pool n).filter f).length : Int) ≤ total H (fun r => -(if f r then 1 else 0 : Int))
  rw [neg H]
  omega

def limitBank (n : Nat) (key z a b c : Row) : List (Test Row) :=
  if tripleKey a b c = key then [limitTest n a b c z] else []
def limitScore (n : Nat) (key z : Row) : Score Row :=
  guarded fun a b c d => total (limitBank n key z a b c) (fun t => last t a b c d)
theorem limit_ok {n H} (le : n ≤ 28) (h : Normal n H) (key z : Row) :
    0 ≤ quad H (limitScore n key z) := by
  apply triple_ok H h.distinct h.size (limitBank n key z)
  intro a b c t m
  unfold limitBank at m
  split at m
  · simp only [List.mem_singleton] at m; subst t; exact valid_limit le h a b c z
  · simp at m

variable {n : Nat} {u : Runs} {p : Nat → Nat} {a b c d : Row} {i j k l : Nat}

theorem tagged (A : Axis p a i) (B : Axis p b j) (C : Axis p c k) (r : Row) :
    tagCounts i j k (r.map p) = counts a b c r := by
  simp only [tagCounts,num_map,idx_eq A B C]; rfl

theorem cap_eq (t : Live n u p) (A : Axis p a i) (B : Axis p b j) (C : Axis p c k)
    (D : Axis p d l) (nd : [a,b,c,d].Nodup) (key z : Row) :
    cap u (unpack u) (sig3 (unpack u) i j k) i j k l key z = limitScore n key z a b c d := by
  have sym : Sym (matchCost i j k z) := by
    intro r q h; simp only [matchCost,tagCounts,num_perm h] <;> rfl
  have size : grouped u 5 (matchCost i j k z) =
      (((pool n).filter (fits a b c z)).length : Int) := by
    rw [transferN t _ sym,← counted,pool,tsum_filter,pick]
    simp only [matchCost,tagged A B C,fits,beq_iff_eq]
  have used {r q} (R : Axis p r q) :
      matchCost i j k z ((unpack u).filter (has q)) =
        (if fits a b c z r then 1 else 0 : Int) := by
    have h := t.frame.filter (has q)
    rw [List.filter_map] at h
    have fix : has q ∘ p = r.contains := funext R.read
    rw [fix,real_row t R] at h
    rw [← sym h,matchCost,tagged A B C]
    simp [fits]
  rw [cap,live_sig t A B C,limitScore,guarded,ite_eq_left nd,limitBank]
  split
  · simp only [cons,nil,last,size,used A,used B,used C,used D,limitTest]
    omega
  · rfl
end PropertyB41.Engine
