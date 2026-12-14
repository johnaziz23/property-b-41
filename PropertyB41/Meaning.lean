import PropertyB41.Capacity
import PropertyB41.Choices
import PropertyB41.Semantics28
namespace PropertyB41.Engine
open Case28 Scores Surplus

def direction (n : Nat) (a b : Row) (f : Nat) := active n (fun x => category a b x == f)
def features (n m f : Nat) (w : List Int) (a b : Row) : List (Row → Int) :=
  let z := lookup 5 m f w a b
  if count a b = m then
    if f = 4 then [z] else
      (ds (direction n a b f)).map fun q r => z r * (bit q.1 r - bit q.2 r)
  else []

def meaning (n : Nat) : Rule → Score Row
  | .probe key k => guarded fun a b c d =>
      total (atTriple n key k a b c) fun t => last t a b c d
  | .pair m f w => guarded fun a b c d =>
      total (features n m f w a b) fun z => sq 37 z c d
  | .anchor s e w => guarded fun a b c d =>
      total (anchored n s e w a) fun q => rooted q.1 q.2 a b c d
  | .old w => guarded fun a b c d =>
      total (prior n w) fun q => globalScore q.1 q.2 a b c d

theorem sound_rule {n H} (lo : 26 ≤ n) (h : Normal n H) (bad : ¬Colourable H) (r : Rule) :
    0 ≤ quad H (meaning n r) := by
  cases r with
  | probe key k => exact triple_ok H h.distinct h.size _ (probes_ok lo h bad key k)
  | pair m f w => exact pair_ok H h.distinct h.size (features n m f w)
  | anchor s e w => exact rooted_ok H h.distinct h.size _ (anchored_ok lo h bad s e w)
  | old w =>
    apply global_ok H h.distinct h.size (prior n w)
    intro q m
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp m
    exact hit_valid bad s

variable {n : Nat} {u : Runs} {p : Nat → Nat} {a b c d : Row} {i j k l : Nat}

theorem maskN (t : Live n u p) (A : Axis p a i) (B : Axis p b j) (C : Axis p c k) :
    mask (unpack u) i j k = popN n a b c := by
  funext z
  rw [mask,live_num t]; simp only [idx_eq A B C]; rfl

private theorem cut_and (n : Nat) (f g : Nat → Bool) :
    active n (fun x => f x && g x) = fun x => active n f x && g x := by
  funext x; simp only [active,Bool.and_assoc,Bool.and_comm (g x)]

theorem takenN (t : Live n u p) (A : Axis p a i) (B : Axis p b j) (C : Axis p c k)
    (D : Axis p d l) (z : Nat) :
    withLast (unpack u) i j k l z = occN n a b c z d := by
  rw [withLast,live_num t]
  simp only [idx_eq A B C,D.read,cut_and]; rfl

theorem restrict_inner (t : Live n u p) (A : Axis p a i) (B : Axis p b j)
    (C : Axis p c k) (D : Axis p d l) (f : Nat) :
    kernel (unpack u) i j f k l = inner (direction n a b f) c d := by
  simp only [kernel,live_num t,part_eq A B,C.read,D.read,cut_and]; rfl

theorem coordN (t : Live n u p) (A : Axis p a i) (B : Axis p b j) (C : Axis p c k) :
    coord (unpack u) i j k = occ a b c := by
  simp only [coord,occ,live_third t A B C,live_joint t A C,live_joint t B C,C.valid.1]

theorem pairN (t : Live n u p) (A : Axis p a i) (B : Axis p b j)
    (C : Axis p c k) (D : Axis p d l) (m f : Nat) (w : List Int) :
    vScore (unpack u) i j k l m f w =
      total (features n m f w a b) (fun z => sq 37 z c d) := by
  rw [vScore,features,live_joint t A B]
  by_cases h : count a b = m
  · by_cases s : f = 4
    · simp only [h,s,ite_true,cons,nil,Int.add_zero,sq,coordN t A B C,coordN t A B D,lookup]
    simp only [h,ite_true,ite_eq_right s,coordN t A B C,coordN t A B D,restrict_inner t A B C C,
      restrict_inner t A B C D]
    rw [tsum_map,← inner_formula,← inner_formula,← scale,← scale,← add]
    symm
    apply Scores.congr; intro q _
    dsimp only [sq,diffs,lookup]
    grind
  · simp [h]

theorem colourN (t : Live n u p) (A : Axis p a i) (B : Axis p b j)
    (C : Axis p c k) (D : Axis p d l) (v : Row) :
    grouped u v.sum (dye i j k l v) =
    total (tests n a b c (.colour v)) (fun q => last q a b c d) := by
  have sym : Sym (dye i j k l v) := by
    intro r q h; simp only [dye,tagCounts,cnt,num_perm h] <;> rfl
  rw [transferN t _ sym,tests,tsum_map,tsum_filter,pick]
  apply Scores.congr; intro r h
  have nd := List.nodup_range.sublist (subset_sub h)
  simp only [dye,tagged A B C,beq_iff_eq,hit_eq A r nd,hit_eq B r nd,hit_eq C r nd,hit_eq D r nd]
  by_cases m : counts a b c r = v
  · rw [ite_eq_left (by rw [← m,counts_size]),ite_eq_left m,ite_eq_left m]; rfl
  · simp [m]

theorem ruleN (t : Live n u p) (A : Axis p a i) (B : Axis p b j) (C : Axis p c k)
    (D : Axis p d l) (nd : [a,b,c,d].Nodup) (r : Rule) (ok : supported r = true) :
    regular n u (unpack u) (sig3 (unpack u) i j k) i j k l r = meaning n r a b c d := by
  cases r with
  | pair m f w =>
    rw [regular,evalRule,meaning,guarded,ite_eq_left nd,pairN t A B C D] <;> simp
  | anchor s e w =>
    rw [regular,meaning,guarded,ite_eq_left nd,anchored_eq t A B C D]
  | old w =>
    rw [regular,meaning,guarded,ite_eq_left nd,prior_eq t A B C]
  | probe key k' =>
    rw [live_sig t A B C,meaning,guarded,ite_eq_left nd,atTriple]
    cases k' with
    | degreeAt z =>
      by_cases e : tripleKey a b c = key <;>
        simp [regular,evalRule,e,shortPoint,maskN t A B C,takenN t A B C D]
    | two x y =>
      have dis : ∀ k, k < 3 → column x k = 0 ∨ column y k = 0 :=
        fun k hk => by simpa using List.all_eq_true.mp (show disjointBits x y = true from ok) k (List.mem_range.mpr hk)
      by_cases e : tripleKey a b c = key <;>
        simp [regular,evalRule,e,shortBoth n a b c d x y dis,prod,maskN t A B C,takenN t A B C D]
    | colour v =>
      by_cases e : tripleKey a b c = key <;> simp [regular,evalRule,e,colourN t A B C D]

end PropertyB41.Engine
