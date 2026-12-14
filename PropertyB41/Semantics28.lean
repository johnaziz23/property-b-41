import PropertyB41.Compute28
namespace PropertyB41.Case28
open Scores Surplus

variable {u : Runs} {p : Nat → Nat} {a b c d : Row} {i j k l : Nat}
theorem mask_eq (t : Frame u p) (A : Axis p a i) (B : Axis p b j) (C : Axis p c k) :
    mask (unpack u) i j k = population a b c := by
  funext n
  rw [mask,num_frame t]; simp only [idx_eq A B C]; rfl

theorem withLast_eq (t : Frame u p) (A : Axis p a i) (B : Axis p b j)
    (C : Axis p c k) (D : Axis p d l) (n : Nat) :
    withLast (unpack u) i j k l n = occupancy a b c n d := by
  rw [withLast,num_frame t]; simp only [idx_eq A B C,D.read]; rfl

theorem part_eq (A : Axis p a i) (B : Axis p b j) (x : Nat) :
    part i j (p x) = category a b x := by simp [part,category,A.read,B.read]
theorem kernel_eq (t : Frame u p) (A : Axis p a i) (B : Axis p b j)
    (C : Axis p c k) (D : Axis p d l) (f : Nat) :
    kernel (unpack u) i j f k l = inner (fun x => category a b x == f) c d := by
  simp only [kernel,num_frame t,part_eq A B,C.read,D.read]; rfl

theorem coord_eq (t : Frame u p) (A : Axis p a i) (B : Axis p b j) (C : Axis p c k) :
    coord (unpack u) i j k = occ a b c := by
  simp only [coord,occ,third_eq t A B C,joint_eq t A C,joint_eq t B C,C.valid.1]

theorem vScore_eq (t : Frame u p) (A : Axis p a i) (B : Axis p b j)
    (C : Axis p c k) (D : Axis p d l) (n f : Nat) (w : List Int) :
    vScore (unpack u) i j k l n f w = vectorShort n f w a b c d := by
  simp only [vScore,vectorShort,sq,lookup,joint_eq t A B,coord_eq t A B C,
    coord_eq t A B D,kernel_eq t A B C C,kernel_eq t A B C D] <;> rfl

theorem rule_eq (t : Frame u p) (A : Axis p a i) (B : Axis p b j)
    (C : Axis p c k) (D : Axis p d l) (nd : [a,b,c,d].Nodup) (r : Rule)
    (ok : allowed r = true) :
    evalRule u (unpack u) (sig3 (unpack u) i j k) i j k l r =
      short r a b c d := by
  cases r with
  | pair n f w =>
    rw [evalRule,short,guarded,ite_eq_left nd,vScore_eq t A B C D]
  | anchor s n w =>
    have h : admissible s := by simpa [allowed,admissible,or_assoc] using ok
    rw [evalRule,short,Rule.score,guarded,ite_eq_left nd,anchor_eq t A B C D s n h]
  | old w =>
    rw [evalRule,short,Rule.score,guarded,ite_eq_left nd,previous_eq t A B C]
  | probe key probe =>
    rw [sig_eq t A B C]
    cases probe with
    | degreeAt z =>
      simp only [evalRule,short,guarded,ite_eq_left nd,pointShort,
        mask_eq t A B C,withLast_eq t A B C D]
    | two x y =>
      have h : disjointBits x y = true := ok
      simp only [evalRule,short,h,ite_true,guarded,ite_eq_left nd,bothShort,
        prod,mask_eq t A B C,withLast_eq t A B C D]
    | colour z =>
      by_cases eq : tripleKey a b c = key
      · simp only [evalRule,short,Rule.score,guarded,ite_eq_left nd,bank,eq,ite_true,
          colour_eq t A B C D]
      · simp [evalRule,short,Rule.score,guarded,nd,bank,eq]

def Related (p : Nat → Nat) (f : Score Row) (g : Score Nat) :=
  ∀ {a b c d : Row} {i j k l : Nat}, Axis p a i → Axis p b j → Axis p c k →
    Axis p d l → [a,b,c,d].Nodup → f a b c d = g i j k l

theorem calculation (t : Frame u p) : Related p (weighted tests28) (calculate u) := by
  intro a b c d i j k l A B C D nd
  rw [← fast_eq,weighted,fastTests,tsum_map,calculate]
  apply Scores.congr; intro r m
  rw [rule_eq t A B C D nd r.2 (List.all_eq_true.mp allowed_all r m)]
  cases r with
  | mk n y => cases y <;> rfl

variable {f f' : Score Row} {g g' : Score Nat}
private theorem addR (x : Related p f g) (y : Related p f' g') :
    Related p (plus f f') (plus g g') := by
  intro a b c d i j k l A B C D nd
  rw [plus,plus,x A B C D nd,y A B C D nd]
private theorem r12 (x : Related p f g) : Related p (s12 f) (s12 g) := by
  intro a b c d i j k l A B C D nd
  exact x B A C D ((List.Perm.swap b a [c,d]).nodup_iff.mp nd)
private theorem r23 (x : Related p f g) : Related p (s23 f) (s23 g) := by
  intro a b c d i j k l A B C D nd
  exact x A C B D (((List.Perm.swap c b [d]).cons a).nodup_iff.mp nd)
private theorem r34 (x : Related p f g) : Related p (s34 f) (s34 g) := by
  intro a b c d i j k l A B C D nd
  exact x A B D C ((((List.Perm.swap d c []).cons b).cons a).nodup_iff.mp nd)
theorem orbit_related (x : Related p f g) : Related p (orbit f) (orbit g) := by
  have h : Related p (sym2 f) (sym2 g) := addR x (r12 x)
  have j : Related p (sym3 f) (sym3 g) := addR (addR h (r23 h)) (r12 (r23 h))
  intro a b c d i j₀ k l A B C D nd
  exact addR (addR j (r34 j)) (addR (r23 (r34 j)) (r12 (r23 (r34 j)))) A B C D nd

end PropertyB41.Case28
