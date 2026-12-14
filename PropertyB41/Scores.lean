import PropertyB41.Normal

namespace PropertyB41
namespace Scores

variable {α β : Type}

def total (L : List α) (f : α → Int) : Int := (L.map f).sum

@[simp] theorem nil (f : α → Int) : total [] f = 0 := rfl
@[simp] theorem cons (x : α) (L : List α) (f : α → Int) :
    total (x::L) f = f x + total L f := by simp [total]

theorem add (L : List α) (f g : α → Int) :
    total L (fun x => f x + g x) = total L f + total L g := by
  induction L with
  | nil => rfl
  | cons x L ih => simp only [cons,ih]; omega

theorem scale (L : List α) (a : Int) (f : α → Int) :
    total L (fun x => a * f x) = a * total L f := by
  induction L with
  | nil => simp
  | cons x L ih => simp only [cons,ih,Int.mul_add]

@[simp] theorem zero (L : List α) : total L (fun _ => 0) = 0 := by
  induction L <;> simp_all

theorem swap (L : List α) (K : List β) (f : α → β → Int) :
    total L (fun x => total K (f x)) = total K (fun y => total L (fun x => f x y)) := by
  induction L with
  | nil => simp only [nil,zero]
  | cons x L ih => simp only [cons,ih,add]

theorem nonneg {L : List α} {f : α → Int} (h : ∀ x ∈ L, 0 ≤ f x) :
    0 ≤ total L f := by
  induction L with
  | nil => exact Int.le_refl _
  | cons x L ih =>
    rw [cons]
    exact Int.add_nonneg (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem bound {L : List α} {f : α → Int} (h : ∀ x ∈ L, f x ≤ 0) :
    total L f ≤ 0 := by
  induction L with
  | nil => exact Int.le_refl _
  | cons x L ih =>
    have := h x (by simp)
    have := ih (fun y hy => h y (by simp [hy]))
    rw [cons]; omega

theorem strict {L : List α} {f : α → Int} (h : ∀ x ∈ L, f x ≤ 0)
    {y : α} (hy : y ∈ L) (neg : f y < 0) : total L f < 0 := by
  induction L with
  | nil => simp at hy
  | cons x L ih =>
    rw [cons]
    have head := h x (by simp)
    have tail : ∀ z ∈ L, f z ≤ 0 := fun z hz => h z (by simp [hz])
    rcases List.mem_cons.mp hy with rfl | m
    · have := bound tail; omega
    · have := ih tail m; omega

abbrev Score (α : Type) := α → α → α → α → Int
def quad (L : List α) (f : Score α) :=
  total L fun a => total L fun b => total L fun c => total L fun d => f a b c d

def s12 (f : Score α) : Score α := fun a b c d => f b a c d
def s23 (f : Score α) : Score α := fun a b c d => f a c b d
def s34 (f : Score α) : Score α := fun a b c d => f a b d c
def plus (f g : Score α) : Score α := fun a b c d => f a b c d + g a b c d

@[simp] theorem q12 (L : List α) (f : Score α) : quad L (s12 f) = quad L f :=
  swap L L (fun a b => total L fun c => total L fun d => f b a c d)
@[simp] theorem q23 (L : List α) (f : Score α) : quad L (s23 f) = quad L f :=
  congrArg (total L) (funext fun a => swap L L (fun b c => total L fun d => f a c b d))
@[simp] theorem q34 (L : List α) (f : Score α) : quad L (s34 f) = quad L f :=
  congrArg (total L) (funext fun a => congrArg (total L)
    (funext fun b => swap L L (fun c d => f a b d c)))
@[simp] theorem qadd (L : List α) (f g : Score α) :
    quad L (plus f g) = quad L f + quad L g := by simp only [quad,plus,add]

-- Insert each possible last element. Multiplicities are retained even
-- if two different orderings have the same membership-cell counts.
def sym2 (f : Score α) := plus f (s12 f)
def sym3 (f : Score α) :=
  let t := sym2 f
  plus (plus t (s23 t)) (s12 (s23 t))
def orbit (f : Score α) :=
  let t := sym3 f
  plus (plus t (s34 t)) (plus (s23 (s34 t)) (s12 (s23 (s34 t))))

theorem orbit_sum (L : List α) (f : Score α) :
    quad L (orbit f) = 24 * quad L f := by
  simp only [orbit,sym3,sym2,qadd,q12,q23,q34]
  omega

def weighted (tests : List (Nat × Score α)) : Score α :=
  fun a b c d => total tests fun t => (t.1 : Int) * t.2 a b c d

theorem weighted_ok (L : List α) (tests : List (Nat × Score α))
    (h : ∀ t ∈ tests, 0 ≤ quad L t.2) : 0 ≤ quad L (weighted tests) := by
  induction tests with
  | nil => simp [quad,weighted]
  | cons t ts ih =>
    have ht := Int.mul_nonneg (Int.natCast_nonneg t.1) (h t (by simp))
    have hr := ih (fun s hs => h s (by simp [hs]))
    unfold quad weighted at *
    simp only [cons,add,scale]
    exact Int.add_nonneg ht hr

theorem negative {L : List α} {f : Score α}
    (le : ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, ∀ d ∈ L, f a b c d ≤ 0)
    {a b c d : α} (ma : a ∈ L) (mb : b ∈ L) (mc : c ∈ L) (md : d ∈ L)
    (lt : f a b c d < 0) : quad L f < 0 := by
  unfold quad
  apply strict _ ma
  · apply strict _ mb
    · apply strict _ mc
      · exact strict (le a ma b mb c mc) md lt
      · exact fun z hz => bound (le a ma b mb z hz)
    · exact fun y hy => bound fun z hz => bound (le a ma y hy z hz)
  · exact fun x hx => bound fun y hy => bound fun z hz => bound (le x hx y hy z hz)

end Scores
end PropertyB41
