import PropertyB41.Core

namespace PropertyB41
variable {α β : Type}

def tally (s : List α) (f : α → Nat) : Nat := (s.map f).sum

@[simp] theorem tally_nil (f : α → Nat) : tally [] f = 0 := rfl

@[simp] theorem tally_cons (x : α) (s : List α) (f : α → Nat) :
    tally (x :: s) f = f x + tally s f := by simp [tally]

@[simp] theorem tally_zero (s : List α) : tally s (fun _ => 0) = 0 := by
  induction s <;> simp_all

theorem tally_add (s : List α) (f g : α → Nat) :
    tally s (fun x => f x + g x) = tally s f + tally s g := by
  induction s with
  | nil => rfl
  | cons x s ih => simp only [tally_cons, ih]; omega

theorem tally_swap (s : List α) (t : List β) (f : α → β → Nat) :
    tally s (fun x => tally t (f x)) = tally t (fun y => tally s (fun x => f x y)) := by
  induction s with
  | nil => simp
  | cons x s ih => simp only [tally_cons, ih, tally_add]

theorem tally_lower {s : List α} {f : α → Nat} {k : Nat} (h : ∀ x ∈ s, k ≤ f x) :
    s.length * k ≤ tally s f := by
  induction s with
  | nil => simp
  | cons x s ih =>
    have hx := h x (by simp)
    have hs := ih (fun y hy => h y (by simp [hy]))
    rw [tally_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem tally_upper {s : List α} {f : α → Nat} {k : Nat} (h : ∀ x ∈ s, f x ≤ k) :
    tally s f ≤ s.length * k := by
  induction s with
  | nil => simp
  | cons x s ih =>
    have hx := h x (by simp)
    have hs := ih (fun y hy => h y (by simp [hy]))
    rw [tally_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

end PropertyB41
