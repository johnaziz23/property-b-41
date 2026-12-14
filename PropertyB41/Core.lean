import Std

/-!
Finite hypergraphs represented by lists. Repeated groups or different orderings of
one group are harmless for the statement: each occurrence costs one of the 40
slots. The five members *within* each group must be distinct.
-/
namespace PropertyB41

abbrev Board (α : Type) := List (List α)

variable {α : Type}

def Uniform (H : Board α) : Prop :=
  ∀ e ∈ H, e.length = 5 ∧ e.Nodup

def Mono (c : α → Bool) (e : List α) (b : Bool) : Prop :=
  ∀ x ∈ e, c x = b

def Proper (H : Board α) (c : α → Bool) : Prop :=
  ∀ e ∈ H, ∀ b, ¬ Mono c e b

def Colourable (H : Board α) : Prop := ∃ c, Proper H c

/-- The target, *not* an assumed theorem. No cardinality bound on the ambient type. -/
def LowerBound41 : Prop :=
  ∀ (α : Type) (H : Board α), Uniform H → H.length ≤ 40 → Colourable H

def Supported (V : List α) (H : Board α) : Prop :=
  ∀ e ∈ H, ∀ x ∈ e, x ∈ V

def Covered (V : List α) (H : Board α) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V, x ≠ y → ∃ e ∈ H, x ∈ e ∧ y ∈ e

/-- The unrestricted theorem can be reduced to this bounded version. -/
def BoundedCase : Prop :=
  ∀ (α : Type) (V : List α) (H : Board α), V.Nodup → V.length ≤ 28 →
    Supported V H → Uniform H → H.length ≤ 40 → Covered V H → Colourable H

theorem lift_colouring {β : Type} (f : α → β) {H : Board α}
    (h : Colourable (H.map (List.map f))) : Colourable H := by
  obtain ⟨c,hc⟩ := h
  refine ⟨fun x => c (f x), ?_⟩
  intro e he b hm
  apply hc (e.map f) (List.mem_map.mpr ⟨e,he,rfl⟩) b
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  exact hm x hx

end PropertyB41
