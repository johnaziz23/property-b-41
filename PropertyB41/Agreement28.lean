import PropertyB41.Rotation28
import PropertyB41.Semantics28
namespace PropertyB41.Case28
open Scores

/-- The only computational obligation left is an equation on finite data.
The statement relates *sums*, not the individual order of the ledger columns. -/
theorem agree_of_check (ok : ledger.all checkEntry = true) : EvaluationAgreement := by
  intro a b c d ha hb hc hd nd v m r hr eq
  have route := List.all_eq_true.mp routing r hr
  simp only [Bool.and_eq_true] at route
  have perm := of_decide_eq_true route.1
  obtain ⟨⟨i,j,k,l⟩,order,bits⟩ := List.any_eq_true.mp route.2
  obtain ⟨A,B,C,D⟩ := decode a b c d r ha hb hc hd i j k l bits
  have h : ∀ z ∈ [d,c,b,a], RowAt 28 z := by
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl <;> assumption
  have frame := build_frame _ h v.1 r perm eq
  have sem := orbit_related (calculation frame) A B C D nd
  exact sem.trans ((unchanged _ _ order).trans (beq_iff_eq.mp (List.all_eq_true.mp ok v m)))

end PropertyB41.Case28
