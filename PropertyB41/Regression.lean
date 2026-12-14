import PropertyB41.Engine
import PropertyB41.Native28
namespace PropertyB41.Engine
open Case28 Scores

-- At order 28 the generalized evaluator is the original one pointwise,
-- not merely equal in its final verdict.
theorem compatibility (u : Runs) (v sig : Row) (i j k l : Nat) (r : Rule)
    (ok : allowed r = true) :
    regular 28 u v sig i j k l r = evalRule u v sig i j k l r := by
  cases r with
  | anchor s e w =>
    simp only [allowed,Bool.or_eq_true,beq_iff_eq] at ok
    rcases ok with (rfl|rfl)|rfl <;> rfl
  | _ => rfl

theorem sameScore (u : Runs) : score 28 plan28 u = calculate u := by
  funext i j k l
  simp only [score,plan28,calculate,nil,Int.add_zero]
  apply Scores.congr; intro r m
  rw [compatibility _ _ _ _ _ _ _ _ (List.all_eq_true.mp allowed_all r m)]

theorem regression (e : Entry) (m : e ∈ ledger) : value 28 plan28 e = e.2.sum := by
  have old := beq_iff_eq.mp (List.all_eq_true.mp computed28 e m)
  have len : e.1.length = 16 := by
    have h := List.all_eq_true.mp ledger_signs e m
    simp only [good,Bool.and_eq_true,beq_iff_eq] at h
    exact h.1.1
  have eq : trim 28 e.1 = e.1 := by
    cases h : e.1 with
    | nil => simp [h] at len
    | cons => rfl
  rw [value,sameScore,eq]
  exact old

theorem numbers28 : ledger.all (negative 28 plan28) = true := by
  apply List.all_eq_true.mpr; intro e m
  have s := List.all_eq_true.mp ledger_signs e m
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at s
  simp only [negative,regression e m,decide_eq_true_eq,s.2]
end PropertyB41.Engine
