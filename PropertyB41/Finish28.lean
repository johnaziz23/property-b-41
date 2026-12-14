import PropertyB41.Agreement28
import PropertyB41.Native28

namespace PropertyB41.Case28

theorem evaluationAgreement : EvaluationAgreement := agree_of_check computed28

/-- Normalised 28-point case, with the ledger equation discharged. -/
theorem colourable28 (H : Rows) (h : Normal 28 H) : Colourable H :=
  close28 evaluationAgreement H h

/-- Exactly which cases still have to be supplied for the unrestricted result. -/
theorem remaining_iff : LowerBound41 ↔
    ∀ n, 21 ≤ n → n ≤ 27 → ∀ H, Normal n H → Colourable H := by
  rw [normal_iff]
  constructor
  · exact fun h n lo hi => h n lo (by omega)
  · intro h n lo hi H hn
    by_cases e : n = 28
    · subst n; exact colourable28 H hn
    · exact h n lo (by omega) H hn

end PropertyB41.Case28
