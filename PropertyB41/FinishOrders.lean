import PropertyB41.Suite
import PropertyB41.Numbers

namespace PropertyB41.Engine

theorem colourable26 : ∀ H, Normal 26 H → Colourable H :=
  close (n:=26) (by decide) (by decide) accepts26 numbers26

theorem colourable27 : ∀ H, Normal 27 H → Colourable H :=
  close (n:=27) (by decide) (by decide) accepts27 numbers27

theorem remaining_iff : LowerBound41 ↔
    ∀ n, 21 ≤ n → n ≤ 25 → ∀ H, Normal n H → Colourable H :=
  reduce_to_five numbers26 numbers27

end PropertyB41.Engine
