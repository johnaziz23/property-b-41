import PropertyB41.RepairCheck
import PropertyB41.Inputs21
import PropertyB41.Inputs22
import PropertyB41.Inputs23
import PropertyB41.Finish25
import PropertyB41.Checkpoint24

namespace PropertyB41.SmallOrders
open Case28 Engine
set_option maxHeartbeats 0
set_option maxRecDepth 8192

namespace N21
theorem allowed : Allowed data := by
  constructor
  · decide +kernel
  · decide +kernel
  · unfold Ready; decide +kernel
  · unfold Small; decide +kernel
  · intro h
    first | exact (False.elim ((by decide : ¬21 < 22) h)) | decide +kernel

theorem sufficient (base : ledger.all (baseTest data) = true) (repair : RepairBound data) :
    ∀ H, Normal 21 H → Colourable H := close_ledger data allowed base repair
end N21

namespace N22
theorem allowed : Allowed data := by
  constructor
  · decide +kernel
  · decide +kernel
  · unfold Ready; decide +kernel
  · unfold Small; decide +kernel
  · intro h
    first | exact (False.elim ((by decide : ¬22 < 22) h)) | decide +kernel

theorem sufficient (base : ledger.all (baseTest data) = true) (repair : RepairBound data) :
    ∀ H, Normal 22 H → Colourable H := close_ledger data allowed base repair
end N22

namespace N23
theorem allowed : Allowed data := by
  constructor
  · decide +kernel
  · decide +kernel
  · unfold Ready; decide +kernel
  · unfold Small; decide +kernel
  · intro h
    first | exact (False.elim ((by decide : ¬23 < 22) h)) | decide +kernel

theorem sufficient (base : ledger.all (baseTest data) = true) (repair : RepairBound data) :
    ∀ H, Normal 23 H → Colourable H := close_ledger data allowed base repair
end N23

theorem assemble
    (b21 : ledger.all (baseTest N21.data) = true) (r21 : RepairBound N21.data)
    (b22 : ledger.all (baseTest N22.data) = true) (r22 : RepairBound N22.data)
    (b23 : ledger.all (baseTest N23.data) = true) (r23 : RepairBound N23.data)
    (b24 : Order24.BaseBound) (r24 : Order24.RepairBound) : LowerBound41 := by
  apply remaining_four_iff.mpr
  intro n lo hi
  have : n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · exact N21.sufficient b21 r21
  · exact N22.sufficient b22 r22
  · exact N23.sufficient b23 r23
  · exact Order24.conditional24 b24 r24
end PropertyB41.SmallOrders
