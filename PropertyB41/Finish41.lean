import PropertyB41.Base21
import PropertyB41.Base22
import PropertyB41.Base23
import PropertyB41.Base24
import PropertyB41.Moves21
import PropertyB41.Replay.Moves22
import PropertyB41.Replay.Moves23
import PropertyB41.Replay.Moves24
namespace PropertyB41
open SmallOrders

theorem lower_bound_41 : LowerBound41 :=
  SmallOrders.assemble N21.signs N21.moves N22.signs (N22.proof allMoves22)
    N23.signs (N23.proof allMoves23) Order24.base_checked (proof24 allMoves24)
#print axioms lower_bound_41
end PropertyB41
