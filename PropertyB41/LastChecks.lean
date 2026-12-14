import PropertyB41.BundleCheck
import PropertyB41.LastCases
namespace PropertyB41.SmallOrders
open RepairCalc Engine Case28
set_option maxHeartbeats 0
set_option maxRecDepth 8192

namespace N22
def bundle := pack (sorted data.draws) 11 4 9
theorem fits : bundle.list = sorted data.draws := by rfl
def checkMoves := testBundle data bundle
theorem proof (ok : ledger.all checkMoves = true) : RepairBound data := settle bundle fits ok
end N22

namespace N23
def bundle := pack (sorted data.draws) 8 3 10
theorem fits : bundle.list = sorted data.draws := by rfl
def checkMoves := testBundle data bundle
theorem proof (ok : ledger.all checkMoves = true) : RepairBound data := settle bundle fits ok
end N23

def bundle24 := pack (sorted Order24.draws) 4 4 10
theorem fits24 : bundle24.list = sorted Order24.draws := by rfl
def checkMoves24 := testBundle24 bundle24
theorem proof24 (ok : ledger.all checkMoves24 = true) : Order24.RepairBound :=
  settle24 bundle24 fits24 ok

-- Nothing from the discovery program is assumed: the two remaining
-- comparisons per size are executable tests of explicit closed data.
theorem all_cases
    (b21 : ledger.all (baseTest N21.data) = true) (r21 : ledger.all (test N21.data) = true)
    (b22 : ledger.all (baseTest N22.data) = true) (r22 : ledger.all N22.checkMoves = true)
    (b23 : ledger.all (baseTest N23.data) = true) (r23 : ledger.all N23.checkMoves = true)
    (b24 : ledger.all (fun e => decide (value 24 Order24.basePlan e ≤ (Order24.bound e).1)) = true)
    (r24 : ledger.all checkMoves24 = true) : LowerBound41 :=
  assemble b21 (valid r21) b22 (N22.proof r22) b23 (N23.proof r23)
    (fun e m => of_decide_eq_true (List.all_eq_true.mp b24 e m)) (proof24 r24)
end PropertyB41.SmallOrders
