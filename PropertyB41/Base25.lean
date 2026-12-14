import PropertyB41.Inputs25
namespace PropertyB41.Engine
open Case28
set_option maxHeartbeats 0

def offset25 (s : Row) : Int :=
  ((offsets25.find? (fun q => q.1 == s)).map Prod.snd).getD 0

def test25 (e : Entry) := decide (value 25 plan25 e + offset25 e.1 < 0)

theorem numbers25 : ledger.all test25 = true := by
  rw [← schedule]
  native_decide
end PropertyB41.Engine
