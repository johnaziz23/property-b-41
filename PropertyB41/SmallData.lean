import PropertyB41.Read24
namespace PropertyB41.SmallOrders
open Case28 Scores Engine Order24
structure Data where
  n : Nat
  plan : Plan
  points : List (Nat × Row × Nat)
  guests : List (Nat × Nat × List Int)
  draws : List (Nat × Nat × Nat × Charge)
  offsets : List (Row × Int)

def tags (n : Nat) (e : Entry) := unpack (runs (trim n e.1))
def deg (s : Data) (v : Row) : Score Nat := fun i j k l =>
  total s.points (fun t => (t.1 : Int) * readPoint v t.2.1 t.2.2 i j k l) +
  total s.guests (fun t => (t.1 : Int) * readGuest v t.2.1 t.2.2 i j k l)
def capHint (s : Data) (e : Entry) :=
  ((s.offsets.find? fun t => t.1 == e.1).map Prod.snd).getD 0
def combined (s : Data) (e : Entry) :=
  value s.n s.plan e + 1482 * (orbit (deg s (tags s.n e)) 0 1 2 3 + capHint s e)
def baseTest (s : Data) (e : Entry) := decide (combined s e < 0)
end PropertyB41.SmallOrders
