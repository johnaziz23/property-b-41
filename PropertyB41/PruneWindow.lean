import PropertyB41.FreeWindow
namespace PropertyB41.RepairCalc
open Order24 Window Case28 Scores
def extendible (i j : Nat) (w : Row) : Charge → Bool
  | .route _ _ m => (w.map (readCode i j)).isPrefixOf m
  | .panel _ => true
def prune (r i j k l : Nat) (v : Row) (q : Charge) : Nat → Row → Row → Int
  | 0, rem, w => pieceFor r v rem w i j k l q
  | h+1, rem, w =>
    if extendible i j w q
    then blocks rem fun x => prune r i j k l v q h (rem.erase x) (w ++ [x])
    else 0

private theorem dead (r i j k l : Nat) (v : Row) (t : Nat) (y m : Row)
    (h : Nat) (rem w : Row) (bad : ¬ (w.map (readCode i j) <+: m)) :
    visit r i j k l v (.route t y m) h rem w = 0 := by
  induction h generalizing w rem with
  | zero =>
    have ne : w.map (readCode i j) ≠ m := fun e => bad (e ▸ List.prefix_rfl)
    simp [visit,pieceFor,activeFee,ne]
  | succ h ih =>
    rw [visit,blocks_eq]
    apply Surplus.zeros
    intro x
    apply ih
    rw [List.map_append]
    exact fun p => bad ((List.prefix_append _ _).trans p)

theorem prune_eq (r i j k l : Nat) (v : Row) (q : Charge) (h : Nat) (rem w : Row) :
    prune r i j k l v q h rem w = visit r i j k l v q h rem w := by
  induction h generalizing w rem with
  | zero => rfl
  | succ h ih =>
    rw [prune]
    split
    · simp only [visit,ih]
    next e =>
      cases q with
      | panel => contradiction
      | route t y m =>
        exact (dead _ _ _ _ _ _ _ _ _ _ _ _ (mt List.isPrefixOf_iff_prefix.mpr e)).symm

def compute (v : Row) (h r : Nat) (q : Charge) (i j k l : Nat) :=
  match q with
  | .route t _ _ => if joint i j v == t then prune r i j k l v q h v [] else 0
  | .panel _ => visit r i j k l v q h v []

theorem compute_eq (v : Row) (h r : Nat) (q : Charge) (i j k l : Nat)
    (a : cnt i v = 5) (b : cnt j v = 5) (c : cnt k v = 5) :
    compute v h r q i j k l = readDraw v h r q i j k l := by
  rw [← fast_eq _ _ _ _ _ _ _ _ a b c]
  cases q <;> simp only [compute,fast,prune_eq]
end PropertyB41.RepairCalc
