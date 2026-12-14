import PropertyB41.BatchPanels
namespace PropertyB41.RepairCalc
open Case28 Scores Order24 Engine SmallOrders

-- A split is never trusted: the caller must prove B.list = the original menu.
def pack (D : Menu) (cut h r : Nat) : Bundle :=
  ⟨D.take cut,h,r,(D.drop cut).map fun t =>
    (t.1,match t.2.2.2 with | .panel z => z | _ => [])⟩

def checkWith (n : Nat) (B : Bundle) (F : Nat → Nat → Int) (price : Entry → Int) (e : Entry) :=
  let v := tags n e
  [0,1,2,3].all (fun i => cnt i v == 5) &&
    decide (orbit (merged B F v) 0 1 2 3 ≤ price e)

theorem bundle_ok (n : Nat) (B : Bundle) (price : Entry → Int)
    (ok : ledger.all (checkWith n B (lookupPrice B.panels (matrix B.panels)) price) = true) :
    ∀ e ∈ ledger, orbit (exactSum B.list (tags n e)) 0 1 2 3 ≤ price e := by
  rw [price_ok] at ok
  intro e he
  let v := tags n e
  obtain ⟨h,lt⟩ := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp ok e he)
  have a : cnt 0 v = 5 := beq_iff_eq.mp (List.all_eq_true.mp h 0 (by decide))
  have b : cnt 1 v = 5 := beq_iff_eq.mp (List.all_eq_true.mp h 1 (by decide))
  have c : cnt 2 v = 5 := beq_iff_eq.mp (List.all_eq_true.mp h 2 (by decide))
  have d : cnt 3 v = 5 := beq_iff_eq.mp (List.all_eq_true.mp h 3 (by decide))
  suffices orbit (exactSum B.list v) 0 1 2 3 = orbit (merged B (Window.cost B.panels) v) 0 1 2 3 by
    exact this ▸ (of_decide_eq_true lt : orbit (merged B (Window.cost B.panels) v) 0 1 2 3 ≤ price e)
  simp only [orbit,sym2,sym3,plus,s12,s23,s34]
  repeat first | rw [merged_eq B v _ _ _ _ (by assumption) (by assumption) (by assumption)] | rfl

theorem transfer {A B : Menu} (h : A.Perm B) (v : Row) :
    exactSum A v = exactSum B v := by
  funext i j k l
  exact Scores.perm h _

def isRoute (t : Nat × Nat × Nat × Charge) : Bool :=
  match t.2.2.2 with
  | .route .. => true
  | _ => false
def sorted (D : Menu) := D.filter isRoute ++ D.filter (!isRoute ·)
theorem sort_perm (D : Menu) : (sorted D).Perm D := List.filter_append_perm isRoute D

def testBundle (s : Data) (B : Bundle) :=
  checkWith s.n B (lookupPrice B.panels (matrix B.panels)) (capHint s)
theorem settle {s : Data} (B : Bundle) (same : B.list = sorted s.draws)
    (ok : ledger.all (testBundle s B) = true) : SmallOrders.RepairBound s := by
  have u := bundle_ok s.n B (capHint s) ok
  intro e he
  have g := u e he
  rw [same,transfer (sort_perm _)] at g
  exact g

def testBundle24 (B : Bundle) :=
  checkWith 24 B (lookupPrice B.panels (matrix B.panels)) (fun e => (Order24.bound e).2)
theorem settle24 (B : Bundle) (same : B.list = sorted Order24.draws)
    (ok : ledger.all (testBundle24 B) = true) : Order24.RepairBound := by
  have u := bundle_ok 24 B (fun e => (Order24.bound e).2) ok
  intro e he
  have g := u e he
  rw [same,transfer (sort_perm _)] at g
  exact g
end PropertyB41.RepairCalc
