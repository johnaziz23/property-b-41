import PropertyB41.PruneWindow
import PropertyB41.SmallLedger
import PropertyB41.Balance24

namespace PropertyB41.RepairCalc
open Case28 Engine Scores SmallOrders
abbrev Menu := List (Nat × Nat × Nat × Order24.Charge)
def exactSum (D : Menu) (v : Row) : Score Nat := fun i j k l =>
  total D fun t => (t.1 : Int) * Order24.readDraw v t.2.1 t.2.2.1 t.2.2.2 i j k l
def quickSum (D : Menu) (v : Row) : Score Nat := fun i j k l =>
  total D fun t => (t.1 : Int) * compute v t.2.1 t.2.2.1 t.2.2.2 i j k l

def passes (n : Nat) (D : Menu) (price : Entry → Int) (e : Entry) :=
  let v := tags n e
  [0,1,2,3].all (fun i => cnt i v == 5) &&
    decide (orbit (quickSum D v) 0 1 2 3 ≤ price e)

theorem under (n : Nat) (D : Menu) (price : Entry → Int) (e : Entry)
    (h : passes n D price e = true) :
    orbit (exactSum D (tags n e)) 0 1 2 3 ≤ price e := by
  let v := tags n e
  obtain ⟨h,lt⟩ := Bool.and_eq_true _ _ |>.mp h
  have a : cnt 0 v = 5 := beq_iff_eq.mp (List.all_eq_true.mp h 0 (by decide))
  have b : cnt 1 v = 5 := beq_iff_eq.mp (List.all_eq_true.mp h 1 (by decide))
  have c : cnt 2 v = 5 := beq_iff_eq.mp (List.all_eq_true.mp h 2 (by decide))
  have d : cnt 3 v = 5 := beq_iff_eq.mp (List.all_eq_true.mp h 3 (by decide))
  have q (i j k l : Nat) (x : cnt i v = 5) (y : cnt j v = 5) (z : cnt k v = 5) :
      exactSum D v i j k l = quickSum D v i j k l := by
    apply Scores.congr; intro t _
    rw [compute_eq _ _ _ _ _ _ _ _ x y z]
  suffices orbit (exactSum D v) 0 1 2 3 = orbit (quickSum D v) 0 1 2 3 by
    exact this ▸ (of_decide_eq_true lt : orbit (quickSum D v) 0 1 2 3 ≤ price e)
  simp only [orbit,sym2,sym3,plus,s12,s23,s34]
  repeat first | rw [q _ _ _ _ (by assumption) (by assumption) (by assumption)] | rfl

def test (s : Data) := passes s.n s.draws (capHint s)
theorem valid {s : Data} (h : ledger.all (test s) = true) : RepairBound s :=
  fun e he => under s.n s.draws (capHint s) e (List.all_eq_true.mp h e he)

def test24 := passes 24 Order24.draws (fun e => (Order24.bound e).2)
theorem valid24 (h : ledger.all test24 = true) : Order24.RepairBound :=
  fun e he => under 24 Order24.draws _ e (List.all_eq_true.mp h e he)
end PropertyB41.RepairCalc
