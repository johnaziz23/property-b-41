import PropertyB41.SmallBank
namespace PropertyB41.SmallOrders
open Case28 Engine Scores Window
open Order24 (sampleN readDraw readPoint readGuest extend event24)
set_option maxHeartbeats 2000000

def repairs (s : Data) (v : Row) : Score Nat := fun i j k l =>
  total s.draws fun t => (t.1 : Int) * readDraw v t.2.1 t.2.2.1 t.2.2.2 i j k l

def evaluate (s : Data) (u : Runs) : Score Nat := fun i j k l =>
  score s.n s.plan u i j k l + ((1482 : Nat) : Int) *
    (deg s (unpack u) i j k l + repairs s (unpack u) i j k l)

private theorem append_w (x y : Tests) (a b c d : Row) :
    weighted (x ++ y) a b c d = weighted x a b c d + weighted y a b c d := by
  simp only [weighted,total,List.map_append,List.sum_append]
private theorem extend_w (n : Nat) (x : Tests) (a b c d : Row) :
    weighted (extend n x) a b c d = (n : Int) * weighted x a b c d := by
  simp only [weighted,extend,tsum_map,Int.natCast_mul,Int.mul_assoc,scale]


theorem agreement (s : Data) (ok : Allowed s) {u p} (t : Live s.n u p) :
    Related p (weighted (certificate s)) (evaluate s u) := by
  intro a b c d i j k l A B C D nd
  simp only [certificate,append_w,extend_w,agree ok.ready t A B C D nd,evaluate]
  rw [degreeTests,append_w]
  simp only [weighted,tsum_map,point_agrees t _ _ A B C D nd,guest_agrees t _ _ A B C D nd,
    deg,repairs,repairTests,draw_agrees t _ _ _ A B C D nd]

private theorem empty_sample (k r : Nat) (v : Row) :
    sampleN r k v (fun _ _ => 0) = 0 := by
  induction k generalizing v with
  | zero => simp [sampleN,pick]
  | succ k ih => simp [sampleN,draw,ih]

theorem clone (s : Data) : ZeroOnClones (weighted (certificate s)) := by
  intro a b c d nd
  simp only [certificate,append_w,extend_w,zero_plan s.n s.plan a b c d nd]
  rw [degreeTests,append_w]
  simp only [repairTests,pointScore,guestScore,
    drawScore,event24,weighted,tsum_map,guarded,ite_eq_right nd,empty_sample,
    Int.mul_zero,zero,Int.add_zero]


def repairValue (s : Data) (e : Entry) := orbit (repairs s (tags s.n e)) 0 1 2 3
def RepairBound (s : Data) := ∀ e ∈ ledger, repairValue s e ≤ capHint s e
def entryValue (s : Data) (v : Entry) := orbit (evaluate s (runs (trim s.n v.1))) 0 1 2 3

private theorem distribute (f g h : Score Nat) :
    orbit (fun i j k l => f i j k l + ((1482 : Nat) : Int)*(g i j k l + h i j k l)) 0 1 2 3 =
    orbit f 0 1 2 3 + 1482 * (orbit g 0 1 2 3 + orbit h 0 1 2 3) := by
  simp only [orbit,sym3,sym2,plus,s12,s23,s34,Int.mul_add]
  omega

theorem close_ledger (s : Data) (ok : Allowed s)
    (stat : ledger.all (baseTest s) = true) (mov : RepairBound s) :
    ∀ H, Normal s.n H → Colourable H := by
  have lt (e : Entry) (m : e ∈ ledger) : entryValue s e < 0 := by
    have u : combined s e < 0 := of_decide_eq_true (List.all_eq_true.mp stat e m)
    have v := mov e m
    have eq : entryValue s e = value s.n s.plan e + 1482 *
        (orbit (deg s (tags s.n e)) 0 1 2 3 + repairValue s e) :=
      distribute (score s.n s.plan (runs (trim s.n e.1))) (deg s (tags s.n e)) (repairs s (tags s.n e))
    unfold combined at u
    omega
  apply exclude (sound s ok)
  have hi : s.n ≤ 28 := Nat.le_trans ok.hi (by decide)
  have lo := ok.lo
  intro a b c d ha hb hc hd
  by_cases nd : [a,b,c,d].Nodup
  · have A := extend_row hi ha
    have B := extend_row hi hb
    have C := extend_row hi hc
    have D := extend_row hi hd
    obtain ⟨v,m,r,hr,eq⟩ := represented A B C D nd
    have route := List.all_eq_true.mp routing r hr
    simp only [Bool.and_eq_true] at route
    obtain ⟨⟨i,j,k,l⟩,order,bits⟩ := List.any_eq_true.mp route.2
    obtain ⟨x,y,z,w⟩ := decode a b c d r A B C D i j k l bits
    have h : ∀ s ∈ [d,c,b,a], RowAt 28 s := by
      intro s hs
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl|rfl|rfl|rfl <;> assumption
    have outside : ∀ x, s.n ≤ x → retag r [d,c,b,a] x = 0 := by
      intro q hq
      have off {row} (t : RowAt s.n row) : q ∉ row :=
        fun h' => Nat.not_lt_of_ge hq (List.mem_range.mp (t.2.2.2 h'))
      have blank : place q [d,c,b,a] = 0 := by
        simp [place,off ha,off hb,off hc,off hd]
      rw [retag,blank]
      exact beq_iff_eq.mp (List.all_eq_true.mp ren_zero r hr)
    have enough : 7 ≤ v.1[0]?.getD 0 := of_decide_eq_true (List.all_eq_true.mp spare v m)
    have t := trimmed hi outside v.1 (by omega) (build_frame _ h _ _ (of_decide_eq_true route.1) eq)
    have sem := orbit_related (agreement s ok t) x y z w nd
    have val : orbit (weighted (certificate s)) a b c d = entryValue s v :=
      sem.trans (unchanged _ _ order)
    have good := lt v m
    rw [← val] at good
    exact ⟨Int.le_of_lt good,fun _ => good⟩
  · exact ⟨Int.le_of_eq (orbit_zero (clone s) a b c d nd),fun h => (nd h).elim⟩

end PropertyB41.SmallOrders
