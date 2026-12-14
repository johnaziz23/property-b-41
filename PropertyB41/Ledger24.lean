import PropertyB41.Read24
namespace PropertyB41.Order24
open Case28 Engine Scores Window
set_option maxHeartbeats 2000000

def degreeSum (v : Row) : Score Nat := fun i j k l =>
  total points (fun t => (t.1 : Int) * readPoint v t.2.1 t.2.2 i j k l) +
  total guests (fun t => (t.1 : Int) * readGuest v t.2.1 t.2.2 i j k l)
def repairSum (v : Row) : Score Nat := fun i j k l =>
  total draws fun t => (t.1 : Int) * readDraw v t.2.1 t.2.2.1 t.2.2.2 i j k l

def evaluate (u : Runs) : Score Nat := fun i j k l =>
  let v := unpack u
  (Tensor.multiplier : Int) * score 24 basePlan u i j k l +
    ((1482 : Nat) : Int) * Tensor.subtotal v i j k l +
    ((1482*Tensor.multiplier : Nat) : Int) * (degreeSum v i j k l + repairSum v i j k l)

private theorem append_w (x y : Tests) (a b c d : Row) :
    weighted (x ++ y) a b c d = weighted x a b c d + weighted y a b c d := by
  simp only [weighted,total,List.map_append,List.sum_append]
private theorem extend_w (n : Nat) (x : Tests) (a b c d : Row) :
    weighted (extend n x) a b c d = (n : Int) * weighted x a b c d := by
  simp only [weighted,extend,tsum_map,Int.natCast_mul,Int.mul_assoc,scale]

theorem agreement {u p} (t : Live 24 u p) :
    Related p (weighted certificate) (evaluate u) := by
  intro a b c d i j k l A B C D nd
  simp only [certificate,append_w,extend_w,agree usable.1 t A B C D nd,
    Tensor.agree24 t A B C D nd,evaluate]
  rw [degreeTests,append_w]
  simp only [weighted,tsum_map,point_agrees t _ _ A B C D nd,guest_agrees t _ _ A B C D nd,
    degreeSum,repairSum,repairTests,draw_agrees t _ _ _ A B C D nd]

private theorem empty_sample (k r : Nat) (v : Row) :
    sampleN r k v (fun _ _ => 0) = 0 := by
  induction k generalizing v with
  | zero => simp [sampleN,pick]
  | succ k ih => simp [sampleN,draw,ih]

theorem clone : ZeroOnClones (weighted certificate) := by
  intro a b c d nd
  simp only [certificate,append_w,extend_w,zero_plan 24 basePlan a b c d nd]
  rw [degreeTests,append_w]
  simp only [Tensor.tests24,Tensor.meaning,repairTests,pointScore,guestScore,
    drawScore,event24,weighted,tsum_map,guarded,ite_eq_right nd,empty_sample,
    Int.mul_zero,zero,Int.add_zero]

-- Mathematical specification. Do not run the uncompressed repair sum by brute force.
def entryValue (v : Entry) := orbit (evaluate (runs (trim 24 v.1))) 0 1 2 3

theorem close_ledger (lt : ∀ v ∈ ledger, entryValue v < 0) :
    ∀ H, Normal 24 H → Colourable H := by
  apply reduce24
  have hi : 24 ≤ 28 := by decide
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
    have outside : ∀ x, 24 ≤ x → retag r [d,c,b,a] x = 0 := by
      intro q hq
      have off {s} (t : RowAt 24 s) : q ∉ s :=
        fun h' => Nat.not_lt_of_ge hq (List.mem_range.mp (t.2.2.2 h'))
      have blank : place q [d,c,b,a] = 0 := by
        simp [place,off ha,off hb,off hc,off hd]
      rw [retag,blank]
      exact beq_iff_eq.mp (List.all_eq_true.mp ren_zero r hr)
    have enough : 7 ≤ v.1[0]?.getD 0 := of_decide_eq_true (List.all_eq_true.mp spare v m)
    have t := trimmed hi outside v.1 (by omega) (build_frame _ h _ _ (of_decide_eq_true route.1) eq)
    have sem := orbit_related (agreement t) x y z w nd
    have val : orbit (weighted certificate) a b c d = entryValue v :=
      sem.trans (unchanged _ _ order)
    have good := lt v m
    rw [← val] at good
    exact ⟨Int.le_of_lt good,fun _ => good⟩
  · exact ⟨Int.le_of_eq (orbit_zero clone a b c d nd),fun h => (nd h).elim⟩

end PropertyB41.Order24
