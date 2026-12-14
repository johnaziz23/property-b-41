import PropertyB41.Window25
import PropertyB41.Inputs25
namespace PropertyB41.Engine
open Case28 Scores Window
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
theorem accepts25 : Ready plan25 := by unfold Ready; decide +kernel
theorem safe25 : Small plan25 := by unfold Small; decide +kernel
theorem sizes25 : (compilePlan 25 plan25).length = 336 ∧ panels25.length = 3 := by
  simp only [compilePlan,List.length_append,List.length_map]; decide +kernel

-- 38*39 is the common scale. Every ordered triple of free points and
-- eleven-element red set represents (11!)² full permutations.
def factor25 : Nat := 1482 * 39916800 * 39916800
def supplement : Score Row := allScores (List.range 25) (event panels25)
def combined25 : Tests := (factor25,supplement) :: compilePlan 25 plan25

theorem sound25 : SoundAt 25 combined25 := by
  intro H h bad t m
  rcases List.mem_cons.mp m with rfl | m
  · exact all_ok H List.nodup_range _ (event_ok h bad panels25)
  · exact small_plan (by decide) (by decide) safe25 H h bad t m


private theorem distribute {α : Type} (f g h : Score α) (z : Int)
    (step : ∀ a b c d, f a b c d = z * h a b c d + g a b c d) (a b c d : α) :
    orbit f a b c d = orbit g a b c d + z * orbit h a b c d := by
  simp only [orbit,sym2,sym3,plus,s12,s23,s34,step,Int.mul_add]
  omega

theorem joined25 (a b c d : Row) :
    orbit (weighted combined25) a b c d =
    orbit (weighted (compilePlan 25 plan25)) a b c d +
    (factor25 : Int) * orbit supplement a b c d := by
  have step (r s t u : Row) :
      weighted combined25 r s t u = (factor25 : Int) * supplement r s t u +
      weighted (compilePlan 25 plan25) r s t u := by rw [combined25,weighted,cons,weighted]
  exact distribute _ _ _ _ step a b c d

private theorem null_sample (v : Row) : sample v (fun _ _ => 0) = 0 := by
  simp [sample,draw,pick]

theorem ghost : ZeroOnClones supplement := by
  intro a b c d nd
  simp only [supplement,allScores,Window.event,guarded,ite_eq_right nd,null_sample]

def truePanel (v : Entry) : Int :=
  (factor25 : Int) * orbit (raw panels25 (unpack (runs (trim 25 v.1)))) 0 1 2 3

-- The comparison is one-sided. An upper enclosure is enough.
theorem combine (lt : ∀ v ∈ ledger, value 25 plan25 v + truePanel v < 0) :
    ∀ H, Normal 25 H → Colourable H := by
  apply exclude sound25
  have hi : 25 ≤ 28 := by decide
  have lo : 21 ≤ 25 := by decide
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
    have outside : ∀ x, 25 ≤ x → retag r [d,c,b,a] x = 0 := by
      intro q hq
      have off {s} (t : RowAt 25 s) : q ∉ s :=
        fun h' => Nat.not_lt_of_ge hq (List.mem_range.mp (t.2.2.2 h'))
      have blank : place q [d,c,b,a] = 0 := by
        simp [place,off ha,off hb,off hc,off hd]
      rw [retag,blank]
      exact beq_iff_eq.mp (List.all_eq_true.mp ren_zero r hr)
    have enough : 7 ≤ v.1[0]?.getD 0 := of_decide_eq_true (List.all_eq_true.mp spare v m)
    have t := trimmed hi outside v.1 (by omega) (build_frame _ h _ _ (of_decide_eq_true route.1) eq)
    have sr := orbit_related (agree accepts25 t) x y z w nd
    have sw := orbit_related (Window.transfer t panels25) x y z w nd
    have reg : orbit (weighted (compilePlan 25 plan25)) a b c d = value 25 plan25 v :=
      sr.trans (unchanged (score 25 plan25 (runs (trim 25 v.1))) (i,j,k,l) order)
    have win : (factor25 : Int) * orbit supplement a b c d = truePanel v :=
      congrArg (fun (q : Int) => (factor25 : Int)*q)
        (sw.trans (unchanged (raw panels25 (unpack (runs (trim 25 v.1)))) (i,j,k,l) order))
    have neg := lt v m
    rw [joined25,reg,win]
    exact ⟨Int.le_of_lt neg,fun _ => neg⟩
  · rw [joined25,orbit_zero (zero_plan 25 plan25) a b c d nd,orbit_zero ghost a b c d nd]
    simp [nd]
end PropertyB41.Engine
