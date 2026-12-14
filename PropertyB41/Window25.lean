import PropertyB41.Events25
namespace PropertyB41.Window
open Scores Case28 Engine
abbrev Prices := List (Nat × List Int)

def bits (f : Nat → Bool) : Row → Nat
  | [] => 0
  | x::w => (if f x then 1 else 0) + 2 * bits f w

def index (f : Nat → Bool) (w s : Row) := 8 * num s f + bits f w
def cost (prices : Prices) (x y : Nat) :=
  total prices fun t =>
    let a := t.2[x]?.getD 0
    let b := t.2[y]?.getD 0
    (t.1 : Int) * (a * a + 39 * a * b)

def event (prices : Prices) (w s : Row) : Score Row :=
  guarded fun a b c d =>
    cost prices (index a.contains w s) (index b.contains w s) *
      path (fun e => error e w s) (fun e f => cross e f w s) a b c d

private theorem quad_eq {H : Rows} {f g : Score Row}
    (eq : ∀ a ∈ H, ∀ b ∈ H, ∀ c ∈ H, ∀ d ∈ H, f a b c d = g a b c d) :
    quad H f = quad H g := by
  apply Scores.congr; intro a ha
  apply Scores.congr; intro b hb
  apply Scores.congr; intro c hc
  apply Scores.congr; intro d hd
  exact eq a ha b hb c hc d hd

theorem event_ok {n : Nat} {H : Rows} (h : Normal n H) (bad : ¬Colourable H)
    (prices : Prices) (w s : Row) (legal : Legal w s) :
    0 ≤ quad H (event prices w s) := by
  classical
  let π := order H legal
  let qs : Tests := prices.map fun t =>
    (t.1,π.score fun a => t.2[index a.contains w s]?.getD 0)
  have proof : 0 ≤ quad H (weighted qs) := by
    apply weighted_ok
    intro t ht
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp ht
    exact π.score_ok h.size h.distinct h.uniform bad _
  suffices quad H (event prices w s) = quad H (weighted qs) by rw [this]; exact proof
  apply quad_eq; intro a ha b hb c hc d hd
  have A := h.uniform a ha
  have B := h.uniform b hb
  have C := h.uniform c hc
  have D := h.uniform d hd
  simp only [event,weighted,qs,tsum_map,Order.score,guarded,π]
  by_cases nd : [a,b,c,d].Nodup
  · simp only [ite_eq_left nd,cost,← scaleR,path,incident,
      error_eq (H:=H) legal A.1,error_eq (H:=H) legal B.1,error_eq (H:=H) legal C.1,
      cross_eq (H:=H) legal A.1 A.2 B.2,cross_eq (H:=H) legal B.1 B.2 A.2,
      cross_eq (H:=H) legal A.1 A.2 C.2,cross_eq (H:=H) legal C.1 C.2 A.2,
      cross_eq (H:=H) legal B.1 B.2 C.2,cross_eq (H:=H) legal C.1 C.2 B.2,
      cross_eq (H:=H) legal C.1 C.2 D.2,Int.mul_assoc]
  · simp [nd]

def body (prices : Prices) (i j k l : Nat) (w s : Row) : Int :=
  cost prices (index (has i) w s) (index (has j) w s) *
    path (fun t => if cnt t s = 5 ∨ cnt t (w ++ s) = 0 then 1 else 0)
      (fun t u => if pivotB (has t) (has u) (cnt t s) (cnt u s) w then 1 else 0)
      i j k l

def raw (prices : Prices) (v : Row) : Score Nat :=
  fun i j k l => sample v (body prices i j k l)

theorem body_sym (prices : Prices) (i j k l : Nat) : Respect (body prices i j k l) := by
  intro w s r e
  simp only [body,index,cnt,path,incident,num_perm e,num_perm (e.append_left w)]
  rfl

private theorem bits_map {a : Row} {i : Nat} {p : Nat → Nat} (A : Axis p a i) (w : Row) :
    bits (has i) (w.map p) = bits a.contains w := by
  induction w <;> simp_all [bits,A.read]

private theorem pivot_map {a b : Row} {i j : Nat} {p : Nat → Nat}
    (A : Axis p a i) (B : Axis p b j) (w : Row) (x y : Nat) :
    pivotB (has i) (has j) x y (w.map p) = pivotB a.contains b.contains x y w := by
  induction w generalizing x y <;> simp_all [pivotB,A.read,B.read]

theorem matches_event {a b c d : Row} {i j k l : Nat} {p : Nat → Nat}
    (A : Axis p a i) (B : Axis p b j) (C : Axis p c k) (D : Axis p d l)
    (nd : [a,b,c,d].Nodup) (prices : Prices) {w s : Row} (h : Legal w s) :
    body prices i j k l (w.map p) (s.map p) = event prices w s a b c d := by
  have ds := (List.nodup_append.mp h).2.1
  simp only [body,event,guarded,ite_eq_left nd,path,incident,cross,error,← List.map_append,
    tag_cnt A s ds,tag_cnt B s ds,tag_cnt C s ds,tag_cnt D s ds,
    tag_cnt A _ h,tag_cnt B _ h,tag_cnt C _ h,
    pivot_map A B,pivot_map B A,pivot_map A C,pivot_map C A,pivot_map B C,pivot_map C B,
    pivot_map C D,index,bits_map A,bits_map B,num_map,A.read,B.read]

theorem transfer {n u p} (t : Live n u p) (prices : Prices) :
    Related p (allScores (List.range n) (event prices)) (raw prices (unpack u)) := by
  intro a b c d i j k l A B C D nd
  rw [raw,← sample_perm t.frame _ (body_sym _ _ _ _ _),sample_map _ _ _ (body_sym _ _ _ _ _)]
  exact (sample_congr List.nodup_range (fun _ _ h => matches_event A B C D nd prices h)).symm

end PropertyB41.Window
