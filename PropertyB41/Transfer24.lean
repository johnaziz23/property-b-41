import PropertyB41.Tests24
namespace PropertyB41.Order24
open Case28 Scores Surplus Engine Window

private theorem draw_perm {v v' : Row} (h : v.Perm v') (f : Nat → Row → Int)
    (hf : ∀ x, Sym (f x)) : draw v f = draw v' f := by
  unfold draw
  rw [perm h]
  exact Scores.congr _ _ fun x _ => hf x (h.erase x)

private theorem draw_map (v : Row) (p : Nat → Nat) (f : Nat → Row → Int)
    (hf : ∀ x, Sym (f x)) :
    draw (v.map p) f = draw v (fun x r => f (p x) (r.map p)) := by
  rw [draw,tsum_map,draw]
  apply Scores.congr; intro x m
  apply hf
  exact (List.perm_cons_erase (List.mem_map_of_mem m)).symm.trans
    ((List.perm_cons_erase m).map p) |>.cons_inv

theorem sample_perm {v v' : Row} (hv : v.Perm v') (k r : Nat) (f : Row → Row → Int)
    (hf : Respect f) : sampleN r k v f = sampleN r k v' f := by
  induction k generalizing v v' f with
  | zero => exact pick_perm hv _ _ (hf [])
  | succ k ih =>
    simp only [sampleN]
    apply draw_perm hv
    intro x _ _ h
    exact ih h _ (fun w => hf (x::w))

theorem sample_map (v : Row) (p : Nat → Nat) (k r : Nat) (f : Row → Row → Int)
    (hf : Respect f) :
    sampleN r k (v.map p) f = sampleN r k v (fun w s => f (w.map p) (s.map p)) := by
  induction k generalizing v f with
  | zero => simp only [sampleN,pick_map,List.map_nil]
  | succ k ih =>
    simp only [sampleN]
    rw [draw_map]
    · apply congrArg (draw v); funext x u
      exact ih u _ (fun w => hf (p x::w))
    · intro x _ _ h; exact sample_perm h _ _ _ (fun w => hf (x::w))

theorem sample_congr {v : Row} (hv : v.Nodup) (k r : Nat) {f g : Row → Row → Int}
    (eq : ∀ w s, Legal w s → w ++ s ⊆ v → f w s = g w s) :
    sampleN r k v f = sampleN r k v g := by
  induction k generalizing v f g with
  | zero =>
    simp only [sampleN]
    apply pick_congr; intro s sub _
    exact eq [] s (hv.sublist sub) sub.subset
  | succ k ih =>
    simp only [sampleN,draw]
    apply Scores.congr; intro x hx
    apply ih (hv.erase _)
    intro w s leg sub
    have nx : x ∉ w ++ s := fun h => (hv.mem_erase_iff.mp (sub h)).1 rfl
    apply eq
    · exact List.nodup_cons.mpr ⟨nx,leg⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|m
      · exact hx
      · exact List.mem_of_mem_erase (sub m)

def readCode (i j x : Nat) := (if has i x then 1 else 0) + (if has j x then 2 else 0)
def readIx (i : Nat) (w s : Row) := 16 * cnt i s + bits (has i) w
def readCharge (v : Row) (i j : Nat) (w s : Row) : Charge → Int
  | .panel z =>
      let x := z[readIx i w s]?.getD 0
      x*x + 39*x*(z[readIx j w s]?.getD 0)
  | .route t r m =>
      let cells := (List.range 4).map fun b => num s (fun x => readCode i j x == b)
      if joint i j v == t && cells == r && w.map (readCode i j) == m then 1 else 0

def body (v : Row) (q : Charge) (i j k l : Nat) (w s : Row) : Int :=
  readCharge v i j w s q *
    path (fun t => if cnt t s = 5 ∨ cnt t (w ++ s) = 0 then 1 else 0)
      (fun t u => if pivotB (has t) (has u) (cnt t s) (cnt u s) w then 1 else 0)
      i j k l

theorem body_sym (v : Row) (q : Charge) (i j k l : Nat) : Respect (body v q i j k l) := by
  intro w s r e
  cases q <;> simp only [body,readCharge,readIx,cnt,path,incident,num_perm e,num_perm (e.append_left w)] <;> rfl
private theorem bits_map {a : Row} {i : Nat} {p : Nat → Nat} (A : Axis p a i) (w : Row) :
    bits (has i) (w.map p) = bits a.contains w := by
  induction w <;> simp_all [bits,A.read]

private theorem pivot_map {a b : Row} {i j : Nat} {p : Nat → Nat}
    (A : Axis p a i) (B : Axis p b j) (w : Row) (x y : Nat) :
    pivotB (has i) (has j) x y (w.map p) = pivotB a.contains b.contains x y w := by
  induction w generalizing x y <;> simp_all [pivotB,A.read,B.read]

variable {u : Runs} {p : Nat → Nat} {a b c d : Row} {i j k l : Nat}
theorem reading (t : Live 24 u p) (A : Axis p a i) (B : Axis p b j)
    (w s : Row) (q : Charge) :
    readCharge (unpack u) i j (w.map p) (s.map p) q = charge w s a b q := by
  have e : ∀ x, readCode i j (p x) = code a b x := by
    intro x; simp [readCode,code,A.read,B.read]
  cases q <;> simp only [readCharge,charge,accept,signature,readIx,ix,cnt,num_map,
    A.read,B.read,bits_map A,bits_map B,live_joint t A B,e,List.map_map,Function.comp_def] <;> rfl

theorem tag_event (t : Live 24 u p) (A : Axis p a i) (B : Axis p b j)
    (C : Axis p c k) (D : Axis p d l) (nd : [a,b,c,d].Nodup)
    (q : Charge) {w s : Row} (h : Legal w s) :
    body (unpack u) q i j k l (w.map p) (s.map p) = event24 q w s a b c d := by
  have ds := (List.nodup_append.mp h).2.1
  simp only [body,event24,guarded,ite_eq_left nd,reading t A B,path,incident,cross,error,
    ← List.map_append,tag_cnt A s ds,tag_cnt B s ds,tag_cnt C s ds,tag_cnt D s ds,
    tag_cnt A _ h,tag_cnt B _ h,tag_cnt C _ h,
    pivot_map A B,pivot_map B A,pivot_map A C,pivot_map C A,pivot_map B C,pivot_map C B,
    pivot_map C D]

def readDraw (v : Row) (k r : Nat) (q : Charge) : Score Nat :=
  fun a b c d => sampleN r k v (body v q a b c d)

theorem draw_agrees (t : Live 24 u p) (h r : Nat) (q : Charge) :
    Related p (drawScore h r q) (readDraw (unpack u) h r q) := by
  intro a b c d i j k l A B C D nd
  rw [readDraw,← sample_perm t.frame _ _ _ (body_sym _ _ _ _ _ _),
    sample_map _ _ _ _ _ (body_sym _ _ _ _ _ _)]
  exact (sample_congr List.nodup_range h r (fun _ _ leg _ => tag_event t A B C D nd q leg)).symm
end PropertyB41.Order24
