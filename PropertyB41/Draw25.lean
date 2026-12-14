import PropertyB41.Safe25
namespace PropertyB41.Window
open Scores Case28

-- Ordered draws without replacement; equal tags denote distinct points.
def draw (v : Row) (f : Nat → Row → Int) :=
  total v fun x => f x (v.erase x)

def sample (v : Row) (f : Row → Row → Int) :=
  draw v fun x v => draw v fun y v => draw v fun z v =>
    pick v 11 (f [x,y,z])

def Respect (f : Row → Row → Int) := ∀ w, Sym (f w)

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

theorem sample_perm {v v' : Row} (h : v.Perm v') (f : Row → Row → Int)
    (hf : Respect f) : sample v f = sample v' f := by
  apply draw_perm h; intro x _ _ h₁
  apply draw_perm h₁; intro y _ _ h₂
  apply draw_perm h₂; intro z _ _ h₃
  exact pick_perm h₃ _ _ (hf _)

theorem sample_map (v : Row) (p : Nat → Nat) (f : Row → Row → Int)
    (hf : Respect f) :
    sample (v.map p) f = sample v (fun w s => f (w.map p) (s.map p)) := by
  unfold sample
  rw [draw_map]
  · apply congrArg (draw v); funext x r
    rw [draw_map]
    · apply congrArg (draw r); funext y t
      rw [draw_map]
      · apply congrArg (draw t); funext z u; rw [pick_map]; rfl
      · intro z _ _ h; exact pick_perm h _ _ (hf _)
    · intro y _ _ h; apply draw_perm h
      intro z _ _ h'; exact pick_perm h' _ _ (hf _)
  · intro x _ _ h; apply draw_perm h
    intro y _ _ h'; apply draw_perm h'
    intro z _ _ h''; exact pick_perm h'' _ _ (hf _)

def Legal (w s : Row) := (w ++ s).Nodup

theorem sample_congr {v : Row} (h : v.Nodup) {f g : Row → Row → Int}
    (eq : ∀ w s, Legal w s → f w s = g w s) :
    sample v f = sample v g := by
  unfold sample draw
  apply Scores.congr; intro x hx
  apply Scores.congr; intro y hy
  apply Scores.congr; intro z hz
  apply pick_congr; intro s sub _
  apply eq
  have nd := h.perm ((List.perm_cons_erase hx).trans
    (((List.perm_cons_erase hy).trans ((List.perm_cons_erase hz).cons y)).cons x))
  exact nd.sublist (((sub.cons_cons z).cons_cons y).cons_cons x)

def allScores (v : Row) (f : Row → Row → Score Row) : Score Row :=
  fun a b c d => sample v (fun w s => f w s a b c d)

private theorem sum_ok {α : Type} (H : Rows) (L : List α) (f : α → Score Row)
    (ok : ∀ x ∈ L, 0 ≤ quad H (f x)) :
    0 ≤ quad H (fun a b c d => total L fun x => f x a b c d) := by
  induction L with
  | nil => simp [quad]
  | cons x L ih =>
    simp only [cons]
    exact (qadd H (f x) (fun a b c d => total L fun y => f y a b c d)).symm ▸
      Int.add_nonneg (ok x (by simp)) (ih (fun y m => ok y (by simp [m])))

theorem all_ok (H : Rows) {v : Row} (h : v.Nodup) (f : Row → Row → Score Row)
    (ok : ∀ w s, Legal w s → 0 ≤ quad H (f w s)) :
    0 ≤ quad H (allScores v f) := by
  unfold allScores sample draw pick
  apply sum_ok; intro x hx
  apply sum_ok; intro y hy
  apply sum_ok; intro z hz
  apply sum_ok; intro s hs
  by_cases e : s.length = 11
  · simp only [e,ite_true]; apply ok
    have nd := h.perm ((List.perm_cons_erase hx).trans
      (((List.perm_cons_erase hy).trans ((List.perm_cons_erase hz).cons y)).cons x))
    exact nd.sublist ((((subset_sub hs).cons_cons z).cons_cons y).cons_cons x)
  · simp [e,quad]

end PropertyB41.Window
