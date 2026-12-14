import PropertyB41.Window25
import PropertyB41.Tensor24

namespace PropertyB41.Order24
open Case28 Scores Surplus Engine Window

-- At 24 the degree floor is six, not the seven used at orders 26–28.
def six (x : Nat) : Test Row := ⟨bit x, 6⟩
theorem six_ok {H} (h : Normal 24 H) {x} (hx : x ∈ List.range 24) :
    Valid H (six x) := by
  have d := degree_floor List.nodup_range h.uniform (h.covered (by decide)) hx
  rw [List.length_range] at d
  change 6 ≤ total H (bit x)
  rw [degree_count]; omega

def atPoint (key : Row) (i : Nat) (a b c : Row) :=
  if tripleKey a b c = key then
    ((List.range 24).filter (region 24 a b c i)).map six
  else []

def atGuest (e : Nat) (z : List Int) (a : Row) :=
  ((List.range 24).filter fun x => count a [x] == e).map
    fun x => (six x, lookup 1 e 4 z a [x])

def pointScore (key : Row) (i : Nat) : Score Row :=
  guarded fun a b c d => total (atPoint key i a b c) fun t => last t a b c d
def guestScore (e : Nat) (z : List Int) : Score Row :=
  guarded fun a b c d => total (atGuest e z a) fun q => rooted q.1 q.2 a b c d

theorem point_ok {H} (h : Normal 24 H) (key : Row) (i : Nat) :
    0 ≤ quad H (pointScore key i) := by
  apply triple_ok H h.distinct h.size
  intro a b c t m
  unfold atPoint at m
  split at m
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
    exact six_ok h (List.mem_filter.mp hx).1
  · simp at m

theorem guest_ok {H} (h : Normal 24 H) (e : Nat) (z : List Int) :
    0 ≤ quad H (guestScore e z) := by
  apply rooted_ok H h.distinct h.size
  intro a t m
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
  exact six_ok h (List.mem_filter.mp hx).1

-- A fixed legal list of switches supports a signed square (panel)
-- OR a nonnegative filter on two named rows (individual repair path).
inductive Charge
  | panel (z : List Int)
  | route (overlap : Nat) (red moves : Row)

def ix (a w s : Row) := 16 * num s a.contains + bits a.contains w
def code (a b : Row) (x : Nat) :=
  (if x ∈ a then 1 else 0) + (if x ∈ b then 2 else 0)
def signature (a b s : Row) :=
  (List.range 4).map fun j => num s (fun x => code a b x == j)
def accept (i : Nat) (r m w s a b : Row) :=
  count a b == i && signature a b s == r && w.map (code a b) == m

def charge (w s a b : Row) : Charge → Int
  | .panel z =>
      let v := z[ix a w s]?.getD 0
      v*v + 39*v*(z[ix b w s]?.getD 0)
  | .route i r m => if accept i r m w s a b then 1 else 0

def event24 (q : Charge) (w s : Row) : Score Row :=
  guarded fun a b c d => charge w s a b q *
    path (fun e => error e w s) (fun e f => cross e f w s) a b c d

private theorem weighted_path {H : Rows} (π : Order H) (h : Normal 24 H)
    (bad : ¬ Colourable H) (w s : Row) (q : Charge) :
    0 ≤ quad H (guarded fun a b c d => charge w s a b q * path π.U π.P a b c d) := by
  cases q with
  | panel z => exact π.score_ok h.size h.distinct h.uniform bad (fun a => z[ix a w s]?.getD 0)
  | route i r m =>
    rw [quad_guard h.distinct]
    unfold pairs
    apply nonneg; intro a ha
    apply nonneg; intro b hb
    simp only [scale]
    apply Int.mul_nonneg
    · simp only [charge]; split <;> decide
    · change 0 ≤ π.conditional a b
      rw [π.conditional_eq h.size ha hb]
      exact Int.mul_nonneg (by decide) (π.budget h.uniform bad)

theorem event_ok {H} (h : Normal 24 H) (bad : ¬ Colourable H)
    (q : Charge) {w s : Row} (ok : Legal w s) : 0 ≤ quad H (event24 q w s) := by
  let π := order H ok
  have eq : quad H (event24 q w s) =
      quad H (guarded fun a b c d => charge w s a b q * path π.U π.P a b c d) := by
    apply Scores.congr; intro a ha
    apply Scores.congr; intro b hb
    apply Scores.congr; intro c hc
    apply Scores.congr; intro d hd
    have A := h.uniform a ha
    have B := h.uniform b hb
    have C := h.uniform c hc
    have D := h.uniform d hd
    simp only [event24,guarded,π,path,incident,
      error_eq (H:=H) ok A.1,error_eq (H:=H) ok B.1,error_eq (H:=H) ok C.1,
      cross_eq (H:=H) ok A.1 A.2 B.2,cross_eq (H:=H) ok B.1 B.2 A.2,
      cross_eq (H:=H) ok A.1 A.2 C.2,cross_eq (H:=H) ok C.1 C.2 A.2,
      cross_eq (H:=H) ok B.1 B.2 C.2,cross_eq (H:=H) ok C.1 C.2 B.2,
      cross_eq (H:=H) ok C.1 C.2 D.2]
  rw [eq]
  exact weighted_path π h bad w s q

-- Sum over ordered distinct free points and an unordered set of red points.
-- The blue set is the complement. Reusable for any length of repair list.
def sampleN (r : Nat) : Nat → Row → (Row → Row → Int) → Int
  | 0, v, f => pick v r (f [])
  | k+1, v, f => draw v fun x u => sampleN r k u fun w s => f (x::w) s
def drawScore (h r : Nat) (q : Charge) : Score Row :=
  fun a b c d => sampleN r h (List.range 24) fun w s => event24 q w s a b c d
private theorem sum_ok {α : Type} (H : Rows) (L : List α) (f : α → Score Row)
    (ok : ∀ x ∈ L, 0 ≤ quad H (f x)) :
    0 ≤ quad H (fun a b c d => total L fun x => f x a b c d) := by
  induction L with
  | nil => simp [quad]
  | cons x L ih =>
    simp only [cons]
    exact (qadd H (f x) (fun a b c d => total L fun y => f y a b c d)).symm ▸
      Int.add_nonneg (ok x (by simp)) (ih (fun y m => ok y (by simp [m])))

private theorem sampled {H : Rows} (k r : Nat) (v : Row) (nd : v.Nodup)
    (f : Row → Row → Score Row)
    (ok : ∀ w s, Legal w s → w ++ s ⊆ v → 0 ≤ quad H (f w s)) :
    0 ≤ quad H (fun a b c d => sampleN r k v fun w s => f w s a b c d) := by
  induction k generalizing f v with
  | zero =>
    simp only [sampleN,pick]
    apply sum_ok; intro s m
    by_cases eq : s.length = r
    · simp only [eq,ite_true]
      have sub := subset_sub m
      exact ok [] s (nd.sublist sub) sub.subset
    · simp [eq,quad]
  | succ k ih =>
    simp only [sampleN,draw]
    apply sum_ok; intro x hx
    apply ih (v.erase x) (nd.erase _) (fun w s => f (x::w) s)
    intro w s leg sub
    have nx : x ∉ w ++ s := fun h => (nd.mem_erase_iff.mp (sub h)).1 rfl
    apply ok
    · exact List.nodup_cons.mpr ⟨nx,leg⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|m
      · exact hx
      · exact List.mem_of_mem_erase (sub m)

theorem draw_ok {H} (h : Normal 24 H) (bad : ¬ Colourable H) (k r : Nat) (q : Charge) :
    0 ≤ quad H (drawScore k r q) :=
  sampled k r _ List.nodup_range (event24 q) (fun _ _ leg _ => event_ok h bad q leg)
end PropertyB41.Order24
