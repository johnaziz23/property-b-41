import PropertyB41.SmallData
namespace PropertyB41.SmallOrders
open Case28 Scores Surplus Engine Window
open Order24 (six readSix readZ readGuest readPoint Charge charge event24 sampleN readDraw
  body body_sym sample_perm sample_map sample_congr code ix signature readCode readIx readCharge accept)
variable {n : Nat}
theorem six_ok {H} (lo : 22 ≤ n) (h : Normal n H) {x} (hx : x ∈ List.range n) :
    Valid H (six x) := by
  have d := degree_floor List.nodup_range h.uniform (h.covered (by omega)) hx
  rw [List.length_range] at d
  change 6 ≤ total H (bit x)
  rw [degree_count]; omega

def atPoint (n : Nat) (key : Row) (i : Nat) (a b c : Row) :=
  if tripleKey a b c = key then
    ((List.range n).filter (region n a b c i)).map six
  else []

def atGuest (n : Nat) (e : Nat) (z : List Int) (a : Row) :=
  ((List.range n).filter fun x => count a [x] == e).map
    fun x => (six x, lookup 1 e 4 z a [x])

def pointScore (n : Nat) (key : Row) (i : Nat) : Score Row :=
  guarded fun a b c d => total (atPoint n key i a b c) fun t => last t a b c d
def guestScore (n : Nat) (e : Nat) (z : List Int) : Score Row :=
  guarded fun a b c d => total (atGuest n e z a) fun q => rooted q.1 q.2 a b c d

theorem point_ok {H} (lo : 22 ≤ n) (h : Normal n H) (key : Row) (i : Nat) :
    0 ≤ quad H (pointScore n key i) := by
  apply triple_ok H h.distinct h.size
  intro a b c t m
  unfold atPoint at m
  split at m
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
    exact six_ok lo h (List.mem_filter.mp hx).1
  · simp at m

theorem guest_ok {H} (lo : 22 ≤ n) (h : Normal n H) (e : Nat) (z : List Int) :
    0 ≤ quad H (guestScore n e z) := by
  apply rooted_ok H h.distinct h.size
  intro a t m
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
  exact six_ok lo h (List.mem_filter.mp hx).1

private theorem weighted_path {H : Rows} (π : Order H) (h : Normal n H)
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

theorem event_ok {H} (h : Normal n H) (bad : ¬ Colourable H)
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

def drawScore (n : Nat) (h r : Nat) (q : Charge) : Score Row :=
  fun a b c d => sampleN r h (List.range n) fun w s => event24 q w s a b c d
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

theorem draw_ok {H} (h : Normal n H) (bad : ¬ Colourable H) (k r : Nat) (q : Charge) :
    0 ≤ quad H (drawScore n k r q) :=
  sampled k r _ List.nodup_range (event24 q) (fun _ _ leg _ => event_ok h bad q leg)
variable {u : Runs} {p : Nat → Nat} {a b c d : Row} {i j k l : Nat}

theorem point_agrees (t : Live n u p) (key : Row) (r : Nat) :
    Related p (pointScore n key r) (readPoint (unpack u) key r) := by
  intro a b c d i j k l A B C D nd
  rw [pointScore,guarded,ite_eq_left nd,readPoint,live_sig t A B C,atPoint]
  split
  · rw [tsum_map,tsum_filter,← perm t.frame,tsum_map]
    apply Scores.congr; intro x hx
    simp [region,active,belongs,List.mem_range.mp hx,idx_eq A B C,last,
      readSix,six,bit,A.read,B.read,C.read,D.read]
  · simp

theorem readZ_eq (t : Live n u p) (A : Axis p a i) (B : Axis p b j)
    (e : Nat) (z : List Int) (x : Nat) :
    readZ e z (unpack u) i (p x) j = lookup 1 e 4 z a [x] b := by
  have eq : count (meet a [x]) b = count (meet a b) [x] := by
    simp [count,meet,List.filter_filter,Bool.and_comm]
  rw [readZ,live_joint t A B,show [p x] = [x].map p from rfl,
    tag_cnt B _ (by simp),tag_joint A B _ (by simp),lookup,occ,eq,B.valid.1,
    count_swap B.valid.2.1 (show [x].Nodup by simp)]

theorem guest_agrees (t : Live n u p) (e : Nat) (z : List Int) :
    Related p (guestScore n e z) (readGuest (unpack u) e z) := by
  intro a b c d i j k l A B C D nd
  rw [guestScore,guarded,ite_eq_left nd,atGuest,tsum_map,tsum_filter,readGuest]
  rw [← perm t.frame (fun x => if cnt i [x] == e then
    rooted (readSix x) (readZ e z (unpack u) i x) i j k l else 0),tsum_map]
  apply Scores.congr; intro x _
  have e' : cnt i [p x] = count a [x] := tag_cnt A [x] (by simp)
  simp only [e',rooted,sq,readZ_eq t A B,readZ_eq t A C]
  simp [last,readSix,six,bit,A.read,B.read,C.read,D.read]

private theorem bits_map {a : Row} {i : Nat} {p : Nat → Nat} (A : Axis p a i) (w : Row) :
    bits (has i) (w.map p) = bits a.contains w := by
  induction w <;> simp_all [bits,A.read]

private theorem pivot_map {a b : Row} {i j : Nat} {p : Nat → Nat}
    (A : Axis p a i) (B : Axis p b j) (w : Row) (x y : Nat) :
    pivotB (has i) (has j) x y (w.map p) = pivotB a.contains b.contains x y w := by
  induction w generalizing x y <;> simp_all [pivotB,A.read,B.read]

theorem reading (t : Live n u p) (A : Axis p a i) (B : Axis p b j)
    (w s : Row) (q : Charge) :
    readCharge (unpack u) i j (w.map p) (s.map p) q = charge w s a b q := by
  have e : ∀ x, readCode i j (p x) = code a b x := by
    intro x; simp [readCode,code,A.read,B.read]
  cases q <;> simp only [readCharge,charge,accept,signature,readIx,ix,cnt,num_map,
    A.read,B.read,bits_map A,bits_map B,live_joint t A B,e,List.map_map,Function.comp_def] <;> rfl

theorem tag_event (t : Live n u p) (A : Axis p a i) (B : Axis p b j)
    (C : Axis p c k) (D : Axis p d l) (nd : [a,b,c,d].Nodup)
    (q : Charge) {w s : Row} (h : Legal w s) :
    Order24.body (unpack u) q i j k l (w.map p) (s.map p) = event24 q w s a b c d := by
  have ds := (List.nodup_append.mp h).2.1
  simp only [Order24.body,event24,guarded,ite_eq_left nd,reading t A B,path,incident,cross,error,
    ← List.map_append,tag_cnt A s ds,tag_cnt B s ds,tag_cnt C s ds,tag_cnt D s ds,
    tag_cnt A _ h,tag_cnt B _ h,tag_cnt C _ h,
    pivot_map A B,pivot_map B A,pivot_map A C,pivot_map C A,pivot_map B C,pivot_map C B,
    pivot_map C D]

theorem draw_agrees (t : Live n u p) (h r : Nat) (q : Charge) :
    Related p (drawScore n h r q) (readDraw (unpack u) h r q) := by
  intro a b c d i j k l A B C D nd
  rw [readDraw,← Order24.sample_perm t.frame _ _ _ (Order24.body_sym _ _ _ _ _ _),
    Order24.sample_map _ _ _ _ _ (Order24.body_sym _ _ _ _ _ _)]
  exact (Order24.sample_congr List.nodup_range h r (fun _ _ leg _ => tag_event t A B C D nd q leg)).symm
end PropertyB41.SmallOrders
