import PropertyB41.Short28
namespace PropertyB41.Case28
open Scores

def pick (v : Row) (k : Nat) (f : Row → Int) :=
  total (subsets v) fun s => if s.length = k then f s else 0

theorem pick_cons (x : Nat) (v : Row) (k : Nat) (f : Row → Int) :
    pick (x::v) (k+1) f = pick v (k+1) f + pick v k (fun s => f (x::s)) := by
  simp [pick,subsets,total,List.map_append,List.sum_append,Function.comp_def]

theorem pick_zero (v : Row) (f : Row → Int) : pick v 0 f = f [] := by
  induction v with
  | nil => simp [pick,subsets]
  | cons x v ih =>
    unfold pick at *
    rw [subsets,← ih]
    have eq (a b : Rows) (g : Row → Int) :
        total (a++b) g = total a g + total b g := by simp [total]
    rw [eq,tsum_map]
    simp

theorem pick_nil (k : Nat) (f : Row → Int) : pick [] (k+1) f = 0 := by
  simp [pick,subsets]

theorem pick_congr (v : Row) (k : Nat) (f g : Row → Int)
    (h : ∀ s, s.Sublist v → s.length = k → f s = g s) : pick v k f = pick v k g := by
  induction v generalizing k f g with
  | nil => cases k with
    | zero => simp only [pick_zero]; exact h [] (.refl _) rfl
    | succ => simp only [pick_nil]
  | cons x v ih =>
    cases k with
    | zero => simp only [pick_zero]; exact h [] (List.nil_sublist _) rfl
    | succ k =>
      rw [pick_cons,pick_cons]
      congr 1
      · exact ih _ _ _ fun s m l => h s (m.cons x) l
      · exact ih _ _ _ fun s m l => h (x::s) (m.cons_cons x) (by simp [l])

theorem pick_map (v : Row) (k : Nat) (f : Row → Int) (p : Nat → Nat) :
    pick (v.map p) k f = pick v k (fun s => f (s.map p)) := by
  induction v generalizing k f with
  | nil => cases k <;> simp [pick_zero,pick_nil]
  | cons x v ih => cases k <;> simp only [List.map_cons,pick_cons,pick_zero,List.map_nil,ih]

def Sym (f : Row → Int) := ∀ {a b : Row}, a.Perm b → f a = f b

theorem pick_perm {v w : Row} (p : v.Perm w) (k : Nat) (f : Row → Int)
    (sym : Sym f) : pick v k f = pick w k f := by
  induction p generalizing k f with
  | nil => rfl
  | trans _ _ a b => exact (a k f sym).trans (b k f sym)
  | cons x _ ih =>
    cases k with
    | zero => simp [pick_zero]
    | succ j =>
      rw [pick_cons,pick_cons,ih _ f sym,ih _ (fun s => f (x::s)) (fun h => sym (.cons x h))]
  | swap x y l =>
    cases k with
    | zero => simp [pick_zero]
    | succ j =>
      rw [pick_cons,pick_cons x (y::l),pick_cons x l,pick_cons y l]
      cases j with
      | zero => simp only [pick_zero]; omega
      | succ j =>
        have eq : (fun s => f (x::y::s)) = (fun s => f (y::x::s)) :=
          funext fun _ => sym (.swap _ _ _)
        simp only [pick_cons,eq]
        ac_rfl

def bin : Nat → Nat → Int
  | _,0 => 1
  | 0,_+1 => 0
  | n+1,k+1 => bin n (k+1) + bin n k

-- Sum by number selected from a single cell, stopping at k.
def layer (n k : Nat) (g : Nat → Int) :=
  total (List.range (k+1)) fun j => bin n j * g j

private theorem pascal (n k : Nat) (g : Nat → Int) :
    layer (n+1) (k+1) g = layer n (k+1) g + layer n k (fun j => g (j+1)) := by
  unfold layer
  rw [List.range_succ_eq_map (n:=k+1),cons,cons,tsum_map,tsum_map]
  simp only [bin,Int.add_mul,add,Nat.succ_eq_add_one]
  omega

theorem block (x n : Nat) (v : Row) (k : Nat) (f : Row → Int) :
    pick (List.replicate n x ++ v) k f =
    layer n k (fun j => pick v (k-j) (fun s => f (List.replicate j x ++ s))) := by
  induction n generalizing k f with
  | zero =>
    unfold layer
    rw [List.range_succ_eq_map,cons,tsum_map]
    simp [bin]
  | succ n ih =>
    cases k with
    | zero => simp [pick_zero,layer,bin,List.range_succ]
    | succ k =>
      rw [List.replicate_succ,List.cons_append,pick_cons,ih,ih,pascal]
      simp [List.replicate_succ]

theorem singletonBlock (x n k : Nat) (f : Row → Int) :
    pick (List.replicate n x) k f = bin n k * f (List.replicate k x) := by
  induction n generalizing k f with
  | zero => cases k <;> simp [pick_zero,pick_nil,bin]
  | succ n ih =>
    cases k with
    | zero => simp [pick_zero,bin]
    | succ k =>
      rw [List.replicate_succ,pick_cons,ih,ih,bin,Int.add_mul]
      simp [List.replicate_succ]

end PropertyB41.Case28

namespace PropertyB41.Case28
open Scores

-- The static table is defined by the same Pascal recurrence; out-of-range
-- calls fall back to it. It is not an external input.
private def pascalRow : Nat → Array Int
  | 0 => ((List.range 15).map (bin 0)).toArray
  | n+1 =>
    let prev := pascalRow n
    ((List.range 15).map fun k => match k with
      | 0 => (1 : Int)
      | j+1 => prev[j+1]?.getD 0 + prev[j]?.getD 0).toArray

private theorem rowOk (n k : Nat) (hk : k < 15) : (pascalRow n)[k]? = some (bin n k) := by
  induction n generalizing k with
  | zero => simp [pascalRow,hk]
  | succ n ih =>
    cases k with
    | zero => simp [pascalRow,bin]
    | succ j => simp [pascalRow,hk,ih _ hk,ih j (by omega),bin]

def cache : Array (Array Int) := ((List.range 29).map pascalRow).toArray

def fastBin (n k : Nat) :=
  if n < 29 ∧ k < 15 then ((cache[n]?.getD #[])[k]?).getD 0 else bin n k

theorem fastBin_eq (n k : Nat) : fastBin n k = bin n k := by
  unfold fastBin
  split
  next h => simp [cache,h.1,rowOk n k h.2]
  next => rfl

abbrev Runs := List (Nat × Nat)
def unpack (u : Runs) := u.flatMap fun p => List.replicate p.2 p.1

def grouped : Runs → Nat → (Row → Int) → Int
  | [],k,f => if k = 0 then f [] else 0
  | [(x,n)],k,f =>
      let z := fastBin n k
      if z = 0 then 0 else z * f (List.replicate k x)
  | (x,n)::u,k,f =>
      total (List.range (k+1)) fun j =>
        let z := fastBin n j
        if z = 0 then 0 else
          z * grouped u (k-j) (fun s => f (List.replicate j x ++ s))

theorem grouped_eq (u : Runs) (k : Nat) (f : Row → Int) :
    grouped u k f = pick (unpack u) k f := by
  induction u generalizing k f with
  | nil => cases k <;> simp [grouped,unpack,pick_zero,pick_nil]
  | cons t u ih =>
    obtain ⟨x,n⟩ := t
    cases u with
    | nil =>
      simp only [grouped,fastBin_eq,unpack,List.flatMap_cons,List.flatMap_nil,
        List.append_nil,singletonBlock]
      split <;> simp_all only [Int.zero_mul]
    | cons y v =>
      change _ = pick (List.replicate n x ++ unpack (y::v)) k f
      rw [block,grouped] <;> try exact List.cons_ne_nil _ _
      unfold layer
      apply Scores.congr; intro j _
      simp only [fastBin_eq, ih]
      split <;> simp_all only [Int.zero_mul]

end PropertyB41.Case28
