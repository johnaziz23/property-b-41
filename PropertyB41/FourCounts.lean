import PropertyB41.Fast25
import PropertyB41.SmallData
namespace PropertyB41.RepairCalc
open Scores Case28 Window

def buckets (v : Row) (f g : Nat → Bool) :=
  let a := v.filter f
  let b := v.filter fun t => !f t
  (a.filter g,a.filter (fun t => !g t),b.filter g,b.filter fun t => !g t)

def colour (f g : Nat → Bool) (x : Nat) :=
  if f x then if g x then 3 else 2 else if g x then 1 else 0

private theorem bucket_perm (v : Row) (f g : Nat → Bool) :
    let (a,b,c,d) := buckets v f g
    (v.map (colour f g)).Perm
      (List.replicate a.length 3 ++ (List.replicate b.length 2 ++
        (List.replicate c.length 1 ++ List.replicate d.length 0))) := by
  let l := v.filter f
  let r := v.filter (fun t => !f t)
  have p := ((List.filter_append_perm g l).append (List.filter_append_perm g r)).trans
    (List.filter_append_perm f v)
  have q := p.map (colour f g)
  simp only [List.map_append,List.append_assoc] at q
  have a : (l.filter g).map (colour f g) = List.replicate (l.filter g).length 3 := by
    apply List.map_eq_replicate_iff.mpr; intro t m
    simp [l] at m; simp [colour,m]
  have b : (l.filter (!g ·)).map (colour f g) = List.replicate (l.filter (!g ·)).length 2 := by
    apply List.map_eq_replicate_iff.mpr; intro t m
    simp [l] at m; simp [colour,m]
  have c : (r.filter g).map (colour f g) = List.replicate (r.filter g).length 1 := by
    apply List.map_eq_replicate_iff.mpr; intro t m
    simp [r] at m; simp [colour,m]
  have d : (r.filter (!g ·)).map (colour f g) = List.replicate (r.filter (!g ·)).length 0 := by
    apply List.map_eq_replicate_iff.mpr; intro t m
    simp [r] at m; simp [colour,m]
  rw [a,b,c,d] at q
  exact q.symm

def four (a b c d k : Nat) (F : Nat → Nat → Nat → Int) :=
  selectN a k fun i => selectN b (k-i) fun j => selectN c (k-i-j) fun l =>
    let z := fastBin d (k-i-j-l)
    if z = 0 then 0 else z * F (i+j) (i+l) i

theorem count4 (v : Row) (f g : Nat → Bool) (k : Nat) (F : Nat → Nat → Nat → Int) :
    let (a,b,c,d) := buckets v f g
    pick v k (fun s => F (num s f) (num s g) (num s (fun x => f x && g x))) = four a.length b.length c.length d.length k F := by
  let p := colour f g
  let G := fun s => F (num s Window.first) (num s second) (num s (fun x => Window.first x && second x))
  have eq : pick v k (fun s => F (num s f) (num s g) (num s (fun x => f x && g x))) = pick (v.map p) k G := by
    rw [pick_map]
    have A : (fun x => Window.first (p x)) = f := by
      funext x; cases a : f x <;> cases b : g x <;> simp [p,colour,Window.first,a,b]
    have B : (fun x => second (p x)) = g := by
      funext x; cases a : f x <;> cases b : g x <;> simp [p,colour,second,a,b]
    have C : (fun x => Window.first (p x) && second (p x)) = (fun x => f x && g x) := by
      funext x; cases a : f x <;> cases b : g x <;> simp [p,colour,Window.first,second,a,b]
    simp only [G,num_map,A,B,C]
  rw [eq,pick_perm (bucket_perm v f g) k G (by intro s t e; simp only [G,num_perm e])]
  simp only [four,sel,block,singletonBlock,buckets]
  unfold layer
  apply Scores.congr; intro i _
  congr 1
  apply Scores.congr; intro j _
  congr 1
  apply Scores.congr; intro l _
  simp only [fastBin_eq,G,num_append]
  split
  next h => rw [h,Int.zero_mul,Int.mul_zero]
  next => simp [num,Window.first,second]

def bill (i j : Nat) (F : Nat → Nat → Nat → Int) (s : Row) := F (cnt i s) (cnt j s) (joint i j s)

def pay (v : Row) (k i j : Nat) (f g : Nat → Bool) (F : Nat → Nat → Nat → Int) :=
  let pre := v.filter f
  if pre.length ≤ k ∧ num pre g = 0 then
    let (a,b,c,d) := buckets (loose v f g) (has i) (has j)
    let x := cnt i pre
    let y := cnt j pre
    four a.length b.length c.length d.length (k-pre.length) fun u t z => F (x+u) (y+t) (joint i j pre+z)
  else 0

theorem pay_eq (v : Row) (k i j : Nat) (f g : Nat → Bool) (F : Nat → Nat → Nat → Int) :
    pay v k i j f g F = locked v k f g (bill i j F) := by
  rw [strip _ _ _ _ _ (by intro s r e; simp only [bill,cnt,joint,num_perm e])]
  simp only [pay,stripped,bill,cnt,joint,num_append]
  split
  · exact (count4 _ _ _ _ (fun u t z => F (num (v.filter f) (has i)+u) (num (v.filter f) (has j)+t) (joint i j (v.filter f)+z))).symm
  · rfl

end PropertyB41.RepairCalc
