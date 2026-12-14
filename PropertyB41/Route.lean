import PropertyB41.Shapes28
import PropertyB41.Ledger28
namespace PropertyB41.Case28
def relabel (v mapping : Row) : Row := mapping.map fun i => v[i]?.getD 0
def duplicateCodes : List (Nat × Nat) := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]

def matchesRow (maps : List Row) (reps : List (List Entry)) (s : Row) (n : Nat) : Bool :=
  if n < 6 then
    let p := duplicateCodes[n]?.getD (4,4)
    clone s p.1 p.2
  else
    let k := (n-6) / 24
    let t := (n-6) % 24
    match ((reps[k/23]?.getD [])[k%23]?), maps[t]? with
    | some v, some m => relabel v.1 m == s
    | _,_ => false

def routed (maps : List Row) (reps : List (List Entry)) : List Row → Row → Bool
  | [], [] => true
  | s::ss,n::ns => matchesRow maps reps s n && routed maps reps ss ns
  | _,_ => false

theorem route_hit {maps : List Row} {reps : List (List Entry)} {s : Row}
    {ss : List Row} {ns : Row} (yes : routed maps reps ss ns = true) (hs : s ∈ ss) :
    ∃ k, matchesRow maps reps s k = true := by
  induction ss generalizing ns with
  | nil => simp at hs
  | cons r rs ih =>
    cases ns with
    | nil => simp [routed] at yes
    | cons n ns =>
      simp only [routed,Bool.and_eq_true] at yes
      rcases List.mem_cons.mp hs with e|h
      · exact ⟨n,e.symm ▸ yes.1⟩
      · exact ih yes.2 h

end PropertyB41.Case28
