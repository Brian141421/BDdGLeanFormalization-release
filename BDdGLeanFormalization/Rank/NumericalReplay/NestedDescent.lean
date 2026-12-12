module

public import BDdGLeanFormalization.Rank.NumericalReplay.NestedRows

namespace BDD.NumericalReplay

open NestedPilot

@[expose] public section

/-- A character block carries the projection of future seed columns through
all earlier pivot tables. The maps are evaluated only for the current seed. -/
structure SignBlock where
  width : Nat
  columns : Cofactors → Array Dense

abbrev SignLevel (d : Nat) := Fin (2^d) → SignBlock

/-- Materialize before calling the continuation. Returning a partially
applied lookup can cause the compiler to rebuild the array per index. -/
def withTable {n : Nat} {α : Type} (f : Fin n → α) (run : (Fin n → α) → Nat) : Nat :=
  let a := Array.ofFn f
  run (fun i => a[i.val]'(by simp [a]))

def initialLevel (e : Exterior) (k h d : Nat) : SignLevel d :=
  fun c =>
    let rows := characterRows e k c.val
    let table := axisTable e rows k h
    ⟨rows.size, tangent table rows 3 k h⟩

def SignBlock.eliminate (b : SignBlock) (cof : Cofactors) : PrimeState :=
  (PrimeState.empty b.width 3).insertAll (b.columns cof)

def SignBlock.after (b : SignBlock) (s : PrimeState) : SignBlock :=
  let keep := s.keep
  ⟨keep.size, fun cof => (b.columns cof).map (s.project keep)⟩

def SignBlock.merge (l r : SignBlock) (count : Nat) : SignBlock :=
  ⟨l.width+r.width, fun cof =>
    let x := l.columns cof
    let y := r.columns cof
    Array.ofFn (n := count) fun j => x[j.val]! ++ y[j.val]!⟩

def lowChild {d : Nat} (c : Fin (2^d)) : Fin (2^(d+1)) :=
  ⟨c.val, by rw [Nat.pow_succ]; omega⟩

def highChild {d : Nat} (c : Fin (2^d)) : Fin (2^(d+1)) :=
  ⟨2^d+c.val, by rw [Nat.pow_succ]; omega⟩

def mergeLevel {d : Nat} (B : SignLevel (d+1)) (count : Nat) : SignLevel d :=
  fun c => (B (lowChild c)).merge (B (highChild c)) count

def pivotLevel {d : Nat} (B : SignLevel d) (cof : Cofactors) :=
  fun c => (B c).eliminate cof

def afterLevel {d : Nat} (B : SignLevel d) (P : Fin (2^d) → PrimeState) : SignLevel d :=
  fun c => (B c).after (P c)

/-- Each step consumes a whole orbit or drops one bit. Incomplete prefixes
and malformed seeds give no additional rank credit. -/
def descent (e : Exterior) (k h : Nat) :
    Nat → (d : Nat) → SignLevel d → List (Nat × Graph) → Nat → Nat
  | 0, _, _, _, _ => 0
  | _+1, _, _, [], _ => 0
  | fuel+1, d, B, (g,frame)::rest, r =>
    if g ≤ r ∧ frame.size = k then
      if g = 2^d then
        withTable B fun cached =>
        withTable (pivotLevel cached (cofactors e 3 frame)) fun P =>
        (List.ofFn fun c => (P c).rank).sum +
          descent e k h fuel d (afterLevel cached P) rest (r-g)
      else
        match d with
        | 0 => 0
        | t+1 => descent e k h fuel t (mergeLevel B (k*h+1)) ((g,frame)::rest) r
    else 0

def nestedRank (e : Exterior) (k h d : Nat) (seeds : List (Nat × Graph)) (r : Nat) : Nat :=
  descent e k h (seeds.length+d) d (initialLevel e k h d) seeds r

end
end BDD.NumericalReplay
