module

public import BDdGLeanFormalization.Rank.NumericalReplay.CyclicWedge

namespace BDD.NumericalReplay

open NestedPilot

@[expose] public section

structure Cofactors where
  radial : Dense
  omitRows : Array Dense
  deriving Inhabited

def cofactors (e : Exterior) (p : Nat) (frame : Graph) : Cofactors :=
  ⟨cyclicWedge e p frame, (Array.range frame.size).map (fun i => cyclicWedge e p (without frame i))⟩

def axisTerm (e : Exterior) (k row axis : Nat) : Option Term :=
  ((List.finRange k).find? fun j => (termAt e k row j.val).axis == axis).map
    fun j => termAt e k row j.val

/-- Cache the unique matching deletion for each external axis and block row.
All frames in the block reuse this table. -/
def axisTable (e : Exterior) (rows : Array Nat) (k h : Nat) : Array (Array (Option Term)) :=
  Array.ofFn (n := h) fun a => rows.map fun row => axisTerm e k row (k+a.val)

@[inline] def cofactorEntry (p : Nat) (v : Dense) : Option Term → UInt32
  | none => 0
  | some t => signedCofactor p t.negative v[t.parent]!

def tangent (table : Array (Array (Option Term))) (rows : Array Nat) (p k h : Nat)
    (c : Cofactors) : Array Dense :=
  Array.ofFn (n := k*h+1) fun col =>
    if col.val == 0 then rows.map fun r => c.radial[r]!
    else
      let v := c.omitRows[(col.val-1)/h]!
      table[(col.val-1)%h]!.map (cofactorEntry p v)

def characterRows (e : Exterior) (k c : Nat) : Array Nat :=
  (Array.range (levelSize e k)).filter fun i => e.characters[i]! == c

def seedBlock (table : Array (Array (Option Term))) (rows : Array Nat) (p k h : Nat)
    (seeds : Array Cofactors) : PrimeState :=
  seeds.foldl (fun block c => block.insertAll (tangent table rows p k h c))
    (PrimeState.empty rows.size p)

end
end BDD.NumericalReplay
