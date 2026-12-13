module

public import BDdGLeanFormalization.Rank.NumericalReplay.CyclicTangent

namespace BDD.NumericalReplay

open NestedPilot

@[expose] public section

structure QuotientChunk where
  rank : Nat
  width : Nat
  stride : Nat
  projected : Array (Array Dense)

/-- Keep the projections in the chunk. A function-valued field can cause the
compiler to project every point again on every column lookup. -/
def QuotientChunk.column (chunk : QuotientChunk) (j : Nat) : Dense :=
  if chunk.width == 0 then #[]
  else (chunk.projected[j/chunk.stride]!)[j%chunk.stride]!

/-- Only the projected columns need to survive the elimination of a character. -/
def projectChunk (table : Array (Array (Option Term))) (rows : Array Nat)
    (p k h : Nat) (block : PrimeState) (points : Array Cofactors) : QuotientChunk :=
  let kept := block.keep
  ⟨block.rank, kept.size, k*h+1, if kept.size == 0 then #[]
    else points.map fun point =>
      (tangent table rows p k h point).map (block.project kept)⟩

def cyclicChunk (e : Exterior) (p k h : Nat) (seeds points : Array Cofactors)
    (i : Nat) : QuotientChunk :=
  let rows := characterRows e k i
  let table := axisTable e rows k h
  projectChunk table rows p k h (seedBlock table rows p k h seeds) points

structure QuotientTable where
  rank : Nat
  width : Nat
  columns : Array Dense

def joinChunks (count : Nat) (piece : Nat → QuotientChunk) : Nat → QuotientTable
  | 0 => ⟨0, 0, Array.replicate count #[]⟩
  | i+1 =>
    let acc := joinChunks count piece i
    let part := piece i
    ⟨acc.rank + part.rank, acc.width + part.width,
      Array.ofFn (n := count) fun j => acc.columns[j.val]! ++ part.column j.val⟩

/-- Extend an earlier prefix without repeating any elimination. -/
def insertSlice (columns : Array Dense) (start : Nat) : Nat → PrimeState → PrimeState
  | 0, s => s
  | fuel+1, s => insertSlice columns (start+1) fuel (s.insert columns[start]!)

def QuotientTable.prefixRank (t : QuotientTable) (p limit : Nat) : Nat :=
  (insertSlice t.columns 0 limit (PrimeState.empty t.width p)).rank

end
end BDD.NumericalReplay
