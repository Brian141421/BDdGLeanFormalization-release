module

public import BDdGLeanFormalization.Rank.NumericalReplay.Binary
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.PacketData.SeedData

namespace BDD.NumericalReplay

@[expose] public section

open BDD.GeneralDegree.CubicAlternative.PacketData

def seedExtraMask (t : Nat × Nat × Nat) : Nat :=
  (1 <<< t.1) ||| (1 <<< t.2.1) ||| (1 <<< t.2.2)

def validSeedExtra (n : Nat) (t : Nat × Nat × Nat) : Bool :=
  decide (t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < n)

/-- Read the declared number of frame rows, as in the literal seed matrix. -/
def seedFrameWords (k : Nat) (frames : Array Frame) (i : Nat) : Frame :=
  Array.ofFn (fun j : Fin k => (frames[i]!)[j.val]!)

/-- Same packed column order as the JSON verifier, directly from the Lean literals. -/
def seedRun (rows : Array Nat) (s : SeedLiteral) : BinaryState :=
  let extras := s.extras.foldl (fun u t => u.push s.target #[seedExtraMask t])
    (BinaryState.empty rows)
  let cones := (Array.range s.c).foldl (fun u i =>
    u.cubicSeed s.target s.n "A" (seedFrameWords 2 s.cones i)) extras
  let cofactors := (Array.range s.b).foldl (fun u i =>
    u.cubicSeed s.target s.n "B" (seedFrameWords 4 s.cofactors i)) cones
  (Array.range s.a).foldl (fun u i =>
    u.cubicSeed s.target s.n "T" (seedFrameWords 3 s.tangents i)) cofactors

def seedCheck (s : SeedLiteral) : Bool :=
  let rows := masks s.n 3
  checkBinaryRows rows s.n 3 rows.size && s.extras.all (validSeedExtra s.n) &&
    decide (s.target ≤ (seedRun rows s).rank)

def seedBatch (ids : List Nat) : Bool :=
  ids.all (fun i => if h : i < 54 then seedCheck (seedAt ⟨i,h⟩) else false)

end
end BDD.NumericalReplay
