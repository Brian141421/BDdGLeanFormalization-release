module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.PacketData.SeedData
public import BDdGLeanFormalization.Rank.Lifting

import Mathlib.Tactic

namespace BDD.GeneralDegree.CubicAlternative.PacketData
@[expose] public section
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Increasing row triples, a permutation of the archived colex row order. -/
abbrev SeedRow (s : SeedLiteral) :=
  { t : Fin s.n × Fin s.n × Fin s.n // t.1 < t.2.1 ∧ t.2.1 < t.2.2 }

/-- The adapted-frame basis columns. No data-dependent elimination. -/
abbrev SeedColumn (s : SeedLiteral) :=
  (Fin s.a × (Unit ⊕ (Fin 3 × Fin (s.n-3)))) ⊕
  (Fin s.c × Fin (s.n-2)) ⊕ (Fin s.b × Fin 4) ⊕ Fin s.extras.size

def bitVec (rows : Array Nat) (i j : Nat) : Int :=
  if (rows[i]!).testBit j then 1 else 0

def axisVec (i j : Nat) : Int := if i = j then 1 else 0

def detEntry (u v w : Nat → Int) (i j k : Nat) : Int :=
    u i * (v j * w k - v k * w j)
  - u j * (v i * w k - v k * w i)
  + u k * (v i * w j - v j * w i)

def seedEntry (s : SeedLiteral) (t : SeedRow s) (col : SeedColumn s) : Int :=
  let (i,j,k) := t.val
  let det (u v w : Nat → Int) := detEntry u v w i.val j.val k.val
  match col with
  | .inl (a, .inl _) =>
    let v := bitVec s.tangents[a.val]!
    det (v 0) (v 1) (v 2)
  | .inl (a, .inr (p,e)) =>
    let v := bitVec s.tangents[a.val]!
    let (u,w) := if p.val = 0 then (0,1) else if p.val = 1 then (0,2) else (1,2)
    det (v u) (v w) (axisVec (e.val+3))
  | .inr (.inl (c,e)) =>
    let v := bitVec s.cones[c.val]!
    det (v 0) (v 1) (axisVec (e.val+2))
  | .inr (.inr (.inl (b,sk))) =>
    let v := bitVec s.cofactors[b.val]!
    let row (j : Nat) := if j < sk.val then j else j+1
    det (v (row 0)) (v (row 1)) (v (row 2))
  | .inr (.inr (.inr j')) =>
    if s.extras[j'.val]! = (i.val,j.val,k.val) then 1 else 0

def seedMatrixInt (s : SeedLiteral) : Matrix (SeedRow s) (SeedColumn s) Int :=
  fun r c => seedEntry s r c

/-- The new premise is exactly a rank of a specified finite matrix over F_2. -/
def SeedRankOK (i : Fin 54) : Prop :=
  (seedAt i).target ≤ ((seedMatrixInt (seedAt i)).map (Int.castRingHom (ZMod 2))).rank

def CubicSeedMatrixOK : Prop := ∀ i : Fin 54, SeedRankOK i

/-- Each archived binary rank assertion lifts to the same signed integral
matrix over every characteristic-zero field. -/
theorem seedMatrix_rank_lift {K : Type*} [Field K] [CharZero K] (i : Fin 54)
    (h : SeedRankOK i) :
    (seedAt i).target ≤ ((seedMatrixInt (seedAt i)).map (Int.castRingHom K)).rank :=
  h.trans (RankCertificate.rank_zmod_le_charZero (L := K) (seedMatrixInt (seedAt i)) 2)

end
end BDD.GeneralDegree.CubicAlternative.PacketData
