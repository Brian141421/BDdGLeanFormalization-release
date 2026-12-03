module

public import BDdGLeanFormalization.GeneralDegree.Replay

import Mathlib.Tactic

namespace BDD.GeneralDegree.CubicAlternative.PacketData
@[expose] public section
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

structure SeedLiteral where
  n : Nat
  a : Nat
  c : Nat
  b : Nat
  target : Nat
  extraKind : Nat -- 0 none; 1 full local cube; 2 E40
  support : Nat
  tangents : Array (Array Nat)
  cones : Array (Array Nat)
  cofactors : Array (Array Nat)
  extras : Array (Nat × Nat × Nat)
  deriving Inhabited, DecidableEq

inductive CubicMode where
  | tangentGroup | radials | localCube | absorb | small
  deriving DecidableEq, Inhabited

structure CubicGroupLiteral where
  mode : CubicMode
  rank : Nat
  count : Nat
  reserve : Nat
  shape : List Nat
  deriving DecidableEq, Inhabited

structure CubicSpecLiteral where
  n : Nat
  a : Nat
  c : Nat
  b : Nat
  groups : List CubicGroupLiteral
  deriving DecidableEq, Inhabited

inductive PlanRule where
  | prefix | frozenPrefix | seed | peel | commonLine | virtual | orbitExtension
  deriving DecidableEq, Inhabited

inductive PrefixBase where
  | absent | empty | absorb | mixed | seed
  deriving DecidableEq, Inhabited

structure PlanLiteral where
  sourceId : Nat
  spec : CubicSpecLiteral
  rule : PlanRule
  base : PrefixBase := .absent
  seed : Option Nat := none
  H : Nat := 0
  t : Nat := 0
  used : Nat := 0
  extension : List (List Nat) := []
  frozen : Nat := 0
  Pvar : Nat := 0
  margin : Nat := 0
  group : Option Nat := none
  removed : Nat := 0
  x : Nat := 0
  allocation : List Nat := []
  quotient : Nat := 0
  leftRank : Nat := 0
  rightRank : Nat := 0
  child : Option Nat := none
  deriving DecidableEq, Inhabited

structure PlanLink where
  leftSide : Bool
  index : Nat
  paired : Bool
  plan : Nat
  deriving DecidableEq, Inhabited

structure RootLiteral where
  key : RootKey
  step : RootStep
  leftPath : MixedPath
  rightPath : MixedPath
  target : Nat
  links : List PlanLink
  quarticNodes : List (Bool × Nat)

end
end BDD.GeneralDegree.CubicAlternative.PacketData
