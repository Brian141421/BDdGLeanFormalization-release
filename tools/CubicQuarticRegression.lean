import BDdGLeanFormalization.GeneralDegree.CubicAlternative.Gr43MarkedReplay
import BDdGLeanFormalization.GeneralDegree.CubicAlternative.Gr43OrdinaryReplay
import Mathlib.Tactic

open BDD.GeneralDegree BDD.GeneralDegree.Multiway
open BDD.GeneralDegree.CubicAlternative BDD.GeneralDegree.CubicAlternative.PacketData
open exteriorPower

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

example (h : BDD.Computations.ComputeOK) :
    CubicMixedRank (retainedCubic (multiGraph ℚ 3).planes (retainInl (gr43TangentPlacement ℚ)))
      64 8 279 8703 := plan8713 (K := ℚ) h

example (h : BDD.Computations.ComputeOK) :
    CubicMixedRank (retainedCubic (multiGraph ℚ 3).planes (retainInl (retainInl (gr43TangentPlacement ℚ))))
      64 8 456 9620 := plan8714 (K := ℚ) h

example (h : BDD.Computations.ComputeOK) :
    CubicMixedRank (⨆ i, wedgePiece
      ((((forwardTuple ℚ (s := 3) (by decide)).common 1).withComplement 34).planes i) 2)
      64 8 646 10589 := gr43_tangent_split_cubic h

example (h : SeedRankOK (22 : Fin 54)) :
    CubicMixedRank (retainedCubic (forwardPlanes ℚ) (retainInl (gr43RadialPlacement ℚ)))
      54 33 411 8862 := plan8717 (K := ℚ) h

example (h : SeedRankOK (22 : Fin 54)) :
    CubicMixedRank (⨆ i, wedgePiece
      (((forwardTuple ℚ (s := 3) (by decide)).withComplement 34).planes i) 2)
      54 33 592 9784 := gr43_cone_split_cubic h

private def state := root_4_39_786.rightPath.state

example : internalCubicSpec state ⟨646,65,0⟩ = some allPlans[86]!.spec := by
  decide +kernel

example : (⟨646,65,1⟩ : InternalStep).checkCore state = none := by
  decide +kernel

example : (⟨646,65,0⟩ : InternalStep).checkCore {state with tag := .cone} = none := by
  decide +kernel

example : gr4_43RightSeedIds = [0,1,2,3,5,6,7,8,9,10,11,12,14,15,16,18,20,22] := by
  decide +kernel

example (hc : BDD.Computations.ComputeOK) (hs : SeedsOK gr4_43RightSeedIds) :
    CorrelatedAchieves ℚ gr43RightMarkedCone := gr43_right_cone hc hs

example (hc : BDD.Computations.ComputeOK) (hs : SeedsOK gr4_43RightSeedIds) :
    CorrelatedAchieves ℚ root_4_39_786.rightPath.state := gr43_right_internal hc hs
