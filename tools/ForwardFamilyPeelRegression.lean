import BDdGLeanFormalization.GeneralDegree.FiniteReplay
import Mathlib.Tactic

open BDD.GeneralDegree BDD.GeneralDegree.CubicAlternative PacketData

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def pilotGroups : List (BlockMultiplicity × Projection) :=
  [(⟨.multi 3,1⟩,⟨210,0,210,false⟩),(⟨.multi 5,1⟩,⟨370,0,370,false⟩)]

private def pilotPlans : Array PlanLiteral :=
  #[{sourceId := 0, spec := ⟨67,150,139,0,[]⟩, rule := .seed, seed := some 48},
    {sourceId := 1, spec := forwardSpec pilotGroups 67 142 139 2574, rule := .frozenPrefix,
      child := some 0, H := 67, t := 150, used := 37013},
    {sourceId := 2, spec := forwardSpec pilotGroups 68 142 139 3120, rule := .peel,
      child := some 1, x := 546, leftRank := 47855, rightRank := 2211}]

-- The L0 system for (4,66,3460), with distinct size-three and size-five groups.
example : forwardFamilyPeelChainCheck pilotPlans (finiteOrdinaryEligible pilotPlans)
    pilotGroups 3 2 68 142 139 3120 = true := by decide +kernel

-- Increasing the claimed square rank cannot pass the checker.
private def corrupted := pilotPlans.set! 2 { pilotPlans[2]! with rightRank := 2212 }

example : forwardFamilyPeelChainCheck corrupted (finiteOrdinaryEligible corrupted)
    pilotGroups 3 2 68 142 139 3120 = false := by decide +kernel
