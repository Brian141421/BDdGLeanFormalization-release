import BDdGLeanFormalization.GeneralDegree.CubicAlternative.ReverseSupports
import BDdGLeanFormalization.GeneralDegree.CubicAlternative.PackedSquares
import BDdGLeanFormalization.GeneralDegree.CubicAlternative.PacketData.PilotRouting
import BDdGLeanFormalization.GeneralDegree.CubicAlternative.PacketData.SeedCharts
import BDdGLeanFormalization.GeneralDegree.CubicAlternative.PacketData.SeedColumns
import Mathlib.Tactic

open BDD.GeneralDegree BDD.GeneralDegree.CubicAlternative
open BDD.GeneralDegree.CubicAlternative.PacketData

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

example : seedChartsOK seed00 = true := seed00_charts
example : allSeeds.size = 54 := allSeeds_size
example : allPlans.size = 190 := allPlans_size
example : allRoots.size = 10 := allRoots_size
example : checkReferences 190 54 allPlans.toList = true := pilotPlanReferences
example (i : Fin 54) : seedSizeOK (seedAt i) = true := seedAt_sizes i
example : checkReferences 1 54 [{ (default : PlanLiteral) with child := some 0 }] = false := by decide +kernel
example : checkReferences 1 54 [{ (default : PlanLiteral) with seed := some 54 }] = false := by decide +kernel
example : checkPilotRouting root_4_53_1855 = true := by decide +kernel
example : checkPilotRouting root_4_249_167197 = true := by decide +kernel
example : checkPilotRouting root_4_381_590981 = true := by decide +kernel
example : checkPilotRouting root_4_386_614352 = true := by decide +kernel
example : checkPilotRouting root_5_44_8628 = true := by decide +kernel
example : checkPilotRouting root_5_44_8629 = true := by decide +kernel
example : checkPilotRouting root_6_23_3417 = true := by decide +kernel
example : checkPilotRouting root_4_36_630 = true := by decide +kernel
example : checkPilotRouting root_4_36_631 = true := by decide +kernel
example : checkPilotRouting root_4_39_786 = true := by decide +kernel

example : checkPilotRouting { root_4_381_590981 with
    links := [⟨false,0,false,1⟩] } = false := by decide +kernel

example : checkPilotRouting { root_4_381_590981 with
    links := [⟨false,0,false,0⟩,⟨false,0,false,0⟩] } = false := by decide +kernel

example : checkPilotRouting { root_4_381_590981 with
    step := { root_4_381_590981.step with rightOffset := 0 } } = false := by decide +kernel

example : ((allRoots.toList.map (fun r => r.links.length)).sum) = 153 := by decide +kernel
example : extrasOK seed53 = true := by decide +kernel

private def e40Expected : List (ℕ × ℕ × ℕ) :=
  (List.range 10).flatMap fun i =>
    (List.range 10).flatMap fun j =>
      (List.range 10).filterMap fun k =>
        if i < j ∧ j < k ∧ (k = 9 ∨ (k = 8 ∧ i % 2 = 0 ∧ j = i+1))
        then some (i,j,k) else none

example : seed53.extras.toList = e40Expected := by decide +kernel
example : seed53.extras.size = 40 := by decide +kernel
