import BDdGLeanFormalization.GeneralDegree.FiniteReplay
import Mathlib.Tactic

open BDD.GeneralDegree BDD.GeneralDegree.StrictHistorical
open BDD.GeneralDegree.CubicAlternative BDD.GeneralDegree.CubicAlternative.PacketData
open BDD.GeneralDegree.CubicAlternative.PacketData.Floor57

set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

example : (FiniteRoute.strict root_7_83_12837416).check #[] = true := by
  exact root_7_83_12837416_checked

example : (FiniteRoute.ordinary root_4_53_1854).check floorPlans = true := by
  decide +kernel

example : (FiniteRoute.ordinary {root_4_53_1854 with quarticNodes := [(true,0)]}).check
    floorPlans = false := by
  decide +kernel

example : (FiniteRoute.ordinary root_4_53_1854).check #[] = false := by
  decide +kernel

private def mixedPlan21 : PlanLiteral :=
  { sourceId := 21, spec := ⟨100,336,237,8827,[]⟩, rule := .prefix, base := .mixed,
    H := 100, t := 336, used := 121338, extension := [[4,8827,156646,292,4178]] }

example : ordinaryMixedPrefixCheck mixedPlan21 = true := by decide +kernel

example : ordinaryMixedPrefixCheck
    { mixedPlan21 with extension := [[4,8827,156646,292,4179]] } = false := by
  decide +kernel

private def common9121 : PlanLiteral :=
  { sourceId := 9121, spec := singleCommonSpec 5 56 129 1 1477 false, rule := .commonLine,
    group := some 0, removed := 5, x := 200, quotient := 45, leftRank := 25879, rightRank := 1483 }

private def common9121Child : PlanLiteral :=
  { sourceId := 0, spec := ⟨55,129,6,1277,[]⟩, rule := .prefix, base := .absorb,
    H := 55, t := 129, used := ordinaryCubicNominal 55 129 6 1277 }

example : singleCommonPlanCheck common9121 common9121Child 5 55 129 1 1477 false = true := by
  decide +kernel

example : singleCommonPlanCheck common9121 common9121Child 5 55 129 1 1477 true = false := by
  decide +kernel

example : singleCommonPlanCheck {common9121 with quotient := 44}
    common9121Child 5 55 129 1 1477 false = false := by
  decide +kernel

example : singleCommonPlanCheck {common9121 with rightRank := 1482}
    common9121Child 5 55 129 1 1477 false = false := by
  decide +kernel

example : singleCommonPlanCheck common9121
    {common9121Child with spec := ⟨55,129,6,1278,[]⟩} 5 55 129 1 1477 false = false := by
  decide +kernel

private def paired147 : MixedState := ⟨147,3,936,34397,[],.tangent,true,0⟩

private def paired147Plan : PlanLiteral :=
  { sourceId := 1607, spec := ⟨149,936,0,31656,[⟨.small,7,1,0,[]⟩]⟩,
    rule := .orbitExtension, H := 149, t := 936, extension := [[0,1],[1,31656]] }

example : complementaryPairedPlanCheck paired147 (.paired 2739 1 31656) paired147Plan = true := by
  decide +kernel

example : complementaryPairedPlanCheck paired147 (.paired 2739 1 31656)
    {paired147Plan with extension := [[0,2],[1,31656]]} = false := by
  decide +kernel

example : complementaryPairedPlanCheck paired147 (.paired 2739 1 31656)
    {paired147Plan with extension := [[0,1],[1,31655]]} = false := by
  decide +kernel

private def orbit151 : MixedState := ⟨151,3,986,37241,[⟨.four,2⟩],.enhanced,false,-272⟩
private def orbit151Step : InternalStep := ⟨0,2890,0⟩

private def orbit151Plan : PlanLiteral :=
  { sourceId := 1796, spec := ⟨153,986,0,34351,[⟨.localCube,12,2,6,[2,4,2,2]⟩]⟩,
    rule := .orbitExtension, H := 153, t := 986, extension := [[0,0,2],[2,34351]] }

private def checkOrbit151 (p : PlanLiteral) : Bool :=
  (orbit151Step.checkCore orbit151).any (fun (_,r) => internalOrbitPlanCheck orbit151 orbit151Step r p)

example : checkOrbit151 orbit151Plan = true := by decide +kernel

example : checkOrbit151 {orbit151Plan with extension := [[0,1,2],[2,34351]]} = false := by
  decide +kernel

example : checkOrbit151 {orbit151Plan with extension := [[0,0,2],[1,34351]]} = false := by
  decide +kernel

private def forward40Plans : Array PlanLiteral := #[
  { sourceId := 0, spec := ⟨40,69,20,0,[]⟩, rule := .seed, seed := some 22 },
  { sourceId := 1, spec := singleForwardSpec 5 40 64 20 314, rule := .frozenPrefix,
    H := 40, t := 69, used := 8158, child := some 0 },
  { sourceId := 2, spec := singleForwardSpec 5 41 64 20 501, rule := .peel,
    x := 187, child := some 1, leftRank := 9601, rightRank := 778 },
  { sourceId := 3, spec := singleForwardSpec 5 42 64 20 702, rule := .peel,
    x := 201, child := some 2, leftRank := 10580, rightRank := 820 } ]

example : forwardPeelChainCheck forward40Plans (finiteOrdinaryEligible forward40Plans)
    5 4 3 42 64 20 702 = true := by decide +kernel

example : forwardPeelChainCheck forward40Plans (finiteOrdinaryEligible forward40Plans)
    5 2 3 42 64 20 702 = false := by decide +kernel

private def badForward40Plans :=
  forward40Plans.set! 2 { forward40Plans[2]! with leftRank := 9600 }

example : forwardPeelChainCheck badForward40Plans (finiteOrdinaryEligible badForward40Plans)
    5 4 3 42 64 20 702 = false := by decide +kernel

private def radial81Plans : Array PlanLiteral := #[
  { sourceId := 0, spec := ⟨81,252,87,0,[]⟩, rule := .prefix, base := .absorb,
    H := 81, t := 252, used := 66093 },
  { sourceId := 1, spec := singleRadialSpec 3 81 249 87 4650, rule := .frozenPrefix,
    H := 81, t := 252, used := 65625, child := some 0 },
  { sourceId := 2, spec := singleRadialSpec 3 82 249 87 5451, rule := .peel,
    x := 801, child := some 1, leftRank := 85026, rightRank := 3240 } ]

example : radialPeelChainCheck radial81Plans (finiteOrdinaryEligible radial81Plans)
    3 3 2 82 249 87 5451 = true := by decide +kernel

example : forwardPeelChainCheck radial81Plans (finiteOrdinaryEligible radial81Plans)
    3 3 2 82 249 87 5451 = false := by decide +kernel

private def badRadial81Plans :=
  radial81Plans.set! 2 { radial81Plans[2]! with child := some 2 }

example : radialPeelChainCheck badRadial81Plans (finiteOrdinaryEligible badRadial81Plans)
    3 3 2 82 249 87 5451 = false := by decide +kernel

private def fourRadial73Plans : Array PlanLiteral := #[
  { sourceId := 0, spec := ⟨73,172,168,0,[]⟩, rule := .seed, seed := some 51 },
  { sourceId := 1, spec := singleRadialSpec 2 73 170 168 3327, rule := .frozenPrefix,
    H := 73, t := 172, used := 47940, child := some 0 },
  { sourceId := 2, spec := singleRadialSpec 2 74 170 168 3976, rule := .peel,
    x := 649, child := some 1, leftRank := 61897, rightRank := 2627 } ]

example : radialPeelChainCheck fourRadial73Plans (finiteOrdinaryEligible fourRadial73Plans)
    2 3 2 74 170 168 3976 = true := by decide +kernel

private def badFourRadial73Plans :=
  fourRadial73Plans.set! 2 { fourRadial73Plans[2]! with rightRank := 2626 }

example : radialPeelChainCheck badFourRadial73Plans (finiteOrdinaryEligible badFourRadial73Plans)
    2 3 2 74 170 168 3976 = false := by decide +kernel

private def local58 : MixedState := ⟨58,3,94,4883,[⟨.four,1⟩],.cone,true,0⟩
private def local58Step : InternalStep := ⟨0,496,0⟩
private def local58Groups : List CubicGroupLiteral := [⟨.localCube,8,1,6,[2,4,2,2]⟩]
private def local58Parent : PlanLiteral :=
  { sourceId := 1, spec := ⟨60,94,0,4387,local58Groups⟩, rule := .peel,
    x := 476, leftRank := 32014, rightRank := 1710, child := some 0 }
private def local58Child : PlanLiteral :=
  { sourceId := 0, spec := ⟨59,94,0,3911,local58Groups⟩, rule := .orbitExtension,
    H := 59, t := 94, extension := [[0,0,1],[2,3911]] }

private def checkLocal58 (child : PlanLiteral) : Bool :=
  match local58.projections, local58Step.checkCore local58 with
  | some [z], some (_,right) => supportedLocalPlanCheck local58 local58Step right local58Parent child z
  | _, _ => false

example : checkLocal58 local58Child = true := by decide +kernel

example : checkLocal58 {local58Child with extension := [[0,0,1],[1,3911]]} = false := by
  decide +kernel
