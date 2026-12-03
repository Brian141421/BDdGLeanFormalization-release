import BDdGLeanFormalization.GeneralDegree.FiniteReplay
import Mathlib.Tactic

open BDD.GeneralDegree BDD.GeneralDegree.CubicAlternative.PacketData

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/- Historical record certificates/peel_new.jsonl.gz, line 339.
SHA-256 3fdd817129a029bfd89d6c9220f96dab63b47ee3aa0118496aab4c5282295481. -/
private def route : RootLiteral where
  key := ⟨6,28,7958⟩
  target := 1344902
  step := ⟨false,6553,1405,[⟨.four,22⟩],(-1),(-1)⟩
  leftPath :=
    .split (⟨6,27,6553,1361,[⟨.four,22⟩],.enhanced,false,(-1)⟩) (⟨5337,1313,(0)⟩) $
      .split (⟨6,26,5337,2529,[],.cone,false,(0)⟩) (⟨4277,2419,(0)⟩) $
      .split (⟨6,25,4277,3479,[],.cone,false,(0)⟩) (⟨3335,3466,(0)⟩) $
      .split (⟨6,24,3335,4408,[],.cone,false,(0)⟩) (⟨2532,4325,(0)⟩) $
      .split (⟨6,23,2532,5128,[],.cone,false,(0)⟩) (⟨1840,5048,(0)⟩) $
      .split (⟨6,22,1840,5740,[],.cone,false,(0)⟩) (⟨1232,5735,(0)⟩) $
      .split (⟨6,21,1232,6343,[],.cone,false,(0)⟩) (⟨721,6298,(0)⟩) $
      .split (⟨6,20,721,6809,[],.cone,false,(0)⟩) (⟨296,6728,(0)⟩) $
    .terminal (⟨6,19,296,7153,[],.cone,false,(0)⟩) (.paired 6788 0 365)
  rightPath :=
    .split (⟨28,5,1361,6553,[⟨.four,22⟩],.tangent,true,(-1)⟩) (⟨190,1683,(0)⟩) $
      .split (⟨28,4,190,2854,[⟨.four,22⟩],.cone,true,(0)⟩) (⟨11,711,(0)⟩) $
    .terminal (⟨28,3,11,890,[],.cone,true,(0)⟩) (.paired 134 0 756)
  links := [⟨false,2,true,1⟩]
  quarticNodes := []

private def plans : Array PlanLiteral := #[
  { sourceId := 8442, spec := ⟨29,11,0,632,[]⟩, rule := .prefix, base := .absorb,
    H := 29, t := 11, used := 869, extension := [[4,632,3397,79,20]] },
  { sourceId := 8443, spec := ⟨30,11,0,756,[]⟩, rule := .peel, child := some 0,
    x := 124, quotient := 29, leftRank := 3521, rightRank := 405 }]

theorem gr6_34_7958_checked : (FiniteRoute.ordinary route).check plans = true := by
  decide +kernel

theorem gr6_34_7958 {K : Type*} [Field K] [CharZero K] (h : ExtendedComputeOK) :
    AchievesRoot K ⟨6,28,7958⟩ :=
  FiniteRoute.sound h gr6_34_7958_checked

example : (FiniteRoute.ordinary {route with links := [⟨false,1,true,1⟩]}).check plans = false := by
  decide +kernel

example : (FiniteRoute.ordinary {route with step := {route.step with blocks := [⟨.unit,22⟩]}}).check
    plans = false := by
  decide +kernel

example : (FiniteRoute.ordinary {route with step := {route.step with leftOffset := 0}}).check
    plans = false := by
  decide +kernel

example : (FiniteRoute.ordinary route).check
    (plans.set! 1 {plans[1]! with child := some 1}) = false := by
  decide +kernel

#check gr6_34_7958
#print axioms gr6_34_7958
