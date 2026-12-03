import BDdGLeanFormalization.GeneralDegree.CubicAlternative.OrdinaryPilots
import BDdGLeanFormalization.GeneralDegree.CubicAlternative.GroupedReplay
import BDdGLeanFormalization.GeneralDegree.CubicAlternative.MarkedPilot
import BDdGLeanFormalization.GeneralDegree.CubicAlternative.FrozenPilot
import BDdGLeanFormalization.GeneralDegree.CubicAlternative.EnhancedPilot
import BDdGLeanFormalization.GeneralDegree.CubicAlternative.EnhancedReplay
import BDdGLeanFormalization.GeneralDegree.CubicAlternative.Gr253Plans
import Mathlib.Tactic

open BDD.GeneralDegree BDD.GeneralDegree.CubicAlternative
open BDD.GeneralDegree.CubicAlternative.PacketData

set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

example : ordinaryPrefixCheck (allPlans[3]!) = true := by decide +kernel
example : ordinaryPeelCheck 3 4 allPlans[3]! allPlans[4]! = true := by decide +kernel
example : ordinaryPrefixCheck (allPlans[5]!) = true := by decide +kernel
example : ordinaryPeelCheck 5 6 allPlans[5]! allPlans[6]! = true := by decide +kernel
example : ordinaryPeelCheck 6 7 allPlans[6]! allPlans[7]! = true := by decide +kernel

example : ordinaryPeelCheck 3 4 allPlans[3]! { allPlans[4]! with x := 306 } = false := by decide +kernel
example : ordinaryPeelCheck 5 4 allPlans[5]! allPlans[4]! = false := by decide +kernel
example : ordinaryPrefixCheck { allPlans[3]! with seed := some 0 } = false := by decide +kernel
example : Terminal.pairedCore ⟨44,3,23,3289,[],.cone,true,0⟩ 321 0 2967 = false := by
  decide +kernel

example (h : BDD.Computations.ComputeOK) : fullGenericRank ℚ 4 49 8628 = 1906788 := gr5_49_8628_rank h
example (h : BDD.Computations.ComputeOK) : fullGenericRank ℚ 4 49 8629 = 1906884 := gr5_49_8629_rank h
example (h : BDD.Computations.ComputeOK) : fullGenericRank ℚ 5 29 3417 = 474963 := gr6_29_3417_rank h
example (h : BDD.Computations.ComputeOK) (r : ℕ) :
    fullGenericRank ℚ 4 49 r = min (221*r) 1906884 := gr5_49_profile h r

example : MixedPath.checkedTo gr5_49_paired_state
    (.terminal { gr5_49_paired_state with dual := false } (.paired 322 0 2967)) = false := by
  decide +kernel

open BDD.GeneralDegree.Multiway BDD.GeneralDegree.Multiway.Pilots

example : allGrouped.length = 247 := grouped_count
example {x : MixedState × List ℕ} (hx : x ∈ allGrouped) : CorrelatedAchieves ℚ x.1 :=
  allGrouped_achieves hx
example : CorrelatedAchieves ℚ grouped36Mixed := grouped36Mixed_achieves
example (h : BDD.Computations.ComputeOK) : CorrelatedAchieves ℚ synthetic_multi_3_T_true.state :=
  synthetic_multi_3_T_true_achieves h
example : Terminal.check grouped36Mixed (.groupedSquare [1,2,1,0,0]) = false :=
  grouped36_badAllocation
example : Terminal.check grouped36Mixed (.groupedSquare [1,1,1,0]) = false := by decide +kernel
example : checkSquarePacking 11 [⟨.two,1⟩] [0] = true := by decide +kernel
example : checkSquarePacking 11 [⟨.multi 4,1⟩] [0] = false := by decide +kernel
example : checkSquarePacking 11 [⟨.multi 4,0⟩] [0] = true := by decide +kernel

example (h : BDD.Computations.ComputeOK) : fullGenericRank ℚ 3 385 590981 = 901244960 :=
  gr4_385_590981_rank h

example :
    internalCubicSpec root_4_386_614352.leftPath.state ⟨602140,5231,0⟩ =
      some allPlans[1]!.spec := by decide +kernel

example :
    internalCubicSpec root_4_386_614352.rightPath.state ⟨0,18724,0⟩ =
      some allPlans[2]!.spec := by decide +kernel

example :
    internalCubicSpec root_4_386_614352.leftPath.state ⟨602141,5231,0⟩ ≠
      some allPlans[1]!.spec := by decide +kernel

example :
    (7246290 + 602140 * 4 + 3 * 1156 : ℕ) + 1718 = Nat.fast_choose 388 3 := by decide +kernel

example :
    ¬ ((7246290 + 602140 * 4 + 3 * 1156 : ℕ) + 1718 < Nat.fast_choose 388 3) := by decide +kernel

example (h : BDD.Computations.ComputeOK) :
    CubicMixedRank ((PairFamily.forward (K := ℚ) (s := 22) (by decide)).enhancement
      (forwardDirections (n := 344) (by decide))) 5910 1049 602140 9654850 :=
  plan8368 h

example : gr4_253_ordinary_indices.length = 34 := by decide +kernel
example (h : BDD.Computations.ComputeOK) {i : ℕ} (hi : i ∈ gr4_253_ordinary_indices) :
    OrdinaryCubicIndependent ℚ allPlans[i]!.spec.n allPlans[i]!.spec.a allPlans[i]!.spec.c
      allPlans[i]!.spec.b := gr4_253_ordinary_plans h hi

example (h : BDD.Computations.ComputeOK) : fullGenericRank ℚ 3 390 614352 = 949173615 :=
  gr4_390_614352_rank h
