import BDdGLeanFormalization.GeneralDegree.CubicAlternative.Gr253Replay
import BDdGLeanFormalization.GeneralDegree.CubicAlternative.Gr40Replay
import BDdGLeanFormalization.GeneralDegree.CubicAlternative.Gr43OrdinaryReplay
import BDdGLeanFormalization.GeneralDegree.CubicAlternative.RadialSeedPrefix
import BDdGLeanFormalization.GeneralDegree.CubicAlternative.ReverseSeed
import BDdGLeanFormalization.GeneralDegree.CubicAlternative.SingleCommonLine

open BDD.GeneralDegree BDD.GeneralDegree.CubicAlternative BDD.GeneralDegree.Multiway
open BDD.GeneralDegree.CubicAlternative.PacketData

set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

example : gr4_253_left_annotations.length = 34 := by decide +kernel

example : ordinaryAnnotatedCheck eligible253 gr4_253_left_annotations gr4_253_left_suffix 1 = true :=
  gr4_253_left_checked

example : ordinaryAnnotatedCheck eligible253
    (gr4_253_left_annotations.map fun l => if l.index = 43 then { l with plan := 156 } else l)
    gr4_253_left_suffix 1 = false := by decide +kernel

example : (⟨162006,2420,0⟩ : InternalStep).checkCore
    {root_4_249_167197.leftPath.state with offset := -30} = none := by decide +kernel

example (hc : BDD.Computations.ComputeOK) : fullGenericRank ℚ 3 253 167197 = 166695375 :=
  gr4_253_167197_rank hc

example : gr4_40PlanIndices.length = 70 := by decide +kernel
example : root_4_36_630.links.length + root_4_36_631.links.length = 52 := by decide +kernel
example : ordinaryRootSeedDeps root_4_36_630 = [0,1,2,3,5,6,7,8,9,10,11,12,14,15,16,19] :=
  gr4_40_root630_seed_deps
example : ordinaryRootSeedDeps root_4_36_631 = [0,1,2,3,5,6,7,8,9,10,11,12,14,15,16,19] :=
  gr4_40_root631_seed_deps
example : ordinarySeedNodeCheck allPlans[11]! (19 : Fin 54) = true := by decide +kernel
example : ordinarySeedNodeCheck allPlans[67]! (1 : Fin 54) = true := by decide +kernel
example : ordinarySeedNodeCheck allPlans[63]! (0 : Fin 54) = true := by decide +kernel
example : ordinarySeedNodeCheck { allPlans[17]! with extension := [[4,212,5181,91,0]] } (16 : Fin 54) =
    false := by decide +kernel
example : ordinarySeedNodeCheck { allPlans[11]! with seed := some 52 } (52 : Fin 54) =
    false := by decide +kernel
example : ordinarySeedNodeCheck { allPlans[67]! with spec := ⟨14,9,9,0,[]⟩ } (1 : Fin 54) =
    false := by decide +kernel
example : ordinaryPeelCheck 12 13 allPlans[12]! { allPlans[13]! with x := 132 } = false :=
  by decide +kernel

example : ordinaryPairedOverrideCheck eligible40 ⟨4,11,5,95,[],.cone,false,0⟩ (.paired 86 0 9)
    ⟨true,24,true,67⟩ = true := by decide +kernel
example : ordinaryPairedOverrideCheck eligible40 ⟨4,11,5,95,[],.cone,false,0⟩ (.paired 85 0 10)
    ⟨true,24,true,67⟩ = false := by decide +kernel
example : ordinaryPairedOverrideCheck eligible40 ⟨4,11,5,95,[],.cone,false,0⟩ (.paired 86 1 7)
    ⟨true,24,true,67⟩ = false := by decide +kernel
example (hc : BDD.Computations.ComputeOK) (hs : SeedRankOK (1 : Fin 54)) :
    CorrelatedAchieves ℚ ⟨4,11,5,95,[],.cone,false,0⟩ :=
  paired_zero_direct_achieves (beta := 86) (c := 9) hc rfl (by decide +kernel)
    (ordinary_seed_node_sound (p := allPlans[67]!) (i := (1 : Fin 54)) (by decide +kernel) hs)

example (hc : BDD.Computations.ComputeOK) (hs : SeedsOK gr4_40SeedIds) :
    fullGenericRank ℚ 3 40 630 = 91350 := gr4_40_630_rank hc hs
example (hc : BDD.Computations.ComputeOK) (hs : SeedsOK gr4_40SeedIds) :
    fullGenericRank ℚ 3 40 631 = 91390 := gr4_40_631_rank hc hs
example (hc : BDD.Computations.ComputeOK) (hs : SeedsOK gr4_40SeedIds) (r : ℕ) :
    fullGenericRank ℚ 3 40 r = min (145*r) 91390 := gr4_40_profile hc hs r

example : gr4_43NewOrdinaryIndices.length = 9 := by decide +kernel
example : gr4_43RightSuffixLinks.length = 26 := by decide +kernel
example : ordinaryAnnotatedCheck eligible43Ordinary
    (gr4_43RightSuffixLinks.map fun l => if l.index = 2 then { l with plan := 87 } else l)
    gr4_43RightSuffix 2 = false := by decide +kernel
example (hc : BDD.Computations.ComputeOK) (hs : SeedsOK gr4_43SeedIds) :
    CorrelatedAchieves ℚ gr4_43RightSuffix.state := gr4_43_right_suffix hc hs
example (hs : SeedRankOK (52 : Fin 54)) :
    CubicMixedRank (reverse3SeedSpace ℚ) 72 1 535 10483 := plan8710 hs
example (hs : SeedRankOK (22 : Fin 54)) :
    CubicMixedRank (forwardRadialGroup ℚ (s := 3) (by decide) 32) 54 33 243 7992 := plan8716 hs
example (hc : BDD.Computations.ComputeOK) :
    CubicMixedRank (transverseTangentGroup (coordinatePairPlanes ℚ (s := 3) (n := 37) (by decide)))
      64 8 115 7838 := plan8712 hc
