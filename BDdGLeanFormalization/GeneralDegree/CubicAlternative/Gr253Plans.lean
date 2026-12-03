module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.OrdinaryPilots
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.EnhancedPilot
import Mathlib.Tactic

namespace BDD.GeneralDegree.CubicAlternative

open PacketData Multiway

@[expose] public section

set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

/-- The exact 34 block-free plan indices for the selected Gr(4,253) route. -/
def gr4_253_ordinary_indices : List Nat := List.range' 155 34

theorem gr4_253_ordinary_checked :
    gr4_253_ordinary_indices.all (fun i => ordinaryPrefixCheck allPlans[i]!) = true := by
  decide +kernel

/-- All 34 ordinary cubic right prefixes for the selected Gr(4,253) route. -/
theorem gr4_253_ordinary_plans {K : Type*} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) {i : ℕ} (hi : i ∈ gr4_253_ordinary_indices) :
    OrdinaryCubicIndependent K allPlans[i]!.spec.n allPlans[i]!.spec.a allPlans[i]!.spec.c
      allPlans[i]!.spec.b :=
  ordinaryPrefixCheck_sound hc (List.all_eq_true.mp gr4_253_ordinary_checked _ hi)

/-- Source 12635, the actual enhanced radial background at the first left split. -/
theorem plan12635 {K : Type*} [Field K] [CharZero K] (hc : BDD.Computations.ComputeOK) :
    CubicMixedRank ((PairFamily.forward (K := K) (s := 15) (by decide)).enhancement
      (forwardDirections (n := 221) (by decide)))
      allPlans[154]!.spec.a allPlans[154]!.spec.c allPlans[154]!.spec.b allPlans[154]!.spec.nominal := by
  change CubicMixedRank _ 2547 209 162006 2601735
  exact forward_enhanced_frozen_of_computations hc (a := 2547) (c := 209) (b := 162006)
    (R := 1953711) (s := 15) (m := 206) (by decide) (by decide) (by decide)
    (by rw [Nat.choose_eq_fast_choose]; decide +kernel) (by decide +kernel)
    (by rw [Nat.choose_eq_fast_choose]; decide +kernel)

/-- Source 12670, the frozen tangent-group right background for Gr(4,253). -/
theorem plan12670 {K : Type*} [Field K] [CharZero K] (hc : BDD.Computations.ComputeOK) :
    CubicMixedRank (cubicGroup (H := Fin 220 → K) (markedTangentPlanes K (s := 15) (by decide)))
      allPlans[189]!.spec.a allPlans[189]!.spec.c allPlans[189]!.spec.b allPlans[189]!.spec.nominal := by
  change CubicMixedRank (cubicGroup (H := Fin 220 → K) (markedTangentPlanes K (s := 15) (by decide)))
    2628 1 156904 2596480
  apply one_marked_tangent_prefix_of_computations hc (by decide) (by decide)
    (by rw [Nat.choose_eq_fast_choose]; decide +kernel)
    (by rw [Nat.choose_eq_fast_choose]; decide +kernel)

end
end BDD.GeneralDegree.CubicAlternative
