module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.MarkedPrefix
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.ProxyPrefix
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.PacketData.PilotRouting
import Mathlib.Tactic

namespace BDD.GeneralDegree.CubicAlternative

open PacketData Multiway Module exteriorPower

@[expose] public section

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
/-- The separated tangent-group frozen branch of the Gr(4,390) pilot. -/
theorem plan8369 {K : Type*} [Field K] [CharZero K] (hc : BDD.Computations.ComputeOK) :
    CubicMixedRank (cubicGroup (H := Fin 343 → K) (markedTangentPlanes K (s := 22) (by decide)))
      allPlans[2]!.spec.a allPlans[2]!.spec.c allPlans[2]!.spec.b allPlans[2]!.spec.nominal := by
  change CubicMixedRank (cubicGroup (H := Fin 343 → K) (markedTangentPlanes K (s := 22) (by decide)))
    6280 0 589326 9641492
  apply one_marked_tangent_prefix_of_computations hc (by decide) (by decide)
    (by rw [Nat.choose_eq_fast_choose]; decide +kernel)
    (by rw [Nat.choose_eq_fast_choose]; decide +kernel)

/-- The actual enhanced radial background, with all 22 motions in their
designated coordinate directions, occurs in the independent prefix of 8368. -/
theorem plan8368_prefix {K : Type*} [Field K] [CharZero K] (hc : BDD.Computations.ComputeOK) :
    CubicMixedRank ((PairFamily.forward (K := K) (s := 22) (by decide)).enhancement
      (forwardDirections (n := 344) (by decide))) 5910 1049 0 7246290 := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  let V := (Ax 22 → K) × (Fin 344 → K)
  let Q : Submodule K (⋀[K]^3 V) :=
    (PairFamily.forward (K := K) (by decide)).enhancement (forwardDirections (by decide))
  have hV : finrank K V = 388 := by
    simp [V,Module.finrank_prod,Module.finrank_fintype_fun_eq_card,Ax]
  let e : (Fin 388 → K) ≃ₗ[K] V := LinearEquiv.ofFinrankEq _ _ (by simp [hV])
  have hp := (ordinary_cubic_prefix_of_computations (K := K) hc
    (n := 388) (a := 5910+22) (c := 1049) (b := 0) (by decide)
    (by rw [Nat.choose_eq_fast_choose]; decide +kernel) (Or.inl rfl)).map_equiv e
  rw [Submodule.map_bot,← hV] at hp
  have hi := cubic_prefix_replacing_proxy (a := 5910) (c := 1049) (s := 22)
    (by rw [hV]; decide) (by rw [hV]; decide) Q hp
    (forward_enhanced_in_proxy_tangents (by decide) (by decide) (LinearEquiv.refl K V))
  have hQ : finrank K Q = 9416 := by
    change finrank K ((PairFamily.forward (K := K) (by decide : 1 ≤ 22)).enhancement
      (forwardDirections (by decide : 22 ≤ 344))) = _
    rw [PairFamily.enhancement_rank _ _ (forwardDirections_injective (by decide))]
    decide +kernel
  rwa [hQ,hV] at hi

end
end BDD.GeneralDegree.CubicAlternative
