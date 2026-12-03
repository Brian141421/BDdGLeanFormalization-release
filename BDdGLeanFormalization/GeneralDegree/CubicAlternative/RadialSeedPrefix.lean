module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.Gr43Plans
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.EnhancedPilot
import Mathlib.Tactic

open Module exteriorPower ExteriorSquare

namespace BDD.GeneralDegree.CubicAlternative

open PacketData Multiway

@[expose] public section

/-- The actual whole forward radial group on its ordered independent pairs. -/
noncomputable def forwardRadialGroup (K : Type*) [Field K] {s : ℕ} (hs : 1 ≤ s) (m : ℕ) :
    Submodule K (⋀[K]^3 ((Ax s → K) × (Fin m → K))) :=
  ⨆ i, wedgePiece (((forwardTuple K hs).withComplement m).planes i) 2

/-- Replace designated tangent proxies by one unenhanced radial group,
then extend with ordinary cofactors while fixing the pair support. -/
theorem forward_radial_frozen_prefix {K : Type*} [Field K] [Infinite K] {s m a c b R : ℕ}
    (hs : 1 ≤ s) (hm : s ≤ m) (hm4 : 4 ≤ m)
    (hp : OrdinaryCubicIndependent K (2*s+m) (a+s) c 0)
    (hr : R = s*(s*2-2+m)+ordinaryCubicNominal (2*s+m) a c 0)
    (hcut : R+(b-1)*4+3*(3*(2*s+m)-8) < (2*s+m).choose 3) :
    CubicMixedRank (forwardRadialGroup K hs m) a c b (R+4*b) := by
  let H := Ax s → K
  let V := Fin m → K
  let Q := forwardRadialGroup K hs m
  have hd : finrank K (H × V) = 2*s+m := by
    simp [H,V,Module.finrank_prod,Module.finrank_fintype_fun_eq_card,Ax]
    omega
  let e : (Fin (2*s+m) → K) ≃ₗ[K] H × V :=
    LinearEquiv.ofFinrankEq _ _ ((finrank_coord _ _).trans hd.symm)
  have h := hp.map_equiv e
  rw [Submodule.map_bot,← hd] at h
  have he := forward_enhanced_in_proxy_tangents hs hm (LinearEquiv.refl K (H × V))
  have hp' := cubic_prefix_replacing_proxy (a := a) (c := c) (s := s)
    (show 6 ≤ finrank K (H × V) by omega) (show 3*s ≤ finrank K (H × V) by omega) Q h (by
      intro w hw
      obtain ⟨g,hg⟩ := he w hw
      refine ⟨g,(Submodule.map_mono ?_).trans hg⟩
      exact le_sup_left)
  have hQ : finrank K Q = s*(s*2-2+m) := ((forwardTuple K hs).withComplement m).cone
  rw [hQ,hd,← hr] at hp'
  have hstable : InvariantSubmodule.Stable (pointwiseAction K H V 3) Q := by
    change InvariantSubmodule.Stable (pointwiseAction K H V 3)
      (⨆ i, wedgePiece (((forwardTuple K hs).withComplement m).planes i) 2)
    simp only [RankedTuple.withComplement_planes]
    exact stable_group_cubic (forwardTuple K hs).planes
  have hQt : Q ≠ ⊤ := by
    intro hq
    rw [hq,finrank_top,exteriorPower.finrank_eq,hd] at hQ
    omega
  have hV : finrank K V = m := finrank_coord K _
  apply cubic_fixed_background_extension Q hstable hQt
    (show 6 ≤ finrank K (H × V) by omega) (show 4 ≤ finrank K V by omega) hp'
  exact Or.inr (by rw [hd]; exact Nat.mul_comm 3 _ ▸ hcut)

set_option maxRecDepth 65536 in
/-- The ordinary seed 22 gives the actual radial prefix and all its
cofactor slots in source 8716. -/
theorem plan8716 {K : Type*} [Field K] [CharZero K] (hs : SeedRankOK (22 : Fin 54)) :
    CubicMixedRank (forwardRadialGroup K (s := 3) (by decide) 32) allPlans[87]!.spec.a
      allPlans[87]!.spec.c allPlans[87]!.spec.b allPlans[87]!.spec.nominal := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hp : OrdinaryCubicIndependent K 38 57 33 0 :=
    ordinary_seed_cover_of_rank 22 hs (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change CubicMixedRank _ 54 33 243 7992
  exact forward_radial_frozen_prefix (s := 3) (m := 32) (a := 54) (c := 33)
    (b := 243) (R := 7020) (by decide) (by decide) (by decide) hp (by decide +kernel)
    (by rw [Nat.choose_eq_fast_choose]; decide +kernel)

end
end BDD.GeneralDegree.CubicAlternative
