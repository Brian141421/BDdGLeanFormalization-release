module

public import BDdGLeanFormalization.GeneralDegree.UnitSplitModel
public import BDdGLeanFormalization.GeneralDegree.UnitWitness
import Mathlib.Tactic

/-! # The exact motion-coordinate split of the enhanced degree-five orbit -/

open Module exteriorPower exteriorPower.Hyperplane

namespace BDD.GeneralDegree.DegreeFive
open UnitTransfer

@[expose] public section

universe u
variable {K H : Type u} [Field K] [CharZero K] [AddCommGroup H] [Module K H]
  [FiniteDimensional K H]

/-- The right piece contains the three radial lines and the transferred relation. -/
noncomputable def motionRight {k c : ℕ} (S : Configuration K H k c) :
    Submodule K (⋀[K]^(k+1) H) :=
  (⨆ i, powerPiece (S.planes i) (k+1)) ⊔ K ∙ S.relation 2

omit [CharZero K] in
theorem motionRight_finrank {k c : ℕ} (S : Configuration K H k c) :
    finrank K (motionRight S) = 4 := by
  rw [motionRight,Submodule.finrank_sup_span_singleton S.relation_outside,S.radial]

omit [CharZero K] [FiniteDimensional K H] in
theorem enhanced_motion_product {k c : ℕ} (S : Configuration K H k c) :
    S.enhanced = ((⨆ i, wedgePiece (S.planes i) (k+1)).prod (motionRight S)).map (join (k+1)) := by
  unfold Configuration.enhanced motionRight
  simp_rw [ordinary_inside_template, ← Submodule.map_iSup, iSup_prod_eq]
  have hmap : (K ∙ ((0,S.relation 2) : (⋀[K]^(k+2) H) × (⋀[K]^(k+1) H))).map (join (k+1)) =
      K ∙ join (k+1) (0,S.relation 2) := by rw [Submodule.map_span,Set.image_singleton]
  rw [← hmap, ← Submodule.map_sup]
  have hline : K ∙ ((0,S.relation 2) : (⋀[K]^(k+2) H) × (⋀[K]^(k+1) H)) =
      (⊥ : Submodule K (⋀[K]^(k+2) H)).prod (K ∙ S.relation 2) := by
    rw [← Submodule.map_inr, Submodule.map_span, Set.image_singleton]
    rfl
  rw [hline,Submodule.prod_sup_prod,sup_bot_eq]

set_option maxHeartbeats 800000 in
/-- An enhanced block splits into a continuing cone and a four-dimensional right orbit. -/
theorem enhanced_model (j : ℕ) (hd : finrank K H = j+8) :
    ∃ (L : Submodule K (⋀[K]^5 H)) (R : Submodule K (⋀[K]^4 H)),
      OrbitRelated (p := 5) (H := H) (V := ExteriorSquare.Coord K (5+(j+3))) L (templateAt K 5 (j+3) .cone) ∧
      OrbitRelated (p := 5) (H := H×K) (V := ExteriorSquare.Coord K (5+(j+4))) ((L.prod R).map (join (H := H) 4)) (templateAt K 5 (j+4) .enhanced) ∧
      finrank K R = 4 := by
  let J := Coordinates K (Fin 8 → K) (0+j)
  let S := extendedConfiguration K 0 j
  let L : Submodule K (⋀[K]^5 J) := ⨆ i, wedgePiece (S.planes i) 4
  let R : Submodule K (⋀[K]^4 J) := motionRight S
  let f : J ≃ₗ[K] H := LinearEquiv.ofFinrankEq _ _ (S.ambient.trans (by omega))
  have hp : OrbitRelated (p := 5) (H := J×K) (V := ExteriorSquare.Coord K (5+(j+4))) ((L.prod R).map (join (H := J) 4)) (templateAt K 5 (j+4) .enhanced) := by
    rw [← enhanced_motion_product S]
    exact enhanced_template_raw K 0 j
  refine ⟨moved L f,moved R f,?_,?_,?_⟩
  · exact (OrbitRelated.symm ⟨f,rfl⟩).trans (cone_template_raw K 0 j)
  · exact (OrbitRelated.symm ⟨_,join_product_transport f 4 L R⟩).trans hp
  · exact (moved_finrank R f).trans (motionRight_finrank S)

end
end BDD.GeneralDegree.DegreeFive
