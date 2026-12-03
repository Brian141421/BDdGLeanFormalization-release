module

public import BDdGLeanFormalization.GeneralDegree.FixedRectangular.Configuration
public import BDdGLeanFormalization.GeneralDegree.UnitOrbitTransport
public import BDdGLeanFormalization.ExteriorDuality
import Mathlib.Tactic

/-! Exact local exterior pieces before placing them in the common replay hyperplane. -/

open Module exteriorPower exteriorPower.Hyperplane

namespace BDD.GeneralDegree.FixedRectangular.Configuration

@[expose] public section

variable {K H : Type*} [Field K] [AddCommGroup H] [Module K H] [FiniteDimensional K H]
variable {k s c l : ℕ} (S : Configuration K H k s c l)

/-- A tangent block with a shared line splits as the actual cone and tangent sums. -/
theorem tangent_addCommonLine :
    (⨆ i, wedgePiece (S.addCommonLine.planes i) (k+1)) =
      ((⨆ i, wedgePiece (S.planes i) (k+1)).prod
        (⨆ i, wedgePiece (S.planes i) k)).map (join (k+1)) :=
  UnitTransfer.tangent_common_line k S.planes

/-- A cone block with a shared line has zero left contribution. -/
theorem cone_addCommonLine :
    (⨆ i, wedgePiece (S.addCommonLine.planes i) (k+2)) =
      ((⊥ : Submodule K (⋀[K]^(k+3) H)).prod
        (⨆ i, wedgePiece (S.planes i) (k+1))).map (join (k+2)) :=
  UnitTransfer.cone_common_line (k+1) S.planes fun i => (S.plane_dim i).le

variable (S : Configuration K H (k+1) s c l)

omit [FiniteDimensional K H] in
/-- Splitting an enhanced template along the motion itself leaves the
ordinary cone sum and the actual radial-plus-relation space. -/
theorem enhanced_motion_split :
    ∃ (P : Submodule K ((⋀[K]^(k+3) H) × (⋀[K]^(k+2) H))),
      P.map (join (k+2)) = S.enhanced ∧
      PureCone.leftTrace P = (⨆ i, wedgePiece (S.planes i) (k+2)) ∧
      PureCone.rightTrace P = S.radialExtra ∧
      finrank K (PureCone.leftTrace P) = (s+1)*c ∧
      finrank K (PureCone.rightTrace P) = s+1+l := by
  refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
  · exact Submodule.prod_comap_inl _ _
  · exact Submodule.prod_map_snd _ _
  · rw [PureCone.leftTrace, Submodule.prod_comap_inl, S.cone]
  · rw [PureCone.rightTrace, Submodule.prod_map_snd, radialExtra, S.radial_relation]

private theorem enhanced_eq_cone_sup :
    S.enhanced = (⨆ i, wedgePiece (S.addComplement.planes i) (k+2)) ⊔
      (⨆ j, K ∙ join (k+2) (0, S.relation j (Fin.last s))) := by
  have hp (A : Submodule K (⋀[K]^(k+3) H))
      (B C : Submodule K (⋀[K]^(k+2) H)) :
      A.prod (B ⊔ C) = A.prod B ⊔ (⊥ : Submodule K _).prod C := by
    rw [Submodule.prod_sup_prod, sup_bot_eq]
  rw [enhanced, radialExtra, hp, Submodule.map_sup]
  congr 1
  · rw [← iSup_prod_eq, Submodule.map_iSup]
    exact iSup_congr fun i => (ordinary_inside_template (k+2) (S.planes i)).symm
  · simp only [LinearMap.prod_eq_sup_map, Submodule.map_bot, bot_sup_eq,
      Submodule.span_range_eq_iSup, Submodule.map_iSup, Submodule.map_span,
      Set.image_singleton, LinearMap.inr_apply]

section Exchange

universe u
variable {L X : Type u} [Field L] [AddCommGroup X] [Module L X] [FiniteDimensional L X]
variable (R : Configuration L X (k+1) s c l)

/-- Every motion relation is transported by the same exchange of the
common coordinate and the motion coordinate. The common line therefore
removes the entire enhanced block from the left trace. -/
theorem enhanced_addCommonLine :
    R.addCommonLine.enhanced.map (exteriorPower.map (k+4) UnitTransfer.exchangeLines.toLinearMap) =
      ((⊥ : Submodule L (⋀[L]^(k+4) (X × L))).prod R.enhanced).map (join (k+3)) := by
  have hd (i : Fin (s+1)) : finrank L (R.addComplement.planes i) ≤ k+2 :=
    (R.addComplement.plane_dim i).le
  rw [enhanced_eq_cone_sup, Submodule.map_sup, Submodule.map_iSup, Submodule.map_iSup]
  simp only [addCommonLine, addComplement, Function.comp_apply, LinearMap.comp_apply,
    LinearMap.inr_apply, RankCertificate.map_wedgePiece_equiv, UnitTransfer.exchange_plane,
    Submodule.map_span, Set.image_singleton, UnitTransfer.exchange_motion]
  have hn (x : ⋀[L]^(k+4) ((X × L) × L)) : L ∙ (-x) = L ∙ x := by
    simpa only [neg_one_smul] using Submodule.span_singleton_smul_eq
      (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr (one_ne_zero : (1 : L) ≠ 0))) x
  simp only [hn]
  change (⨆ i, wedgePiece (outside (R.addComplement.planes i) 0) (k+2+1)) ⊔
    (⨆ j, L ∙ join (k+3) (0, join (k+2) (0, R.relation j (Fin.last s)))) = _
  rw [UnitTransfer.cone_common_line (k+2) R.addComplement.planes hd, enhanced_eq_cone_sup]
  simp only [LinearMap.prod_eq_sup_map, Submodule.map_bot, bot_sup_eq, Submodule.map_sup,
    Submodule.map_iSup, Submodule.map_span, Set.image_singleton]
  rfl

end Exchange

/-- Complement duality takes the whole tangent sum to the tangent sum of
the ordered annihilator tuple, retaining the same loss. -/
theorem dual_tangent_rank {d : ℕ} (S : Configuration K H k s (d+1) l)
    (vol : (⋀[K]^(finrank K H) H) ≃ₗ[K] K) :
    finrank K ↥(⨆ i, wedgePiece (S.planes i).dualAnnihilator d)+l =
      (s+1)*((k+1)*(d+1)+1) := by
  let e := complementDuality vol S.ambient.symm
  have hm : (⨆ i, wedgePiece (S.planes i) k).map e.toLinearMap =
      ⨆ i, wedgePiece (S.planes i).dualAnnihilator d := by
    rw [Submodule.map_iSup]
    exact iSup_congr fun i => map_tangent_complementDuality vol S.ambient.symm _ (S.plane_dim i)
  rw [← hm, e.finrank_map_eq]
  exact S.tangent

/-- In the dual tuple the cone sum is the complement image of the primal
cofactor sum. -/
theorem dual_cone_rank (S : Configuration K H k s c l)
    (vol : (⋀[K]^(finrank K H) H) ≃ₗ[K] K) :
    finrank K ↥(⨆ i, wedgePiece (S.planes i).dualAnnihilator c) = (k+1)*(s+1) := by
  have hd : k+(c+1) = finrank K H := by rw [S.ambient]; omega
  let e := complementDuality vol hd
  have hm : (⨆ i, powerPiece (S.planes i) k).map e.toLinearMap =
      ⨆ i, wedgePiece (S.planes i).dualAnnihilator c := by
    rw [Submodule.map_iSup]
    exact iSup_congr fun i => map_cofactor_complementDuality vol hd _ (S.plane_dim i)
  rw [← hm, e.finrank_map_eq]
  exact S.cofactor

end
end BDD.GeneralDegree.FixedRectangular.Configuration
