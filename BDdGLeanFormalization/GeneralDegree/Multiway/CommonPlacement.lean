module

public import BDdGLeanFormalization.GeneralDegree.Multiway.RootTraces
public import BDdGLeanFormalization.GeneralDegree.Multiway.CommonSplit
import Mathlib.Tactic

/-! Permute the new common coordinate past the entire complement factor. -/

open Module exteriorPower exteriorPower.Hyperplane
open scoped Pointwise

namespace BDD.GeneralDegree.Multiway

open FixedRectangular

@[expose] public section

universe u
variable {K H V : Type u} [Field K] [AddCommGroup H] [Module K H]
    [AddCommGroup V] [Module K V]

/-- Move the final common axis to the common factor without changing any
complement coordinates. -/
def insertCommonFactor : ((H × V) × K) ≃ₗ[K] ((H × K) × V) :=
  (LinearEquiv.prodAssoc K H V K).trans
    (((LinearEquiv.refl K H).prodCongr (LinearEquiv.prodComm K V K)).trans
      (LinearEquiv.prodAssoc K H K V).symm)

theorem insertCommonFactor_planes (W : Submodule K H) :
    (outside (W.map (LinearMap.inl K H V)) 0).map insertCommonFactor.toLinearMap =
      (outside W 0).map (LinearMap.inl K (H×K) V) := by
  simp only [outside,Submodule.map_sup,Submodule.map_span,Set.image_singleton,
    ← Submodule.map_comp]
  congr 1

variable [FiniteDimensional K H]

namespace RankedTuple

variable {s k c : ℕ} (S : RankedTuple K H s k c)

theorem withComplement_common_planes (n : ℕ) (i : Fin s) :
    (((S.withComplement n).addCommon).planes i).map insertCommonFactor.toLinearMap =
      ((S.addCommon).withComplement n).planes i := by
  change (outside ((S.withComplement n).planes i) 0).map _ = _
  rw [RankedTuple.withComplement_planes, RankedTuple.withComplement_planes]
  exact insertCommonFactor_planes _

/-- Exact tangent product in the ambient with the canonical common and
complementary factors. -/
theorem tangent_common_placement (n : ℕ) :
    (((⨆ i, wedgePiece ((S.withComplement n).planes i) (k+1)).prod
      (⨆ i, wedgePiece ((S.withComplement n).planes i) k)).map (join (k+1))).map
        (exteriorPower.map (k+2) insertCommonFactor.toLinearMap) =
      ⨆ i, wedgePiece ((S.addCommon.withComplement n).planes i) (k+1) := by
  rw [← (S.withComplement n).common_tangent_product,Submodule.map_iSup]
  exact iSup_congr fun i => (RankCertificate.map_wedgePiece_equiv _ _ _).trans
    (congrArg (fun W => wedgePiece W (k+1)) (S.withComplement_common_planes n i))

/-- Exact cone product in the ambient with the canonical common and
complementary factors. -/
theorem cone_common_placement (n : ℕ) :
    (((⊥ : Submodule K (⋀[K]^(k+3) (H × (Fin n → K)))).prod
      (⨆ i, wedgePiece ((S.withComplement n).planes i) (k+1))).map (join (k+2))).map
        (exteriorPower.map (k+3) insertCommonFactor.toLinearMap) =
      ⨆ i, wedgePiece ((S.addCommon.withComplement n).planes i) (k+2) := by
  rw [← (S.withComplement n).common_cone_product,Submodule.map_iSup]
  exact iSup_congr fun i => (RankCertificate.map_wedgePiece_equiv _ _ _).trans
    (congrArg (fun W => wedgePiece W (k+2)) (S.withComplement_common_planes n i))

end RankedTuple
namespace PairFamily

variable {s k c n : ℕ} {S : RankedTuple K H s k c} (P : PairFamily S)
    (v : Fin s → Fin n → K)

omit [FiniteDimensional K H] in
private theorem wedge_common_motion (x : ⋀[K]^(k+1) H) (v : Fin n → K) :
    exteriorPower.map (k+3) (insertCommonFactor (K := K) (H := H)).toLinearMap
      (join (k+2) (0, wedgeRight (k+1) (0,v)
        (exteriorPower.map (k+1) (LinearMap.inl K H _) x))) =
      -wedgeRight (k+2) (0,v) (exteriorPower.map (k+2) (LinearMap.inl K (H×K) _)
        (join (k+1) (0,x))) := by
  apply Subtype.ext
  simp only [coe_map,coe_join,coe_wedgeRight,ZeroMemClass.coe_zero,map_zero,zero_add,
    map_mul,ExteriorAlgebra.map_apply_ι,includeAlgebra,NegMemClass.coe_neg]
  simp only [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
  have hswap := eq_neg_of_add_eq_zero_left
    (ExteriorAlgebra.ι_add_mul_swap (R := K)
      (((0,0),v) : (H×K) × (Fin n → K)) ((0,1),0))
  change _ * ExteriorAlgebra.ι K ((0,0),v) * ExteriorAlgebra.ι K ((0,1),0) =
    -(_ * ExteriorAlgebra.ι K ((0,1),0) * ExteriorAlgebra.ι K ((0,0),v))
  rw [mul_assoc,hswap,mul_neg,mul_assoc]
  rfl

/-- Each transferred vector acquires the same sign when the common axis
passes the motion axis. The transfer subspace itself is preserved. -/
theorem transfer_common_placement (a : CrossPair s) :
    exteriorPower.map (k+3) (insertCommonFactor (K := K) (H := H)).toLinearMap
      (join (k+2) (0,P.transfer v a)) = -(P.addCommon.transfer v a) := by
  unfold transfer
  have hsub (x y : ⋀[K]^(k+2) (H × (Fin n → K))) :
      ((0,x-y) : (⋀[K]^(k+3) (H × (Fin n → K))) × (⋀[K]^(k+2) (H × (Fin n → K)))) =
        (0,x)-(0,y) := by rw [Prod.sub_def,sub_zero]
  rw [hsub,map_sub,map_sub,wedge_common_motion,wedge_common_motion]
  change -_ - -_ = -(_ - _)
  abel

/-- The enhancement carries the common axis as a whole. The left split
piece is zero and the right piece is the actual preceding enhancement. -/
theorem enhanced_common_placement :
    (((⊥ : Submodule K (⋀[K]^(k+3) (H × (Fin n → K)))).prod
      (P.enhancement v)).map (join (k+2))).map
        (exteriorPower.map (k+3) insertCommonFactor.toLinearMap) =
      P.addCommon.enhancement v := by
  let g := (exteriorPower.map (k+3) (insertCommonFactor (K := K) (H := H) (V := Fin n → K)).toLinearMap).comp
    ((join (k+2)).comp (LinearMap.inr K _ _))
  have hprod (A : Submodule K (⋀[K]^(k+2) (H × (Fin n → K)))) :
      (⊥ : Submodule K (⋀[K]^(k+3) (H × (Fin n → K)))).prod A =
        A.map (LinearMap.inr K _ _) := by
    ext x
    constructor
    · rintro ⟨hl,hr⟩
      have hz : x.1 = 0 := by simpa using hl
      exact ⟨x.2,hr,Prod.ext hz.symm rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨Submodule.zero_mem _,hx⟩
  rw [hprod,← Submodule.map_comp,← Submodule.map_comp,LinearMap.comp_assoc]
  change (P.enhancement v).map g = _
  unfold enhancement
  rw [Submodule.map_sup]
  congr 1
  · dsimp only [g]
    rw [Submodule.map_comp,Submodule.map_comp,← hprod]
    exact S.cone_common_placement n
  · rw [Submodule.map_span, ← Set.range_comp]
    have h : Set.range (g ∘ P.transfer v) = -(Set.range (P.addCommon.transfer v)) := by
      rw [← Set.image_neg_eq_neg,← Set.range_comp]
      congr 1
      exact funext (P.transfer_common_placement v)
    rw [h,Submodule.span_neg]

end PairFamily

end
end BDD.GeneralDegree.Multiway
