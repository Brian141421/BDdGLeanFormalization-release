module

public import BDdGLeanFormalization.GeneralDegree.UnitConfiguration
public import BDdGLeanFormalization.Rank.ExteriorSigns
import Mathlib.Tactic

/-! # Common-line projection of an actual enhanced unit block -/

open Module exteriorPower exteriorPower.Hyperplane

namespace BDD.GeneralDegree.UnitTransfer

@[expose] public section

universe u

variable {K H : Type u} [Field K] [AddCommGroup H] [Module K H]

/-- Exchange the common line and the motion coordinate. -/
def exchangeLines : ((H × K) × K) ≃ₗ[K] ((H × K) × K) where
  toFun x := ((x.1.1,x.2),x.1.2)
  invFun x := ((x.1.1,x.2),x.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Move a shared line past a complementary coordinate. -/
theorem exchange_plane (W : Submodule K H) :
    ((outside W 0).map (LinearMap.inl K (H × K) K)).map exchangeLines.toLinearMap =
      outside (W.map (LinearMap.inl K H K)) 0 := by
  simp only [outside, Submodule.map_sup, Submodule.map_span, Set.image_singleton,
    ← Submodule.map_comp]
  rfl

/-- Exchanging the two final exterior factors negates the double right component. -/
theorem exchange_motion (k : ℕ) (x : ⋀[K]^(k+1) H) :
    exteriorPower.map (k+3) exchangeLines.toLinearMap
      (join (k+2) (0, join (k+1) (0,x))) = -join (k+2) (0, join (k+1) (0,x)) := by
  apply Subtype.ext
  let i : H →ₗ[K] H × K := LinearMap.inl K H K
  let j : H × K →ₗ[K] (H × K) × K := LinearMap.inl K (H × K) K
  let e : ((H × K) × K) →ₗ[K] ((H × K) × K) := exchangeLines.toLinearMap
  simp only [coe_map, coe_join, includeAlgebra, Submodule.coe_zero, map_zero, zero_add,
    map_mul, ExteriorAlgebra.map_apply_ι, Submodule.coe_neg]
  change
    ExteriorAlgebra.map e (ExteriorAlgebra.map j (ExteriorAlgebra.map i x)) *
        ExteriorAlgebra.ι K (e (j (0,1))) * ExteriorAlgebra.ι K (e (0,1)) =
      -(ExteriorAlgebra.map j (ExteriorAlgebra.map i x) *
        ExteriorAlgebra.ι K (j (0,1)) * ExteriorAlgebra.ι K (0,1))
  have ei : e.comp (j.comp i) = j.comp i := rfl
  have he (y : ExteriorAlgebra K H) :
      ExteriorAlgebra.map e (ExteriorAlgebra.map j (ExteriorAlgebra.map i y)) =
        ExteriorAlgebra.map j (ExteriorAlgebra.map i y) := by
    change ((ExteriorAlgebra.map e).comp ((ExteriorAlgebra.map j).comp
      (ExteriorAlgebra.map i))) y = _
    rw [ExteriorAlgebra.map_comp_map, ExteriorAlgebra.map_comp_map, ei,
      ← ExteriorAlgebra.map_comp_map]
    rfl
  rw [he, show e (j (0,1)) = (0,1) from rfl, show e (0,1) = j (0,1) from rfl]
  rw [mul_assoc, mul_assoc,
    eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := K) (0,1) (j (0,1))), mul_neg]

variable [FiniteDimensional K H]

/-- Exact common-factor removal of the enhanced orbit template. The apparent
order of the two adjoined coordinates is corrected by one ambient swap.
The sign change is on the whole motion vector and leaves its line fixed. -/
theorem Configuration.enhanced_addCommonLine {k c : ℕ} (S : Configuration K H k c) :
    (S.addCommonLine.enhanced).map (exteriorPower.map (k+3) exchangeLines.toLinearMap) =
      ((⊥ : Submodule K (⋀[K]^(k+3) (H × K))).prod S.enhanced).map (join (k+2)) := by
  have hd (i : Fin 3) : finrank K ((S.planes i).map (LinearMap.inl K H K)) ≤ k+1 := by
    rw [← (Submodule.equivMapOfInjective _ LinearMap.inl_injective _).finrank_eq, S.degree]
  unfold Configuration.enhanced
  simp only [Configuration.addCommonLine, Function.comp_apply, LinearMap.comp_apply,
    LinearMap.inr_apply, Submodule.map_sup, Submodule.map_iSup, RankCertificate.map_wedgePiece_equiv,
    exchange_plane, Submodule.map_span, Set.image_singleton, exchange_motion]
  have hn (x : ⋀[K]^(k+3) ((H × K) × K)) : K ∙ (-x) = K ∙ x := by
    simpa only [neg_one_smul] using Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr (one_ne_zero : (1 : K) ≠ 0))) x
  rw [hn]
  exact enhanced_common_line (k+1) _ hd _

end

end BDD.GeneralDegree.UnitTransfer
