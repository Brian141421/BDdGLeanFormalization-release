module

public import BDdGLeanFormalization.DownwardIndependence
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Product
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Ambient extension in exterior powers
-/

open Module
open scoped TensorProduct

namespace exteriorPower

variable {K V W I : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- The degree-`q` extension spanned by products of included elements of `C d`
and included degree-`e` elements of the new space, with `d + e = q`. -/
@[expose] public def ambientExtension (W : Type*) [AddCommGroup W] [Module K W] (q : ℕ)
    (C : (d : ℕ) → Submodule K (⋀[K]^d V)) : Submodule K (⋀[K]^q (V × W)) :=
  Submodule.span K {z | ∃ d e, d + e = q ∧
    ∃ x ∈ C d, ∃ y : ⋀[K]^e W, (z : ExteriorAlgebra K (V × W)) =
      ExteriorAlgebra.map (LinearMap.inl K V W) (x : ExteriorAlgebra K V) *
      ExteriorAlgebra.map (LinearMap.inr K V W) (y : ExteriorAlgebra K W)}

/-- The canonical graded wedge of included factors belongs to the extension. -/
public theorem wedge_map_mem_ambientExtension {d e : ℕ}
    {C : (a : ℕ) → Submodule K (⋀[K]^a V)} {x : ⋀[K]^d V} (hx : x ∈ C d)
    (y : ⋀[K]^e W) :
    wedge K (V × W) d e (map d (LinearMap.inl K V W) x)
      (map e (LinearMap.inr K V W) y) ∈ ambientExtension W (d + e) C := by
  apply Submodule.subset_span
  refine ⟨d, e, rfl, x, hx, y, ?_⟩
  simp only [wedge, DirectSum.gMulLHom_apply_apply, SetLike.coe_gMul, coe_map]

/-- Exterior coordinates of a homogeneous vector vanish in every other degree. -/
private theorem repr_eq_zero_of_card_ne {ι : Type*} [LinearOrder ι]
    (b : Basis ι K W) {e : ℕ} {s : Finset ι} (hs : s.card ≠ e) (y : ⋀[K]^e W) :
    b.ExteriorAlgebra.repr (y : ExteriorAlgebra K W) s = 0 := by
  have h : (b.ExteriorAlgebra.coord s).comp (⋀[K]^e W).subtype = 0 := by
    apply (b.exteriorPower e).ext
    intro t
    change b.ExteriorAlgebra.repr ((b.exteriorPower e t : ⋀[K]^e W) : ExteriorAlgebra K W) s = 0
    rw [← ExteriorAlgebra.basis_eq_coe_basis]
    have hts : (t : Finset ι) ≠ s := fun h => hs (h ▸ Set.powersetCard.card_eq t)
    simp [hts]
  exact LinearMap.congr_fun h y

/-- Degreewise independent families remain independent after concrete exterior extension. -/
public theorem iSupIndep_ambientExtension [FiniteDimensional K W] {q : ℕ}
    {C : (d : ℕ) → I → Submodule K (⋀[K]^d V)}
    (hC : ∀ d ≤ q, iSupIndep (C d)) :
    iSupIndep (fun i => ambientExtension W q fun d => C d i) := by
  let b := finBasis K W
  let E := (ExteriorAlgebra.prodEquivTensor K V W).toLinearEquiv ≪≫ₗ
    (GradedTensorProduct.of K (fun d => ⋀[K]^d V) (fun e => ⋀[K]^e W)).symm ≪≫ₗ
    TensorProduct.equivFinsuppOfBasisRight (M := ExteriorAlgebra K V) b.ExteriorAlgebra
  let L (s : Finset (Fin (finrank K W))) : (⋀[K]^q (V × W)) →ₗ[K] ExteriorAlgebra K V :=
    (Finsupp.lapply s).comp (E.toLinearMap.comp (⋀[K]^q (V × W)).subtype)
  -- A nonzero coefficient at `s` can only come from V-degree `q - s.card`.
  let S (s : Finset (Fin (finrank K W))) (i : I) : Submodule K (ExteriorAlgebra K V) :=
    (C (q - s.card) i).map (⋀[K]^(q - s.card) V).subtype
  refine iSupIndep.of_iInf_ker_eq_bot (S := S) L (fun s => ?_) (fun s i => ?_) ?_
  · exact LinearMap.iSupIndep_map _ Subtype.val_injective (hC _ (Nat.sub_le _ _))
  · rw [Submodule.map_le_iff_le_comap, ambientExtension, Submodule.span_le]
    rintro z ⟨d, e, hde, x, hx, y, hz⟩
    change L s z ∈ S s i
    have hp :
        (ExteriorAlgebra.prodEquivTensor K V W) (z : ExteriorAlgebra K (V × W)) =
          ((x : ExteriorAlgebra K V) ᵍ⊗ₜ[K] (y : ExteriorAlgebra K W)) := by
      rw [hz, ← ExteriorAlgebra.prodEquivTensor_symm_tmul, AlgEquiv.apply_symm_apply]
    change TensorProduct.equivFinsuppOfBasisRight b.ExteriorAlgebra
      ((GradedTensorProduct.of K _ _).symm
        ((ExteriorAlgebra.prodEquivTensor K V W) (z : ExteriorAlgebra K (V × W)))) s ∈ S s i
    rw [hp, GradedTensorProduct.of_symm_of, TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply]
    by_cases hs : s.card = e
    · have hd : q - s.card = d := by omega
      change _ ∈ (C (q - s.card) i).map (⋀[K]^(q - s.card) V).subtype
      rw [hd]
      exact Submodule.smul_mem _ _ (Submodule.mem_map_of_mem hx)
    · rw [repr_eq_zero_of_card_ne b hs, zero_smul]
      exact (S s i).zero_mem
  · apply eq_bot_iff.mpr
    intro z hz
    rw [Submodule.mem_bot]
    apply Subtype.ext
    apply E.injective
    ext s
    change (E (z : ExteriorAlgebra K (V × W))) s = (E 0) s
    rw [map_zero, Finsupp.zero_apply]
    exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hz s)

/-- In the stable range, independence in degree `q` propagates to the ambient extension
of a family closed under right exterior multiplication. -/
public theorem iSupIndep_ambientExtension_of_wedge_closed
    [FiniteDimensional K V] [FiniteDimensional K W] {q : ℕ}
    {C : (d : ℕ) → I → Submodule K (⋀[K]^d V)}
    (hq : q ≤ finrank K V) (hC : iSupIndep (C q))
    (hmap : ∀ a b i, ∀ x ∈ C a i, ∀ y, wedge K V a b x y ∈ C (a + b) i) :
    iSupIndep (fun i => ambientExtension W q fun d => C d i) :=
  iSupIndep_ambientExtension (fun _ hd => iSupIndep_of_wedge_closed C hd hq hC hmap)

end exteriorPower
