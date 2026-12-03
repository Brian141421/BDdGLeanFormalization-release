module

public import BDdGLeanFormalization.ExteriorFiltration
public import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing

/-!
# Complement duality in exterior powers
-/

open Module Set Set.powersetCard
open scoped Classical

namespace exteriorPower

@[expose] public section

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- Wedge with a complementary exterior power, evaluate the fixed volume, and
use the exterior pairing to express the result in the exterior power of the dual. -/
noncomputable def complementDuality
    (vol : (⋀[K]^(finrank K V) V) ≃ₗ[K] K) {q d : ℕ} (h : q+d = finrank K V) :
    (⋀[K]^q V) ≃ₗ[K] (⋀[K]^d (Dual K V)) :=
  (wedgePairing vol h).toPerfPair.trans
    (LinearEquiv.ofBijective _ (bijective_pairingDual (R := K) V (n := d))).symm

theorem pairingDual_complementDuality
    (vol : (⋀[K]^(finrank K V) V) ≃ₗ[K] K) {q d : ℕ} (h : q+d = finrank K V)
    (x : ⋀[K]^q V) (y : ⋀[K]^d V) :
    pairingDual K V d (complementDuality vol h x) y = wedgePairing vol h x y := by
  change (LinearEquiv.ofBijective (pairingDual K V d) (bijective_pairingDual K V d))
    ((LinearEquiv.ofBijective (pairingDual K V d) (bijective_pairingDual K V d)).symm ((wedgePairing vol h).toPerfPair x)) y = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

variable [LinearOrder ι] [Fintype ι]

/-- A basis monomial goes to its signed complementary dual monomial, scaled by
the chosen volume of the ordered full basis. -/
theorem complementDuality_basis (b : Basis ι K V)
    (vol : (⋀[K]^(finrank K V) V) ≃ₗ[K] K) {q d : ℕ} (h : q+d = finrank K V)
    (hι : d+q = Fintype.card ι) (s : powersetCard ι q) :
    complementDuality vol h (b.exteriorPower q s) =
      vol b.topVector • (powersetCard.sign s • b.dualBasis.exteriorPower d (powersetCard.compl hι s)) := by
  apply (bijective_pairingDual (R := K) V (n := d)).injective
  have he : pairingDual K V d (complementDuality vol h (b.exteriorPower q s)) =
      wedgePairing vol h (b.exteriorPower q s) := by
    apply LinearMap.ext
    intro y
    exact pairingDual_complementDuality vol h _ y
  rw [he, map_smul, map_zsmul_unit, pairingDual_apply_dualBasis_exteriorPower,
    wedgePairing_eq_apply_topVector_smul vol h b]
  simp only [LinearMap.smul_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply, Basis.repr_self,
    Basis.repr_symm_single, one_smul, Basis.groupSMul_apply]
  congr 1
  change powersetCard.sign s • ((b.exteriorPower d).dualBasis.reindex _) s = _
  rw [Basis.reindex_apply, powersetCard.compl_symm]

omit [FiniteDimensional K V] in
theorem coordinateSpan_dualAnnihilator (b : Basis ι K V) (J : Set ι) :
    (coordinateSpan b J).dualAnnihilator = coordinateSpan b.dualBasis Jᶜ := by
  ext f
  change f ∈ (Submodule.span K (b '' J)).dualAnnihilator ↔
    f ∈ Submodule.span K (b.dualBasis '' Jᶜ)
  rw [Basis.mem_span_image]
  constructor
  · intro hf i hi hJ
    rw [Finset.mem_coe, Finsupp.mem_support_iff, Basis.dualBasis_repr] at hi
    exact hi ((Submodule.mem_dualAnnihilator f).mp hf _ (Submodule.subset_span ⟨i, hJ, rfl⟩))
  · intro hf
    change f ∈ ((Submodule.span K (b '' J)).dualAnnihilator : Set (Dual K V))
    rw [Submodule.coe_dualAnnihilator_span]
    rintro _ ⟨i, hi, rfl⟩
    change f (b i) = 0
    rw [← Basis.dualBasis_repr]
    by_contra hn
    exact (hf (Finsupp.mem_support_iff.mpr hn)) hi

/-- Taking the complementary support exchanges the two filtration inequalities. -/
private theorem threshold_compl (J : Set ι) {q d : ℕ} (hι : d+q = Fintype.card ι)
    (a : ℕ) (s : powersetCard ι q) :
    a ≤ supportCount s.val J ↔
      d + a - supportCount Finset.univ J ≤
        supportCount (powersetCard.compl hι s).val Jᶜ := by
  let t := (powersetCard.compl hι s).val
  have ht : t.card = d := (powersetCard.compl hι s).property
  have htc : t = s.valᶜ := rfl
  have hu : supportCount t J + supportCount s.val J = supportCount Finset.univ J := by
    unfold supportCount
    have hdis : Disjoint
        (@Finset.filter ι (· ∈ J) (Classical.decPred _) t)
        (@Finset.filter ι (· ∈ J) (Classical.decPred _) s.val) := by
      refine Finset.disjoint_left.mpr ?_
      intro i hi hsi
      rw [htc] at hi
      exact (Finset.mem_compl.mp (Finset.mem_filter.mp hi).1) (Finset.mem_filter.mp hsi).1
    rw [← Finset.card_union_of_disjoint hdis]
    congr 1
    ext i
    by_cases hi : i ∈ s.val <;> simp [htc, hi]
  have hd : supportCount t J + supportCount t Jᶜ = t.card := by
    let : DecidablePred (· ∈ Jᶜ) := Classical.decPred _
    unfold supportCount
    have hdis : Disjoint
        (@Finset.filter ι (· ∈ J) (Classical.decPred _) t)
        (@Finset.filter ι (· ∈ Jᶜ) (Classical.decPred _) t) := by
      refine Finset.disjoint_left.mpr ?_
      intro i hi hj
      exact (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hi).2
    rw [← Finset.card_union_of_disjoint hdis]
    congr 1
    ext i
    by_cases hi : i ∈ J <;> simp [hi]
  change _ ↔ _ ≤ supportCount t Jᶜ
  omega

/-- Complement duality carries each adapted coordinate filtration to the
coordinate filtration on the complementary distinguished indices. -/
theorem map_coordinateSpan_complementDuality (b : Basis ι K V)
    (vol : (⋀[K]^(finrank K V) V) ≃ₗ[K] K) {q d : ℕ} (h : q+d = finrank K V)
    (J : Set ι) (a : ℕ) :
    (coordinateSpan (b.exteriorPower q)
        {s | a ≤ supportCount s.val J}).map (complementDuality vol h).toLinearMap =
      coordinateSpan (b.dualBasis.exteriorPower d)
        {s | d+a-supportCount Finset.univ J ≤ supportCount s.val Jᶜ} := by
  let hι : d+q = Fintype.card ι := (add_comm d q).trans (h.trans (finrank_eq_card_basis b))
  rw [coordinateSpan, Submodule.map_span, Set.image_image]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨s, hs, rfl⟩
    change complementDuality vol h (b.exteriorPower q s) ∈ _
    rw [complementDuality_basis b vol h hι]
    apply Submodule.smul_mem
    apply Submodule.smul_mem
    exact basis_mem_coordinateSpan _ ((threshold_compl J hι a s).mp hs)
  · apply (coordinateSpan_le _).mpr
    intro t ht
    let s := (powersetCard.compl hι).symm t
    have he : powersetCard.compl hι s = t := Equiv.apply_symm_apply _ _
    have hs := (threshold_compl J hι a s).mpr (he.symm ▸ ht)
    have hm : complementDuality vol h (b.exteriorPower q s) ∈
        Submodule.span K ((fun i => complementDuality vol h (b.exteriorPower q i)) ''
          {s | a ≤ supportCount s.val J}) :=
      Submodule.subset_span ⟨s, hs, rfl⟩
    rw [complementDuality_basis b vol h hι, he] at hm
    have hu := (Submodule.smul_mem_iff_of_isUnit _ (isUnit_apply_topVector vol b)).mp hm
    let z := powersetCard.sign s
    have hv := Submodule.smul_of_tower_mem _ z⁻¹ hu
    rw [smul_smul, inv_mul_cancel, one_smul] at hv
    exact hv

private theorem map_degreeFiltration_complementDuality_of_basis
    (vol : (⋀[K]^(finrank K V) V) ≃ₗ[K] K) {q d : ℕ} (h : q+d = finrank K V)
    (b : Basis ι K V) (J : Set ι) (U : Submodule K V) (a : ℕ)
    (hU : coordinateSpan b J = U) (hc : supportCount Finset.univ J = finrank K U) :
    (degreeFiltration U q a).map (complementDuality vol h).toLinearMap =
      degreeFiltration U.dualAnnihilator d (d+a-finrank K U) := by
  have hL := (congrArg (fun S => degreeFiltration S q a) hU.symm).trans
    (degreeFiltration_coordinateSpan b J q a)
  have ha : U.dualAnnihilator = coordinateSpan b.dualBasis Jᶜ := by
    calc
      _ = (coordinateSpan b J).dualAnnihilator :=
        congrArg (fun S : Submodule K V => S.dualAnnihilator) hU.symm
      _ = _ := coordinateSpan_dualAnnihilator b J
  have hR := (congrArg (fun S => degreeFiltration S d (d+a-finrank K U)) ha).trans
    (degreeFiltration_coordinateSpan b.dualBasis Jᶜ d (d+a-finrank K U))
  have hm := map_coordinateSpan_complementDuality b vol h J a
  rw [hc] at hm
  exact (congrArg (fun P => P.map (complementDuality vol h).toLinearMap) hL).trans
    (hm.trans hR.symm)

/-- The volume pairing sends a support filtration to the complementary support
filtration for the annihilator, with the threshold truncated at zero.
Impossible thresholds are represented by the zero subspace. -/
theorem map_degreeFiltration_complementDuality
    (vol : (⋀[K]^(finrank K V) V) ≃ₗ[K] K) {q d : ℕ} (h : q+d = finrank K V)
    (U : Submodule K V) (a : ℕ) :
    (degreeFiltration U q a).map (complementDuality vol h).toLinearMap =
      degreeFiltration U.dualAnnihilator d (d+a-finrank K U) := by
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl U
  let bU := finBasis K U
  let bW := finBasis K W
  let b := (bU.prod bW).map (U.prodEquivOfIsCompl W hW)
  let J : Set (Fin (finrank K U) ⊕ Fin (finrank K W)) := Set.range Sum.inl
  let : LinearOrder (Fin (finrank K U) ⊕ Fin (finrank K W)) :=
    IsWellOrder.linearOrder WellOrderingRel
  have hU : coordinateSpan b J = U := coordinateSpan_adaptedBasis U hW bU bW
  have hc : supportCount Finset.univ J = finrank K U := by
    unfold supportCount
    have he : @Finset.filter _ (· ∈ J) (Classical.decPred _) Finset.univ =
        (Finset.univ : Finset (Fin (finrank K U))).map Function.Embedding.inl := by
      ext i
      cases i <;> simp [J]
    rw [he, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  exact map_degreeFiltration_complementDuality_of_basis vol h b J U a hU hc

omit [FiniteDimensional K V] in
theorem degreeFiltration_self (U : Submodule K V) (q : ℕ) :
    degreeFiltration U q q = powerPiece U q := by
  rw [degreeFiltration, ite_eq_left le_rfl, Nat.sub_self, supportFiltration, powerPiece]
  change gradedPart q (embeddedPower U q * (ExteriorAlgebra.ι K : V →ₗ[K] _).range ^ 0) = _
  rw [pow_zero, Submodule.mul_one]

omit [FiniteDimensional K V] in
theorem degreeFiltration_succ (U : Submodule K V) (k : ℕ) :
    degreeFiltration U (k+1) k = wedgePiece U k := by
  rw [degreeFiltration, ite_eq_left (Nat.le_succ k), Nat.add_sub_cancel_left, wedgePiece]

theorem map_radial_complementDuality
    (vol : (⋀[K]^(finrank K V) V) ≃ₗ[K] K) {q d : ℕ} (h : q+d = finrank K V)
    (U : Submodule K V) (hU : finrank K U = q) :
    (powerPiece U q).map (complementDuality vol h).toLinearMap =
      powerPiece U.dualAnnihilator d := by
  rw [← degreeFiltration_self U, map_degreeFiltration_complementDuality, hU,
    Nat.add_sub_cancel, degreeFiltration_self]

theorem map_tangent_complementDuality
    (vol : (⋀[K]^(finrank K V) V) ≃ₗ[K] K) {k l : ℕ}
    (h : (k+1)+(l+1) = finrank K V) (U : Submodule K V) (hU : finrank K U = k+1) :
    (wedgePiece U k).map (complementDuality vol h).toLinearMap =
      wedgePiece U.dualAnnihilator l := by
  rw [← degreeFiltration_succ U, map_degreeFiltration_complementDuality, hU]
  rw [show l + 1 + k - (k + 1) = l by omega, degreeFiltration_succ]

theorem map_cone_complementDuality
    (vol : (⋀[K]^(finrank K V) V) ≃ₗ[K] K) {k d : ℕ}
    (h : (k+1)+d = finrank K V) (U : Submodule K V) (hU : finrank K U = k) :
    (wedgePiece U k).map (complementDuality vol h).toLinearMap =
      powerPiece U.dualAnnihilator d := by
  rw [← degreeFiltration_succ U, map_degreeFiltration_complementDuality, hU,
    Nat.add_sub_cancel, degreeFiltration_self]

theorem map_cofactor_complementDuality
    (vol : (⋀[K]^(finrank K V) V) ≃ₗ[K] K) {q l : ℕ}
    (h : q+(l+1) = finrank K V) (U : Submodule K V) (hU : finrank K U = q+1) :
    (powerPiece U q).map (complementDuality vol h).toLinearMap =
      wedgePiece U.dualAnnihilator l := by
  rw [← degreeFiltration_self U, map_degreeFiltration_complementDuality, hU]
  rw [show l + 1 + q - (q + 1) = l by omega, degreeFiltration_succ]

end

end exteriorPower
