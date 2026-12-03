module

public import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing
public import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-!
# Joint injectivity of exterior multiplication
-/

open Module Set Set.powersetCard

namespace exteriorPower

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Wedging on the right by a basis vector indexed by `t` carries the coefficient at `s`
to the coefficient at its disjoint union with `t`, up to the shuffle sign. -/
private theorem coord_wedge_basis_of_disjoint {ι : Type*} [LinearOrder ι]
    (b : Basis ι R V) {d e : ℕ} {s : powersetCard ι d} {t : powersetCard ι e}
    (hst : Disjoint s.val t.val) (x : ⋀[R]^d V) :
    (b.exteriorPower (d + e)).coord (disjUnion hst) (wedge R V d e x (b.exteriorPower e t)) =
      (permOfDisjoint hst).sign • (b.exteriorPower d).coord s x := by
  let f := (b.exteriorPower (d + e)).coord (disjUnion hst)
  have h : f.comp ((wedge R V d e).flip (b.exteriorPower e t)) =
      (permOfDisjoint hst).sign • (b.exteriorPower d).coord s := by
    apply (b.exteriorPower d).ext
    intro u
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.smul_apply, f]
    by_cases hut : Disjoint u.val t.val
    · have hw : wedge R V d e (b.exteriorPower d u) (b.exteriorPower e t) =
          (permOfDisjoint hut).sign • b.exteriorPower (d + e) (disjUnion hut) := by
        apply Subtype.ext
        simp only [wedge, DirectSum.gMulLHom_apply_apply, SetLike.coe_gMul,
          SetLike.val_smul_of_tower, ← ExteriorAlgebra.basis_eq_coe_basis,
          ExteriorAlgebra.basis_mul_of_disjoint b u t hut]
      rw [hw, map_zsmul_unit]
      by_cases hus : u = s
      · subst u
        simp [Basis.coord_apply]
      · have hne : disjUnion hut ≠ disjUnion hst := by
          intro heq
          apply hus
          apply Subtype.ext
          apply (Finset.union_left_inj hut.symm hst.symm).mp
          simpa only [coe_disjUnion, Finset.disjUnion_eq_union] using congrArg Subtype.val heq
        simp [Basis.coord_apply, hne, hus]
    · have hus : u ≠ s := fun heq => hut (heq ▸ hst)
      rw [wedge_apply_of_not_disjoint b hut]
      simp [Basis.coord_apply, hus]
  exact LinearMap.congr_fun h x

/-- Right wedging against all degree-`e` vectors detects every degree-`d` vector when
`d + e` is at most the rank of the finite free module. -/
public theorem eq_zero_of_forall_wedge_eq_zero [Nontrivial R] [Module.Free R V]
    [Module.Finite R V] {d e : ℕ} (hde : d + e ≤ finrank R V) (x : ⋀[R]^d V)
    (hx : ∀ y : ⋀[R]^e V, wedge R V d e x y = 0) : x = 0 := by
  let b := finBasis R V
  apply (b.exteriorPower d).repr.injective
  ext s
  rw [map_zero, Finsupp.zero_apply]
  have hcard : e ≤ ((Finset.univ : Finset (Fin (finrank R V))) \ s.val).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      card_eq s]
    omega
  obtain ⟨t, ht, hte⟩ := Finset.exists_subset_card_eq hcard
  let t' : powersetCard (Fin (finrank R V)) e := ofCard hte
  have hst : Disjoint s.val t'.val :=
    Finset.disjoint_sdiff.mono_right ht
  have h := coord_wedge_basis_of_disjoint b hst x
  rw [hx, map_zero] at h
  have hc := congrArg ((permOfDisjoint hst).sign⁻¹ • ·) h
  simpa only [smul_zero, inv_smul_smul, Basis.coord_apply] using hc.symm

end exteriorPower
