module

public import BDdGLeanFormalization.HyperplaneExterior

/-!
# Paired cone transfer in adapted coordinates
-/

open Module Set Set.powersetCard
open scoped Classical Pointwise

namespace exteriorPower.Hyperplane

@[expose] public section

variable {K H ι : Type*} [Field K] [AddCommGroup H] [Module K H]
  [Fintype ι] [LinearOrder ι]

omit [Fintype ι] [LinearOrder ι] in
private theorem finrank_coordinateSpan_finset (b : Basis ι K H) (s : Finset ι) :
    finrank K (coordinateSpan b (↑s : Set ι)) = s.card := by
  rw [finrank_coordinateSpan, ← Nat.card_eq_fintype_card]
  change Nat.card ↥s = _
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]

omit [Fintype ι] in
private theorem cone_coordinateSpan {k : ℕ} (b : Basis ι K H) (s : Finset ι) (hs : s.card = k) :
    wedgePiece (coordinateSpan b (↑s : Set ι)) k =
      coordinateSpan (b.exteriorPower (k+1)) {t | s ⊆ t.val} := by
  rw [wedgePiece, graded_supportFiltration_coordinateSpan]
  congr 1
  ext t
  have he : @Finset.filter _ (· ∈ (↑s : Set ι)) (Classical.decPred _) t.val = s ∩ t.val := by
    ext j
    simp [and_comm]
  simp only [Set.mem_ofPred_eq, supportCount]
  rw [he]
  constructor
  · intro h
    have he := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (hs.le.trans h)
    exact he ▸ Finset.inter_subset_right
  · intro h
    rw [Finset.inter_eq_left.mpr h, hs]

private theorem coordinateSpan_inf {A : Type*} [AddCommGroup A] [Module K A]
    {I : Type*} (b : Basis I K A) (S T : Set I) :
    coordinateSpan b S ⊓ coordinateSpan b T = coordinateSpan b (S ∩ T) := by
  ext x
  simp only [coordinateSpan, Submodule.mem_inf, Basis.mem_span_image]
  exact Set.subset_inter_iff.symm

omit [Fintype ι] in
/-- The two projected coordinate cones meet in the exterior monomial of their union. -/
theorem paired_right_intersection {k : ℕ} (b : Basis ι K H)
    (s t : Finset ι) (hs : s.card = k) (ht : t.card = k)
    (hst : (s ∪ t).card = k+1) :
    wedgePiece (coordinateSpan b (↑s : Set ι)) k ⊓ wedgePiece (coordinateSpan b (↑t : Set ι)) k =
      K ∙ b.exteriorPower (k+1) ⟨s ∪ t, hst⟩ := by
  rw [cone_coordinateSpan b s hs, cone_coordinateSpan b t ht, coordinateSpan_inf]
  have he : ({w : powersetCard ι (k+1) | s ⊆ w.val} ∩ {w | t ⊆ w.val}) =
      {⟨s ∪ t, hst⟩} := by
    ext w
    rw [Set.mem_singleton_iff, eq_comm, powersetCard.eq_iff_subset, Finset.union_subset_iff]
    rfl
  rw [he, coordinateSpan, Set.image_singleton]

omit [Fintype ι] in
theorem wedgeRight_basis_ne_zero (b : Basis ι K H)
    {k : ℕ} (s : powersetCard ι k) {u : ι} (hu : u ∉ s) :
    wedgeRight k (b u) (b.exteriorPower k s) ≠ 0 := by
  intro hz
  let t : powersetCard ι 1 := ⟨{u}, Finset.card_singleton _⟩
  have hd : Disjoint s.val t.val := Finset.disjoint_singleton_right.mpr hu
  have hm := congrArg (fun z : ⋀[K]^(k+1) H => (z : ExteriorAlgebra K H)) hz
  rw [coe_wedgeRight, ← ExteriorAlgebra.basis_eq_coe_basis,
    ← exteriorBasis_singleton b u] at hm
  change b.ExteriorAlgebra s.val * b.ExteriorAlgebra t.val = 0 at hm
  rw [ExteriorAlgebra.basis_mul_of_disjoint b s t hd] at hm
  have hz' := congrArg (fun x : ExteriorAlgebra K H => (permOfDisjoint hd).sign⁻¹ • x) hm
  rw [smul_smul, inv_mul_cancel, one_smul, smul_zero] at hz'
  exact b.ExteriorAlgebra.ne_zero _ hz'

/-- Two right cone pieces whose index sets differ by one vector overlap in the
line of their union. Moving one cone in a fresh basis direction transfers
that entire line to the left. -/
theorem finrank_paired_cones (b : Basis ι K H) {k : ℕ}
    (s t : Finset ι) (hs : s.card = k) (ht : t.card = k) (hst : (s ∪ t).card = k+1)
    {u : ι} (hu : u ∉ s ∪ t) :
    finrank K ↥(wedgePiece (outside (coordinateSpan b (↑s : Set ι)) 0) (k+1) ⊔
      wedgePiece (outside (coordinateSpan b (↑t : Set ι)) (b u)) (k+1)) =
      2 * (finrank K H - k) := by
  let : FiniteDimensional K H := Module.Finite.of_basis b
  let S := coordinateSpan b (↑s : Set ι)
  let T := coordinateSpan b (↑t : Set ι)
  let X := wedgePiece S k
  let Y := wedgePiece T k
  let B := wedgeRight (K := K) (k+1) (b u)
  have hs' : finrank K S = k := (finrank_coordinateSpan_finset b s).trans hs
  have ht' : finrank K T = k := (finrank_coordinateSpan_finset b t).trans ht
  have hS : wedgePiece (outside S 0) (k+1) =
      (X.map (LinearMap.inr K (⋀[K]^(k+1+1) H) _)).map (join (k+1)) := by
    rw [wedgePiece_outside_of_finrank_lt S 0 k (by omega), wedgeRight_zero]
    congr 1
    rw [GraphTransfer.graphSum, Submodule.map_bot, bot_sup_eq]
    have hr := LinearMap.range_comp X.subtype (LinearMap.inr K (⋀[K]^(k+1+1) H) _)
    rw [Submodule.range_subtype] at hr
    rw [← hr]
    congr 1
  have hT : wedgePiece (outside T (b u)) (k+1) =
      ((B.domRestrict Y).prod Y.subtype).range.map (join (k+1)) := by
    rw [wedgePiece_outside_of_finrank_lt T (b u) k (by omega), GraphTransfer.graphSum,
      Submodule.map_bot, bot_sup_eq]
  have hxy : X ⊓ Y = K ∙ b.exteriorPower (k+1) ⟨s ∪ t, hst⟩ :=
    paired_right_intersection b s t hs ht hst
  have hdim : finrank K (X ⊓ Y : Submodule K (⋀[K]^(k+1) H)) = 1 := by
    rw [hxy, finrank_span_singleton (Basis.ne_zero _ _)]
  have hmove : finrank K ((X ⊓ Y).map B) = 1 := by
    rw [hxy, Submodule.map_span, Set.image_singleton, finrank_span_singleton]
    exact wedgeRight_basis_ne_zero b ⟨s ∪ t, hst⟩ hu
  change finrank K ↥(wedgePiece (outside S 0) (k+1) ⊔ wedgePiece (outside T (b u)) (k+1)) = _
  rw [hS, hT, ← Submodule.map_sup,
    ← (Submodule.equivMapOfInjective _ (join_injective (k+1)) _).finrank_eq,
    GraphTransfer.finrank_paired_graphs, hmove]
  have hsx : finrank K X = finrank K H - k := finrank_cone S hs'
  have hty : finrank K Y = finrank K H - k := finrank_cone T ht'
  have he := Submodule.finrank_sup_add_finrank_inf_eq X Y
  rw [hdim, hsx, hty] at he
  omega

end

end exteriorPower.Hyperplane
