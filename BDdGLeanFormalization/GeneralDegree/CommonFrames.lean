module

public import BDdGLeanFormalization.GeneralDegree.Specialization
public import BDdGLeanFormalization.PureConeSplit
public import BDdGLeanFormalization.ExteriorFrames

/-! # Common polynomial frames for hyperplane specialization -/

open Module Set Set.powersetCard MvPolynomial PolynomialRank exteriorPower exteriorPower.Hyperplane
open scoped Classical

namespace BDD.GeneralDegree

@[expose] public section

variable {K H ι : Type*} [Field K] [AddCommGroup H] [Module K H]
  [Fintype ι] [LinearOrder ι]

/-- Concatenate exterior frame matrices with independent frame sizes and
constant linear maps for each block's generators. Repeated use of a frame
within a block shares its parameters. -/
noncomputable def commonFrameMatrix {I J : Type*} {d : I → ℕ} {c : I → Type*} {p : I → ℕ}
    (b : Basis ι K H) (D : ∀ i, c i → (⋀[K]^(p i) H) →ₗ[K] (J → K)) :
    Matrix J (Σ i, powersetCard (Fin (d i)) (p i) × c i)
      (MvPolynomial (Σ i, Fin (d i) × ι) K) :=
  Matrix.of fun j t =>
    rename (fun u : Fin (d t.1) × ι => (⟨t.1, u⟩ : Σ i, Fin (d i) × ι)) (exteriorFrameMatrix b (D t.1 t.2.2) (d t.1) j t.2.1)

/-- The column space records the sum of the images of the actual frame powers. -/
theorem colSpace_commonFrameMatrix {I J : Type*} {d : I → ℕ} {c : I → Type*} {p : I → ℕ}
    (b : Basis ι K H) (D : ∀ i, c i → (⋀[K]^(p i) H) →ₗ[K] (J → K))
    (x : (Σ i, Fin (d i) × ι) → K) :
    colSpace (commonFrameMatrix b D) x =
      ⨆ i, ⨆ j : c i, (powerPiece (Submodule.span K
        (range (frameAt b (s := d i) (fun t => x ⟨i,t⟩)))) (p i)).map (D i j) := by
  have hcol (i : I) (s : powersetCard (Fin (d i)) (p i)) (j : c i) :
      ((commonFrameMatrix b D).map (eval x)).col ⟨i, s, j⟩ =
      ((exteriorFrameMatrix b (D i j) (d i)).map (eval (fun t => x ⟨i,t⟩))).col s := by
    funext a
    exact eval_rename _ _ _
  have hspace (i : I) (j : c i) : colSpace (exteriorFrameMatrix b (D i j) (d i))
      (fun t => x ⟨i,t⟩) =
      (powerPiece (Submodule.span K (range (frameAt b (s := d i)
        (fun t => x ⟨i,t⟩)))) (p i)).map (D i j) := by
    rw [colSpace_exteriorFrameMatrix, powerPiece_eq_range]
  simp_rw [← hspace]
  unfold colSpace
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i, s, j⟩, rfl⟩
    rw [hcol]
    exact Submodule.mem_iSup_of_mem i
      (Submodule.mem_iSup_of_mem j (Submodule.subset_span ⟨s, rfl⟩))
  · refine iSup_le fun i => iSup_le fun j => Submodule.span_le.mpr ?_
    rintro _ ⟨s, rfl⟩
    rw [← hcol i s j]
    exact Submodule.subset_span ⟨⟨i, s, j⟩, rfl⟩

omit [LinearOrder ι] in
/-- Cofactors wedged by each basis vector generate the whole wedge piece. -/
theorem wedgePiece_eq_iSup_wedgeRight (b : Basis ι K H) (U : Submodule K H) (p : ℕ) :
    wedgePiece U p = ⨆ j : ι, (powerPiece U p).map (wedgeRight p (b j)) := by
  apply Submodule.map_injective_of_injective (f := (⋀[K]^(p+1) H).subtype)
    Subtype.val_injective
  rw [wedgePiece, map_gradedPart (supportFiltration_le_degree _ _ _), supportFiltration,
    Submodule.map_iSup]
  simp_rw [← Submodule.map_comp, powerPiece]
  have he (j : ι) : (⋀[K]^(p+1) H).subtype.comp (wedgeRight p (b j)) =
      (LinearMap.mulRight K (ExteriorAlgebra.ι K (b j))).comp (⋀[K]^p H).subtype := by
    ext x
    exact coe_wedgeRight _ _ _
  simp_rw [he, Submodule.map_comp]
  simp_rw [map_gradedPart (embeddedPower_le_degree U p)]
  rw [ExteriorAlgebra.exteriorPower, pow_one]
  refine le_antisymm ?_ ?_
  · refine Submodule.mul_le.mpr fun x hx y hy => ?_
    obtain ⟨v, rfl⟩ := hy
    rw [← b.sum_repr v, map_sum, Finset.mul_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [map_smul, mul_smul_comm]
    exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem j ⟨x, hx, rfl⟩)
  · refine iSup_le fun j => ?_
    rintro _ ⟨x, hx, rfl⟩
    exact Submodule.mul_mem_mul hx ⟨b j, rfl⟩

omit [LinearOrder ι] in
/-- Any tuple of concrete frames has a preimage in the common coordinates. -/
theorem commonFrameAt_surjective {I : Type*} {d : I → ℕ} (b : Basis ι K H) :
    Function.Surjective (fun x : (Σ i, Fin (d i) × ι) → K =>
      fun i => frameAt b (s := d i) (fun t => x ⟨i,t⟩)) := by
  intro f
  choose x hx using fun i => frameAt_surjective b (d i) (f i)
  exact ⟨fun t => x t.1 t.2, funext hx⟩

omit [LinearOrder ι] in
/-- Simultaneous full frames of independently prescribed lengths form a
generic locus whenever each length fits in the ambient space. -/
theorem generic_commonFullFrames [Infinite K] {I : Type*} [Fintype I]
    {d : I → ℕ} (b : Basis ι K H) (hd : ∀ i, d i ≤ Fintype.card ι) :
    Generic (fun x : (Σ i, Fin (d i) × ι) → K =>
      ∀ i, LinearIndependent K (frameAt b (s := d i) (fun t => x ⟨i,t⟩))) := by
  classical
  exact Generic.forall_fintype _ fun i =>
    ((generic_independent_projection (s := d i) b b
      (LinearMap.id : H →ₗ[K] H) Function.surjective_id (hd i)).mono
      fun _ hx => by simpa using hx).rename (fun t : Fin (d i) × ι => (⟨i,t⟩ : Σ j, Fin (d j) × ι)) (@sigma_mk_injective I (fun j => Fin (d j) × ι) i)

/-- Shared-row specialization of a collection of exterior frame matrices.
Each child subframe selects rows of its source frame. Distinct child pieces
can use the same source and can reuse rows. -/
noncomputable def subframeMatrix {I J A : Type*} {d : I → ℕ} {e p : J → ℕ}
    {c : J → Type*} (b : Basis ι K H)
    (D : ∀ j, c j → (⋀[K]^(p j) H) →ₗ[K] (A → K))
    (src : J → I) (row : ∀ j, Fin (e j) → Fin (d (src j))) :
    Matrix A (Σ j, powersetCard (Fin (e j)) (p j) × c j)
      (MvPolynomial (Σ i, Fin (d i) × ι) K) :=
  (commonFrameMatrix b D).map (rename fun y : Σ j, Fin (e j) × ι =>
    ⟨src y.1, row y.1 y.2.1, y.2.2⟩)

theorem colSpace_subframeMatrix {I J A : Type*} {d : I → ℕ} {e p : J → ℕ}
    {c : J → Type*} (b : Basis ι K H)
    (D : ∀ j, c j → (⋀[K]^(p j) H) →ₗ[K] (A → K))
    (src : J → I) (row : ∀ j, Fin (e j) → Fin (d (src j)))
    (x : (Σ i, Fin (d i) × ι) → K) :
    colSpace (subframeMatrix b D src row) x =
      ⨆ j, ⨆ u : c j, (powerPiece (Submodule.span K (range
        (frameAt b (s := d (src j)) (fun t => x ⟨src j,t⟩) ∘ row j))) (p j)).map (D j u) := by
  let y : (Σ j, Fin (e j) × ι) → K := fun t => x ⟨src t.1,row t.1 t.2.1,t.2.2⟩
  have hEval : ((subframeMatrix b D src row).map (eval x)) =
      ((commonFrameMatrix b D).map (eval y)) := by
    ext a j
    exact eval_rename _ _ _
  unfold colSpace
  rw [hEval]
  exact colSpace_commonFrameMatrix b D y

end

end BDD.GeneralDegree
