module

public import BDdGLeanFormalization.ExteriorFiltration
public import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Tangent generators and their coordinates
-/

open Module Set Set.powersetCard
open scoped Classical Pointwise

namespace exteriorPower

@[expose] public section

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

private theorem replacement_mul_mem_iff {k : ℕ} (f : Fin (k+1) → V)
    (i : Fin (k+1)) (s : powersetCard (Fin (k+1)) k) (hi : i ∉ s) (x : V)
    (P : Submodule K (ExteriorAlgebra K V)) :
    ExteriorAlgebra.ιMulti_family K k f s * ExteriorAlgebra.ι K x ∈ P ↔
      ExteriorAlgebra.ιMulti K (k+1) (Function.update f i x) ∈ P := by
  let g := ofFinEmbEquiv.symm s
  let a : Fin (k+1) → Fin (k+1) := Fin.append g (fun _ : Fin 1 => i)
  have hne (j : Fin k) : g j ≠ i := by
    intro he
    exact hi ((mem_range_ofFinEmbEquiv_symm_iff_mem _ _).mp ⟨j, he⟩)
  have hin : Function.Injective a :=
    Fin.append_injective_iff.mpr ⟨g.injective, fun _ _ _ => Subsingleton.elim _ _, fun j _ => hne j⟩
  let σ : Equiv.Perm (Fin (k+1)) :=
    Equiv.ofBijective a ⟨hin, Finite.surjective_of_injective hin⟩
  have hupdate : Function.update f i x ∘ σ = Fin.append (f ∘ g) (fun _ : Fin 1 => x) := by
    funext j
    change Function.update f i x (Fin.append g (fun _ : Fin 1 => i) j) = _
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp [hne]
    · simp
  rw [ExteriorAlgebra.ιMulti_family, ← show ExteriorAlgebra.ιMulti K 1 (fun _ => x) =
    ExteriorAlgebra.ι K x by
      rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one],
    ExteriorAlgebra.ιMulti_mul_ιMulti, ← hupdate, AlternatingMap.map_perm]
  apply Submodule.smul_mem_iff_of_isUnit
  rw [isUnit_iff_exists_inv]
  use (σ.sign : K)
  norm_cast
  simp only [Int.units_mul_self, Units.val_one, Int.cast_one]

/-- All single-vector replacements of a frame span its wedge piece. The
frame need not be independent. Its radial wedge occurs as a replacement
by an original frame vector. -/
theorem wedgePiece_eq_span_replacements {k : ℕ} (f : Fin (k+1) → V) :
    wedgePiece (Submodule.span K (range f)) k =
      Submodule.span K (range fun ix : Fin (k+1) × V =>
        ιMulti K (k+1) (Function.update f ix.1 ix.2)) := by
  apply Submodule.map_injective_of_injective (f := (⋀[K]^(k+1) V).subtype) Subtype.val_injective
  rw [wedgePiece, map_gradedPart (supportFiltration_le_degree _ _ _), supportFiltration,
    embeddedPower_eq_range, ιMulti_family_span, Submodule.map_span, Submodule.map_span,
    ← Set.range_comp, ← Set.range_comp]
  change Submodule.span K (range (ExteriorAlgebra.ιMulti_family K k f)) *
      (ExteriorAlgebra.ι K : V →ₗ[K] _).range ^ 1 =
    Submodule.span K (range fun ix : Fin (k+1) × V =>
      ExteriorAlgebra.ιMulti K (k+1) (Function.update f ix.1 ix.2))
  rw [pow_one, ← (ExteriorAlgebra.ι K : V →ₗ[K] _).range.span_eq, Submodule.span_mul_span]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro z hz
    obtain ⟨_, ⟨s, rfl⟩, _, ⟨x, rfl⟩, rfl⟩ := Set.mem_mul.mp hz
    have hcard : (s.valᶜ : Finset (Fin (k+1))).card = 1 := by rw [Finset.card_compl, s.property, Fintype.card_fin, Nat.add_sub_cancel_left]
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
    have his : i ∉ s := Finset.mem_compl.mp (hi ▸ Finset.mem_singleton_self i)
    exact (replacement_mul_mem_iff f i s his x _).mpr
      (Submodule.subset_span ⟨(i, x), rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i, x⟩, rfl⟩
    let s : powersetCard (Fin (k+1)) k := ⟨Finset.univ.erase i, by simp⟩
    have hi : i ∉ s := by simp [s]
    apply (replacement_mul_mem_iff f i s hi x _).mp
    exact Submodule.subset_span (Set.mem_mul.mpr ⟨_, ⟨s, rfl⟩, _, ⟨x, rfl⟩, rfl⟩)

/-- Replacements by the vectors of any ambient basis suffice. -/
theorem wedgePiece_eq_span_basis_replacements {k : ℕ} (f : Fin (k+1) → V) (b : Basis ι K V) :
    wedgePiece (Submodule.span K (range f)) k =
      Submodule.span K (range fun ij : Fin (k+1) × ι =>
        ιMulti K (k+1) (Function.update f ij.1 (b ij.2))) := by
  rw [wedgePiece_eq_span_replacements]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i, x⟩, rfl⟩
    let A := (ιMulti K (k+1)).toMultilinearMap.toLinearMap f i
    change A x ∈ _
    have hle : (⊤ : Submodule K V).map A ≤
        Submodule.span K (range fun ij : Fin (k+1) × ι =>
          ιMulti K (k+1) (Function.update f ij.1 (b ij.2))) := by
      rw [← b.span_eq, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨(i, j), rfl⟩
    exact hle (Submodule.mem_map_of_mem Submodule.mem_top)
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact Submodule.subset_span ⟨(i, b j), rfl⟩

/-- The radial wedge and replacements by the complementary basis vectors. -/
noncomputable def adaptedTangentGenerators {k : ℕ} (b : Basis (Fin (k+1) ⊕ ι) K V) :
    Unit ⊕ (Fin (k+1) × ι) → ⋀[K]^(k+1) V :=
  Sum.elim (fun _ => ιMulti K (k+1) (b ∘ Sum.inl)) fun ij =>
    ιMulti K (k+1) (Function.update (b ∘ Sum.inl) ij.1 (b (Sum.inr ij.2)))

theorem span_adaptedTangentGenerators {k : ℕ} (b : Basis (Fin (k+1) ⊕ ι) K V) :
    Submodule.span K (range (adaptedTangentGenerators b)) =
      wedgePiece (coordinateSpan b (range Sum.inl)) k := by
  rw [coordinateSpan, ← Set.range_comp, wedgePiece_eq_span_basis_replacements _ b]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨_ | ⟨i, j⟩, rfl⟩
    · refine Submodule.subset_span ⟨(0, Sum.inl 0), ?_⟩
      change ιMulti K (k+1) (Function.update (b ∘ Sum.inl) 0 ((b ∘ Sum.inl) 0)) =
        ιMulti K (k+1) (b ∘ Sum.inl)
      rw [Function.update_eq_self]
    · exact Submodule.subset_span ⟨(i, Sum.inr j), rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i, j | j⟩, rfl⟩
    · change ιMulti K (k+1) (Function.update (b ∘ Sum.inl) i (b (Sum.inl j))) ∈ _
      by_cases h : i = j
      · subst j
        refine Submodule.subset_span ⟨Sum.inl (), ?_⟩
        change ιMulti K (k+1) (b ∘ Sum.inl) =
          ιMulti K (k+1) (Function.update (b ∘ Sum.inl) i ((b ∘ Sum.inl) i))
        rw [Function.update_eq_self]
      · suffices hz : ιMulti K (k+1) (Function.update (b ∘ Sum.inl) i (b (Sum.inl j))) = 0 by
          rw [hz]
          exact Submodule.zero_mem _
        apply AlternatingMap.map_eq_zero_of_eq _ _ (i := i) (j := j) _ h
        simp [Function.update_of_ne (Ne.symm h)]
    · exact Submodule.subset_span ⟨Sum.inr (i, j), rfl⟩

theorem linearIndependent_adaptedTangentGenerators {k : ℕ} [Fintype ι]
    (b : Basis (Fin (k+1) ⊕ ι) K V) : LinearIndependent K (adaptedTangentGenerators b) := by
  let : FiniteDimensional K V := Module.Finite.of_basis b
  have hU : finrank K (coordinateSpan b (range Sum.inl)) = k+1 := by
    rw [coordinateSpan, ← Set.range_comp,
      finrank_span_eq_card (b.linearIndependent.comp Sum.inl Sum.inl_injective), Fintype.card_fin]
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, span_adaptedTangentGenerators,
    finrank_tangent _ hU, finrank_eq_card_basis b, Fintype.card_sum,
    Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, Nat.add_sub_cancel_left]

/-- The explicit tangent basis associated with an inside and complementary basis. -/
noncomputable def adaptedTangentBasis {k : ℕ} [Fintype ι]
    (b : Basis (Fin (k+1) ⊕ ι) K V) :
    Basis (Unit ⊕ (Fin (k+1) × ι)) K (wedgePiece (coordinateSpan b (range Sum.inl)) k) :=
  (Basis.span (linearIndependent_adaptedTangentGenerators b)).map
    (LinearEquiv.ofEq _ _ (span_adaptedTangentGenerators b))

variable [LinearOrder ι] [Fintype ι]

/-- The full replacement matrix in a fixed ambient basis. Each column is a
degree-`k+1` minor vector of a frame with one row replaced. -/
noncomputable def tangentMatrix {k : ℕ} (b : Basis ι K V) (f : Fin (k+1) → V) :
    Matrix (powersetCard ι (k+1)) (Fin (k+1) × ι) K :=
  Matrix.of fun s ij =>
    (Matrix.of fun i j : Fin (k+1) => b.coord (ofFinEmbEquiv.symm s j)
      (Function.update f ij.1 (b ij.2) i)).det

theorem tangentMatrix_col {k : ℕ} (b : Basis ι K V) (f : Fin (k+1) → V)
    (ij : Fin (k+1) × ι) :
    (tangentMatrix b f).col ij =
      (b.exteriorPower (k+1)).equivFun
        (ιMulti K (k+1) (Function.update f ij.1 (b ij.2))) := by
  funext s
  exact (repr_ιMulti_eq_det b _ s).symm

theorem span_tangentMatrix_col {k : ℕ} (b : Basis ι K V) (f : Fin (k+1) → V) :
    Submodule.span K (range (tangentMatrix b f).col) =
      (wedgePiece (Submodule.span K (range f)) k).map
        (b.exteriorPower (k+1)).equivFun.toLinearMap := by
  rw [wedgePiece_eq_span_basis_replacements f b, Submodule.map_span]
  rw [← Set.range_comp, funext (tangentMatrix_col b f)]
  rfl

/-- The rank of the single matrix formed by adjoining the replacement columns
for all frames is the dimension of the sum of their wedge pieces. -/
theorem rank_tangentMatrices {I : Type*} [Fintype I] {k : ℕ} (b : Basis ι K V)
    (f : I → Fin (k+1) → V) :
    (Matrix.of fun s (ij : I × (Fin (k+1) × ι)) => tangentMatrix b (f ij.1) s ij.2).rank =
      finrank K ↥(⨆ i, wedgePiece (Submodule.span K (range (f i))) k) := by
  rw [Matrix.rank_eq_finrank_span_cols]
  have h : Submodule.span K
      (range (Matrix.of fun s (ij : I × (Fin (k+1) × ι)) => tangentMatrix b (f ij.1) s ij.2).col) =
      ⨆ i, Submodule.span K (range (tangentMatrix b (f i)).col) := by
    rw [← Submodule.span_iUnion]
    congr 1
    ext z
    simp only [Set.mem_range, Set.mem_iUnion, Prod.exists]
    rfl
  have he : (⨆ i, Submodule.span K (range (tangentMatrix b (f i)).col)) =
      (⨆ i, wedgePiece (Submodule.span K (range (f i))) k).map
        (b.exteriorPower (k+1)).equivFun.toLinearMap := by
    simp_rw [span_tangentMatrix_col, Submodule.map_iSup]
  rw [h, he]
  exact (Submodule.equivMapOfInjective _
    (b.exteriorPower (k+1)).equivFun.injective _).finrank_eq.symm

end

end exteriorPower
