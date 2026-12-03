module

public import BDdGLeanFormalization.GeneralDegree.LocalBlocks
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

/-! # Rank addition for disjoint exterior multidegrees -/

open Module exteriorPower Set Set.powersetCard
open scoped DirectSum

namespace BDD.GeneralDegree

@[expose] public section

variable {K V ι I A : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Subspaces supported on disjoint coordinate sets are jointly independent.
This applies to families whose individual members mix several grades. -/
theorem independent_of_coordinate_supports (b : Basis ι K V) (P : I → Set ι)
    (hP : Pairwise fun i j => Disjoint (P i) (P j)) (S : I → Submodule K V)
    (hS : ∀ i, S i ≤ coordinateSpan b (P i)) : iSupIndep S := by
  intro i
  refine (Trivector.coordinateSpan_disjoint b (P i) (Q := (P i)ᶜ)
    disjoint_compl_right).mono (hS i) ?_
  refine iSup_le fun j => iSup_le fun hij => (hS j).trans ?_
  apply (coordinateSpan_le b).mpr
  intro a ha
  exact basis_mem_coordinateSpan b fun hb => Set.disjoint_left.mp (hP hij) ha hb

/-- Rank addition for finite independent subspaces. -/
theorem finrank_iSup_of_indep [FiniteDimensional K V] [Fintype I] (S : I → Submodule K V) (h : iSupIndep S) :
    finrank K ↥(⨆ i, S i) = ∑ i, finrank K (S i) := by
  classical
  let f : (⨁ i, S i) →ₗ[K] V := DirectSum.coeLinearMap S
  have hi : Function.Injective f := h.dfinsupp_lsum_injective
  rw [← DirectSum.range_coeLinearMap]
  exact (LinearEquiv.ofInjective f hi).finrank_eq.symm.trans (Module.finrank_directSum _ _)

/-- Grade sets are the fibers of any assignment of basis monomials to grades.
In particular the grading is internal and its grade subspaces have exactly
the cardinalities of their fibers. -/
theorem graded_coordinate_basis (b : Basis ι K V) (grade : ι → A) :
    iSupIndep (fun a => coordinateSpan b {i | grade i = a}) ∧
      (⨆ a, coordinateSpan b {i | grade i = a}) = ⊤ := by
  constructor
  · apply independent_of_coordinate_supports b (fun a => {i | grade i = a}) _ _ (fun _ => le_rfl)
    intro a a' h
    exact Set.disjoint_left.mpr fun _ hi hj => h (hi.symm.trans hj)
  · rw [coordinateSpan_iSup]
    rw [show (⋃ a : A, {i | grade i = a}) = Set.univ by ext i; simp,
      coordinateSpan, Set.image_univ, b.span_eq]

/-- An exterior degree cannot meet two disjoint strict support thresholds
whose sum exceeds the total degree. -/
theorem independent_of_exterior_thresholds [LinearOrder ι] (b : Basis ι K V)
    (P : I → Set ι) (hP : Pairwise fun i j => Disjoint (P i) (P j))
    (q : ℕ) (t : I → ℕ) (ht : Pairwise fun i j => q < t i+t j)
    (S : I → Submodule K (⋀[K]^q V))
    (hS : ∀ i, S i ≤ degreeFiltration (coordinateSpan b (P i)) q (t i)) :
    iSupIndep S := by
  classical
  simp only [degreeFiltration_coordinateSpan] at hS
  apply independent_of_coordinate_supports (b.exteriorPower q)
    (fun i => {s | t i ≤ supportCount s.val (P i)}) _ S hS
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hi hj
  change t i ≤ (x.val.filter (· ∈ P i)).card at hi
  change t j ≤ (x.val.filter (· ∈ P j)).card at hj
  have hd : Disjoint (x.val.filter (· ∈ P i)) (x.val.filter (· ∈ P j)) :=
    Finset.disjoint_left.mpr fun k hk hl =>
      Set.disjoint_left.mp (hP hij) (Finset.mem_filter.mp hk).2 (Finset.mem_filter.mp hl).2
  have hc := Finset.card_le_card (Finset.union_subset
    (Finset.filter_subset (· ∈ P i) x.val) (Finset.filter_subset (· ∈ P j) x.val))
  rw [Finset.card_union_of_disjoint hd, x.property] at hc
  exact (not_lt_of_ge ((Nat.add_le_add hi hj).trans hc)) (ht hij)

/-- Rank addition by grade for a sum of explicitly graded subspaces. -/
theorem finrank_graded_sum [FiniteDimensional K V] [Fintype A] (b : Basis ι K V) (grade : ι → A)
    (S : I → Submodule K V)
    (decompose : ∀ i, S i = ⨆ a, S i ⊓ coordinateSpan b {j | grade j = a}) :
    finrank K ↥(⨆ i, S i) =
      ∑ a, finrank K ↥(⨆ i, S i ⊓ coordinateSpan b {j | grade j = a}) := by
  let T (a : A) := ⨆ i, S i ⊓ coordinateSpan b {j | grade j = a}
  have he : (⨆ i, S i) = ⨆ a, T a := by
    calc
      _ = ⨆ i, ⨆ a, S i ⊓ coordinateSpan b {j | grade j = a} := iSup_congr decompose
      _ = _ := iSup_comm
  rw [he]
  apply finrank_iSup_of_indep T
  have hd : Pairwise fun a a' : A =>
      Disjoint {j : ι | grade j = a} {j : ι | grade j = a'} := by
    intro a a' h
    exact Set.disjoint_left.mpr fun _ hi hj => h (hi.symm.trans hj)
  exact independent_of_coordinate_supports b (fun a => {j | grade j = a}) hd T
    (fun _ => iSup_le fun _ => inf_le_right)

end

end BDD.GeneralDegree
