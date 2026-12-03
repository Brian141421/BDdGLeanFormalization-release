module

public import BDdGLeanFormalization.GeneralDegree.Multiway.Coordinates
import Mathlib.Tactic

/-! Coordinate normal forms for tangent supports with a common factor. -/

open Module exteriorPower Set

namespace BDD.GeneralDegree.Multiway

@[expose] public section

section Counts

variable {ι : Type*} [DecidableEq ι]

/-- A tangent support of size `|A|+2` keeps all common axes and one moving
axis, or omits exactly one common axis and keeps a full moving pair. -/
theorem commonFactor_support (A P S : Finset ι) (hAP : Disjoint A P)
    (hP : P.card = 2) :
    A.card+1 ≤ (S ∩ (A ∪ P)).card ↔
      (A ⊆ S ∧ 1 ≤ (S ∩ P).card) ∨
      ((S ∩ A).card+1 = A.card ∧ P ⊆ S) := by
  have hdis : Disjoint (S ∩ A) (S ∩ P) :=
    hAP.mono Finset.inter_subset_right Finset.inter_subset_right
  rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint hdis]
  have ha : (S ∩ A).card ≤ A.card := Finset.card_le_card Finset.inter_subset_right
  have hp : (S ∩ P).card ≤ P.card := Finset.card_le_card Finset.inter_subset_right
  have allA : (S ∩ A).card = A.card ↔ A ⊆ S := by
    constructor
    · intro h
      rw [← Finset.eq_of_subset_of_card_le Finset.inter_subset_right h.ge]
      exact Finset.inter_subset_left
    · intro h
      rw [Finset.inter_eq_right.mpr h]
  have allP : (S ∩ P).card = P.card ↔ P ⊆ S := by
    constructor
    · intro h
      rw [← Finset.eq_of_subset_of_card_le Finset.inter_subset_right h.ge]
      exact Finset.inter_subset_left
    · intro h
      rw [Finset.inter_eq_right.mpr h]
  rw [← allA, ← allP, hP] at *
  omega

end Counts

/-- The two support pieces of a common-factor tangent sum are separated by
the number of common coordinate axes. -/
theorem commonFactor_tangent {ι K V J : Type*} [Field K] [AddCommGroup V] [Module K V]
    [LinearOrder ι] (b : Basis ι K V) (A : Finset ι) (P : J → Finset ι)
    (hAP : ∀ j, Disjoint A (P j)) (hP : ∀ j, (P j).card = 2) :
    (⨆ j, wedgePiece (coordinateSpan b ((A ∪ P j : Finset ι) : Set ι)) (A.card+1)) =
      coordinateSpan (b.exteriorPower (A.card+1+1))
        {S | (A ⊆ S.val ∧ ∃ j, 1 ≤ (S.val ∩ P j).card) ∨
          ((S.val ∩ A).card+1 = A.card ∧ ∃ j, P j ⊆ S.val)} := by
  classical
  simp_rw [wedge_coordinate K, coordinateSpan_iSup]
  congr 1
  ext S
  simp only [mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨j,hj⟩
    exact ((commonFactor_support A (P j) S.val (hAP j) (hP j)).mp hj).elim
      (fun ⟨ha,hx⟩ => Or.inl ⟨ha,j,hx⟩) (fun ⟨ha,hx⟩ => Or.inr ⟨ha,j,hx⟩)
  · rintro (⟨ha,j,hx⟩ | ⟨ha,j,hx⟩)
    · exact ⟨j,(commonFactor_support A (P j) S.val (hAP j) (hP j)
       ).mpr (Or.inl ⟨ha,hx⟩)⟩
    · exact ⟨j,(commonFactor_support A (P j) S.val (hAP j) (hP j)
       ).mpr (Or.inr ⟨ha,hx⟩)⟩

end
end BDD.GeneralDegree.Multiway
