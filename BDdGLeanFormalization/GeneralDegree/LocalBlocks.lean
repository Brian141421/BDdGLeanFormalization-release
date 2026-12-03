module

public import BDdGLeanFormalization.ExteriorDuality
public import BDdGLeanFormalization.Trivector.SupportQuotient
import Mathlib.Tactic

/-! # Coordinate support and the local multiway tangent loss -/

open Module exteriorPower Set Set.powersetCard

namespace BDD.GeneralDegree

@[expose] public section

variable {K V ι I : Type*} [Field K] [AddCommGroup V] [Module K V] [LinearOrder ι]

/-- In degrees at most three, a monomial cannot contain two disjoint coordinate pairs. -/
theorem independent_pair_supports (b : Basis ι K V) (P : I → Set ι)
    (hP : Pairwise fun i j => Disjoint (P i) (P j)) {q : ℕ} (hq : q < 4) :
    iSupIndep (fun i => degreeFiltration (coordinateSpan b (P i)) q 2) := by
  classical
  let S (i : I) : Set (powersetCard ι q) := {s | 2 ≤ supportCount s.val (P i)}
  simp_rw [degreeFiltration_coordinateSpan]
  change iSupIndep (fun i => coordinateSpan (b.exteriorPower q) (S i))
  have hd (i j : I) (hij : i ≠ j) : Disjoint (S i) (S j) := by
    apply Set.disjoint_left.mpr
    intro x hi hj
    change 2 ≤ (x.val.filter (· ∈ P i)).card at hi
    change 2 ≤ (x.val.filter (· ∈ P j)).card at hj
    have hdis : Disjoint (x.val.filter (· ∈ P i)) (x.val.filter (· ∈ P j)) :=
      Finset.disjoint_left.mpr fun k hk hl =>
        Set.disjoint_left.mp (hP hij) (Finset.mem_filter.mp hk).2 (Finset.mem_filter.mp hl).2
    have hsub : x.val.filter (· ∈ P i) ∪ x.val.filter (· ∈ P j) ⊆ x.val :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdis, x.property] at hc
    omega
  intro i
  apply (Trivector.coordinateSpan_disjoint _ (S i) (Q := (S i)ᶜ) disjoint_compl_right).mono_right
  refine iSup_le fun j => iSup_le fun hji => ?_
  apply (coordinateSpan_le _).mpr
  intro v hv
  apply basis_mem_coordinateSpan
  exact fun hi => Set.disjoint_left.mp (hd j i hji) hv hi

/-- Coordinate blocks covering the ambient space span its exterior square via their tangents. -/
theorem square_tangent_span (b : Basis ι K V) (P : I → Set ι)
    (hcover : ∀ x, ∃ i, x ∈ P i) :
    (⨆ i, wedgePiece (coordinateSpan b (P i)) 1) = ⊤ := by
  classical
  apply le_antisymm le_top
  rw [← (b.exteriorPower 2).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨s,rfl⟩
  have hpos : 0 < s.val.card := by rw [s.property]; decide
  obtain ⟨x,hx⟩ := Finset.card_pos.mp hpos
  obtain ⟨i,hi⟩ := hcover x
  apply (le_iSup (fun j => wedgePiece (coordinateSpan b (P j)) 1) i)
  rw [← degreeFiltration_succ, degreeFiltration_coordinateSpan]
  apply basis_mem_coordinateSpan
  change 1 ≤ (s.val.filter (· ∈ P i)).card
  exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx,hi⟩⟩

/-- The nominal rank loss for a decomposition into coordinate two-planes, given by
the sum of individual tangent dimensions minus the dimension of their sum. -/
theorem multiway_tangent_loss [Fintype I] [FiniteDimensional K V]
    (b : Basis ι K V) (P : I → Set ι)
    (hcover : ∀ x, ∃ i, x ∈ P i)
    (hdim : ∀ i, finrank K (coordinateSpan b (P i)) = 2)
    (hV : finrank K V = 2*Fintype.card I) :
    let U := fun i => wedgePiece (coordinateSpan b (P i)) 1
    (∑ i, finrank K (U i)) - finrank K ↥(⨆ i, U i) =
      2*Fintype.card I*(Fintype.card I-1) := by
  classical
  intro U
  let s := Fintype.card I
  have hr : (⨆ i, U i) = ⊤ := square_tangent_span b P hcover
  have hU (i : I) : finrank K (U i) = 1+2*(2*s-2) := by
    change finrank K (wedgePiece (coordinateSpan b (P i)) 1) = _
    rw [finrank_tangent _ (hdim i), hV]
  rw [hr, finrank_top, exteriorPower.finrank_eq, hV]
  simp only [hU, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  change s*(1+2*(2*s-2)) - (2*s).choose 2 = 2*s*(s-1)
  rw [Nat.choose_two_right, show 2*s*(2*s-1) = (s*(2*s-1))*2 by ring,
    Nat.mul_div_cancel _ (by decide : 0 < 2)]
  by_cases hz : s = 0
  · simp [hz]
  obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero hz
  have he : s*(1+2*(2*s-2)) = s*(2*s-1)+2*s*(s-1) := by
    rw [ht, show 2*(t+1)-2 = 2*t by omega, show 2*(t+1)-1 = 2*t+1 by omega,
      Nat.succ_sub_one]
    ring
  rw [he, Nat.add_sub_cancel_left]

end

end BDD.GeneralDegree
