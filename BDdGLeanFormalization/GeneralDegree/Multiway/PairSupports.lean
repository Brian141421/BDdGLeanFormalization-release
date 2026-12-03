module

public import BDdGLeanFormalization.GeneralDegree.Multiway.Extensions
import Mathlib.Tactic

/-! Exact overlap of two tangent monomial support sets. -/

open Module exteriorPower Set

namespace BDD.GeneralDegree.Multiway

@[expose] public section

variable {A : Type*} [DecidableEq A]

/-- A common tangent support contains the complete shared factor, one
coordinate from each two-axis difference and no other coordinate. -/
theorem tangent_pair_support {P Q S : Finset A} {p : ℕ} (hp : 2 ≤ p)
    (hP : P.card = p) (hQ : Q.card = p) (hPQ : (P∩Q).card = p-2) (hS : S.card = p) :
    p-1 ≤ (S∩P).card ∧ p-1 ≤ (S∩Q).card ↔
      P∩Q ⊆ S ∧ S ⊆ P∪Q ∧ (S∩(P\Q)).card = 1 ∧ (S∩(Q\P)).card = 1 := by
  have h₁ : (S∩P) ∩ (S∩Q) = S ∩ (P∩Q) := by ext x; simp; tauto
  have h₂ : (S∩P) ∪ (S∩Q) = S ∩ (P∪Q) := by ext x; simp; tauto
  have h₃ : (S∩P) \ (S∩Q) = S∩(P\Q) := by ext x; simp; tauto
  have h₄ : (S∩Q) \ (S∩P) = S∩(Q\P) := by ext x; simp; tauto
  have hsum := Finset.card_union_add_card_inter (S∩P) (S∩Q)
  rw [h₁,h₂] at hsum
  have hbnd₁ : (S ∩ (P∪Q)).card ≤ p := by
    simpa only [hS] using Finset.card_le_card (Finset.inter_subset_left (s₁ := S) (s₂ := P∪Q))
  have hbnd₂ : (S ∩ (P∩Q)).card ≤ p-2 := by
    simpa only [hPQ] using Finset.card_le_card (Finset.inter_subset_right (s₁ := S) (s₂ := P∩Q))
  have hleft := Finset.card_sdiff_add_card_inter (S∩P) (S∩Q)
  have hright := Finset.card_sdiff_add_card_inter (S∩Q) (S∩P)
  rw [h₃,h₁] at hleft
  rw [h₄,Finset.inter_comm (S∩Q),h₁] at hright
  constructor
  · rintro ⟨ha,hb⟩
    have he₁ : (S ∩ (P∪Q)).card = p := by omega
    have he₂ : (S ∩ (P∩Q)).card = p-2 := by omega
    refine ⟨Finset.inter_eq_right.mp (Finset.eq_of_subset_of_card_le
      Finset.inter_subset_right (by omega)),Finset.inter_eq_left.mp
      (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)),?_,?_⟩ <;> omega
  · rintro ⟨ha,_,hb,hc⟩
    rw [Finset.inter_eq_right.mpr ha,hPQ,hb] at hleft
    rw [Finset.inter_eq_right.mpr ha,hPQ,hc] at hright
    exact ⟨by omega,by omega⟩

end
end BDD.GeneralDegree.Multiway
