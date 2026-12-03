module

public import BDdGLeanFormalization.GeneralDegree.FrameRank
import Mathlib.Tactic

/-! # The six missing coordinates in the diagonal Gr(4,8) normal form -/

open Module Set Set.powersetCard

namespace BDD.GeneralDegree

@[expose] public section

variable {K : Type*} [Field K]

/-- Coordinate planes, the identity graph and the graph of a diagonal operator. -/
def quarticDiagonal (eigenvalues : Fin 4 → K) (p : Fin 4) (i : Fin 4) (j : Fin 8) : K :=
  if p.val = 0 then (if j.val = i.val then 1 else 0)
  else if p.val = 1 then (if j.val = i.val+4 then 1 else 0)
  else if j.val = i.val then 1
  else if j.val = i.val+4 then (if p.val = 2 then 1 else eigenvalues i)
  else 0

private theorem diagonal_eq_zero {eigenvalues : Fin 4 → K} {p i : Fin 4} {j : Fin 8}
    (h : j.val % 4 ≠ i.val) : quarticDiagonal eigenvalues p i j = 0 := by
  have hp : j.val ≠ i.val := by
    intro he
    exact h (by rw [he, Nat.mod_eq_of_lt i.isLt])
  have hq : j.val ≠ i.val+4 := by
    intro he
    exact h (by rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt])
  simp [quarticDiagonal, hp,hq]

private def forbiddenRows : Fin 6 → Fin 4 → Fin 8 :=
  ![![0,1,4,5], ![0,2,4,6], ![0,3,4,7], ![1,2,5,6], ![1,3,5,7], ![2,3,6,7]]

private def absentPairs : Fin 6 → Fin 4 × Fin 4 :=
  ![(2,3),(1,3),(1,2),(0,3),(0,2),(0,1)]

private theorem forbiddenRows_ordered :
    ∀ (i : Fin 6) (j k : Fin 4), j < k → forbiddenRows i j < forbiddenRows i k := by decide +kernel

private theorem forbiddenRows_injective : Function.Injective forbiddenRows :=
  show ∀ i j : Fin 6, forbiddenRows i = forbiddenRows j → i = j by decide +kernel

private theorem absent :
    ∀ (i : Fin 6), (absentPairs i).1 ≠ (absentPairs i).2 ∧
      ∀ j, (forbiddenRows i j).val % 4 ≠ (absentPairs i).1.val ∧
        (forbiddenRows i j).val % 4 ≠ (absentPairs i).2.val := by decide +kernel

private def forbidden (i : Fin 6) : powersetCard (Fin 8) 4 :=
  ofFinEmbEquiv (OrderEmbedding.ofStrictMono (forbiddenRows i) (forbiddenRows_ordered i))

private theorem forbidden_injective : Function.Injective forbidden := by
  intro i j h
  exact forbiddenRows_injective
    (congrArg (fun f : Fin 4 ↪o Fin 8 => (f : Fin 4 → Fin 8)) (ofFinEmbEquiv.injective h))

private theorem quarticDiagonal_forbidden (eigenvalues : Fin 4 → K) (i : Fin 6)
    (c : Fin 4 × (Fin 4 × Fin 8)) : frameMatrix (quarticDiagonal eigenvalues) (forbidden i) c = 0 := by
  rw [frameMatrix, Matrix.of_apply, forbidden, ofFinEmbEquiv.symm_apply_apply]
  obtain ⟨hne,hmissing⟩ := absent i
  by_cases h : (absentPairs i).1 = c.2.1
  · apply Matrix.det_eq_zero_of_row_eq_zero (absentPairs i).2
    intro j
    rw [Matrix.of_apply, ite_eq_right (fun he => hne (h.trans he.symm))]
    exact diagonal_eq_zero (hmissing j).2
  · apply Matrix.det_eq_zero_of_row_eq_zero (absentPairs i).1
    intro j
    rw [Matrix.of_apply, ite_eq_right h]
    exact diagonal_eq_zero (hmissing j).1

/-- All diagonal normal forms have rank at most 64, over any field and for any
diagonal entries. The discarded coordinates have two repeated block labels. -/
theorem quartic_diagonal_upper (eigenvalues : Fin 4 → K) :
    (frameMatrix (quarticDiagonal eigenvalues)).rank ≤ 64 := by
  classical
  let A := frameMatrix (quarticDiagonal eigenvalues)
  let F := Set.range forbidden
  let T := {s : powersetCard (Fin 8) 4 // s ∉ F}
  have hcard : Fintype.card T = 64 := by
    have hF : Fintype.card F = 6 := Fintype.card_congr (Equiv.ofInjective _ forbidden_injective).symm
    have hN : Fintype.card (powersetCard (Fin 8) 4) = 70 := by
      rw [← Nat.card_eq_fintype_card, Set.powersetCard.card]
      norm_num [Nat.card_eq_fintype_card, Nat.choose]
    exact (Fintype.card_subtype_compl (· ∈ F)).trans (by rw [hF,hN])
  let w (s : T) := A.row s.val
  have hspan : Submodule.span K (Set.range A.row) ≤ Submodule.span K (Set.range w) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s,rfl⟩
    by_cases hs : s ∈ F
    · obtain ⟨i,rfl⟩ := hs
      have hz : A.row (forbidden i) = 0 := funext (quarticDiagonal_forbidden eigenvalues i)
      rw [hz]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨⟨s,hs⟩,rfl⟩
  rw [Matrix.rank_eq_finrank_span_row]
  exact (Submodule.finrank_mono hspan).trans ((finrank_range_le_card (R := K) w).trans_eq hcard)

end

end BDD.GeneralDegree
