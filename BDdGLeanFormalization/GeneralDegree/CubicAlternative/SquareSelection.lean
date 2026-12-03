module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.SquarePrefix
public import BDdGLeanFormalization.GeneralDegree.CubicPrefix
import Mathlib.Tactic

/-! Keep all marked constituents and any desired number of ordinary planes. -/

open Module exteriorPower ExteriorSquare Set

namespace BDD.GeneralDegree.CubicAlternative

@[expose] public section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

private theorem uniform_upper {I : Type*} [Fintype I] (U : I → Plane K V) :
    finrank K ↥(⨆ i, powerPiece (U i).val 2) ≤ 3*Fintype.card I := by
  let E := (Fintype.equivFin I).symm
  have h := E.surjective.iSup_comp (fun i => powerPiece (U i).val 2)
  rw [← h,Nat.mul_comm]
  exact SmallBlocks.finrank_fin_iSup_le _ (fun i => (finrank_cofactor _ (U (E i)).prop).le)

/-- Independence of any selected indices of an independent square family. -/
theorem square_embedding_rank {I J : Type*} [Fintype I] [Fintype J]
    (U : I → Plane K V) (e : J ↪ I)
    (hfull : finrank K ↥(⨆ i, powerPiece (U i).val 2) = 3*Fintype.card I) :
    finrank K ↥(⨆ j, powerPiece (U (e j)).val 2) = 3*Fintype.card J := by
  classical
  let A := ⨆ j, powerPiece (U (e j)).val 2
  let P (i : I) : Prop := i ∈ range e
  let B := ⨆ i : {i // ¬P i}, powerPiece (U i.val).val 2
  have hAB : A ⊔ B = ⨆ i, powerPiece (U i).val 2 := by
    apply le_antisymm
    · exact sup_le (iSup_le fun j => le_iSup (fun i => powerPiece (U i).val 2) (e j))
        (iSup_le fun j => le_iSup (fun i => powerPiece (U i).val 2) j.val)
    · apply iSup_le
      intro i
      by_cases hi : P i
      · obtain ⟨j,rfl⟩ := hi
        exact (le_iSup (fun j => powerPiece (U (e j)).val 2) j).trans le_sup_left
      · exact (le_iSup (fun j : {i // ¬P i} => powerPiece (U j.val).val 2) ⟨i,hi⟩).trans le_sup_right
  have hCard : Fintype.card {i // ¬P i} + Fintype.card J = Fintype.card I := by
    have h := Fintype.card_subtype_compl P
    have h' : Fintype.card {i // P i} = Fintype.card J :=
      (Fintype.card_congr (Equiv.ofInjective e e.injective)).symm
    have hl := Fintype.card_le_of_injective e e.injective
    omega
  have hA := uniform_upper (fun j => U (e j))
  have hB := uniform_upper (fun j : {i // ¬P i} => U j.val)
  have hle := Submodule.finrank_sup_add_finrank_inf_eq A B
  change finrank K A ≤ _ at hA
  change finrank K B ≤ _ at hB
  rw [hAB,hfull,← hCard,Nat.mul_add] at hle
  change finrank K A = _
  omega

/-- Choose exactly `b` ordinary columns outside the designated marked
columns. The square rank retains every marked constituent. -/
theorem square_select {I G : Type*} [Fintype I] [Fintype G]
    (U : I → Plane K V) (mark : G ↪ I) (b : ℕ)
    (hb : b+Fintype.card G ≤ Fintype.card I)
    (hfull : finrank K ↥(⨆ i, powerPiece (U i).val 2) = 3*Fintype.card I) :
    ∃ ord : Fin b ↪ I, (∀ i j, ord i ≠ mark j) ∧
      finrank K ↥((⨆ i, powerPiece (U (ord i)).val 2) ⊔
        (⨆ j, powerPiece (U (mark j)).val 2)) = 3*(b+Fintype.card G) := by
  classical
  let P (i : I) : Prop := i ∈ range mark
  have hCard : b ≤ Fintype.card {i // ¬P i} := by
    rw [Fintype.card_subtype_compl]
    have h' : Fintype.card {i // P i} = Fintype.card G :=
      (Fintype.card_congr (Equiv.ofInjective mark mark.injective)).symm
    omega
  let ord' : Fin b ↪ {i // ¬P i} :=
    (⟨Fin.castLE hCard,Fin.castLE_injective hCard⟩ : Fin b ↪ _).trans
      (Fintype.equivFin {i // ¬P i}).symm.toEmbedding
  let ord : Fin b ↪ I := ord'.trans ⟨Subtype.val,Subtype.val_injective⟩
  have hn (i : Fin b) (j : G) : ord i ≠ mark j :=
    fun h => (ord' i).prop ⟨j,h.symm⟩
  let e : Fin b ⊕ G ↪ I := ⟨Sum.elim ord mark, by
    intro i j h
    rcases i with i|i <;> rcases j with j|j
    · exact congrArg Sum.inl (ord.injective h)
    · exact (hn i j h).elim
    · exact (hn j i h.symm).elim
    · exact congrArg Sum.inr (mark.injective h)⟩
  refine ⟨ord,hn,?_⟩
  have h := square_embedding_rank U e hfull
  change finrank K ↥(⨆ j : Fin b ⊕ G, powerPiece (U (Sum.elim ord mark j)).val 2) =
      3*Fintype.card (Fin b ⊕ G) at h
  rw [iSup_sum,Fintype.card_sum,Fintype.card_fin] at h
  exact h

end
end BDD.GeneralDegree.CubicAlternative
