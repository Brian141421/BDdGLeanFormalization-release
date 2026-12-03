module

public import BDdGLeanFormalization.ExteriorIncidence
import Mathlib.Tactic
import all Mathlib.Data.Finset.Powerset
import all Mathlib.Data.Set.PowersetCard

/-! The two complementary coordinate planes of the FOUR seed. -/

open Module exteriorPower Set

namespace BDD.GeneralDegree.FixedRectangular.Four

@[expose] public section

variable (K : Type*) [Field K]

abbrev Ax := Fin 4

def axes (i : Fin 2) : Finset Ax :=
  if i = 0 then {0, 1} else {2, 3}

noncomputable def planes (i : Fin 2) : Submodule K (Ax → K) :=
  coordinateSpan (Pi.basisFun K Ax) (axes i : Set Ax)

theorem plane_dim (i : Fin 2) : finrank K (planes K i) = 2 := by
  rw [planes, finrank_coordinateSpan_finset]
  fin_cases i <;> decide +kernel

def supports (q a : ℕ) (i : Fin 2) : Finset (powersetCard Ax q) :=
  ((Finset.univ.powersetCard q : Finset (Finset Ax)).attach.map
    ⟨fun (S : ↥(Finset.univ.powersetCard q : Finset (Finset Ax))) => ⟨S.val, (Finset.mem_powersetCard.mp S.property).2⟩,
      fun _ _ h => Subtype.ext (congrArg (fun T : powersetCard Ax q => T.val) h)⟩).filter
    fun S => a ≤ (S.val ∩ axes i).card

@[simp] theorem mem_supports {q a : ℕ} {i : Fin 2} {S : powersetCard Ax q} :
    S ∈ supports q a i ↔ a ≤ (S.val ∩ axes i).card := by
  rw [supports, Finset.mem_filter]
  refine and_iff_right ?_
  let T : ↥(Finset.univ.powersetCard q : Finset (Finset Ax)) :=
    ⟨S.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.property⟩⟩
  exact Finset.mem_map.mpr ⟨T, Finset.mem_attach _ _, Subtype.ext rfl⟩

def total (q a : ℕ) : Finset (powersetCard Ax q) :=
  supports q a 0 ∪ supports q a 1

def cross : Finset (powersetCard Ax 2) :=
  supports 2 1 0 ∩ supports 2 1 1

private theorem supportCount_axes {q : ℕ} (S : powersetCard Ax q) (i : Fin 2) :
    supportCount S.val (axes i : Set Ax) = (S.val ∩ axes i).card := by
  classical
  unfold supportCount
  congr 1
  ext x
  simp

theorem wedgePiece_eq (k : ℕ) (i : Fin 2) :
    wedgePiece (planes K i) k =
      coordinateSpan ((Pi.basisFun K Ax).exteriorPower (k+1))
        (supports (k+1) k i : Set _) := by
  change gradedPart (k+1) (supportFiltration (planes K i) k 1) = _
  rw [planes, graded_supportFiltration_coordinateSpan]
  congr 1
  ext S
  simp [supportCount_axes]

theorem powerPiece_eq (q : ℕ) (i : Fin 2) :
    powerPiece (planes K i) q =
      coordinateSpan ((Pi.basisFun K Ax).exteriorPower q) (supports q q i : Set _) := by
  rw [planes, powerPiece_coordinateSpan]
  congr 1
  ext S
  simp only [Finset.mem_coe, Set.mem_ofPred_eq, mem_supports, Finset.coe_subset]
  have hcard := Set.powersetCard.card_eq S
  exact ⟨fun h => by simp [Finset.inter_eq_left.mpr h, hcard],
    fun h => Finset.inter_eq_left.mp
      (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega))⟩

private theorem sup_coordinateSpans {q : ℕ} (S T : Finset (powersetCard Ax q)) :
    coordinateSpan ((Pi.basisFun K Ax).exteriorPower q) (S : Set _) ⊔
      coordinateSpan ((Pi.basisFun K Ax).exteriorPower q) (T : Set _) =
      coordinateSpan ((Pi.basisFun K Ax).exteriorPower q) ((S ∪ T : Finset _) : Set _) := by
  rw [Finset.coe_union]
  simp only [coordinateSpan, Set.image_union, Submodule.span_union]

private theorem iSup_two {L : Type*} [CompleteLattice L] (f : Fin 2 → L) :
    (⨆ i, f i) = f 0 ⊔ f 1 := by
  apply le_antisymm
  · apply iSup_le
    intro i
    fin_cases i
    · exact le_sup_left
    · exact le_sup_right
  · exact sup_le (le_iSup f 0) (le_iSup f 1)

theorem wedgeSum_eq (k : ℕ) :
    (⨆ i, wedgePiece (planes K i) k) =
      coordinateSpan ((Pi.basisFun K Ax).exteriorPower (k+1)) (total (k+1) k : Set _) := by
  rw [iSup_two, wedgePiece_eq, wedgePiece_eq, sup_coordinateSpans, total]

theorem powerSum_eq (q : ℕ) :
    (⨆ i, powerPiece (planes K i) q) =
      coordinateSpan ((Pi.basisFun K Ax).exteriorPower q) (total q q : Set _) := by
  rw [iSup_two, powerPiece_eq, powerPiece_eq, sup_coordinateSpans, total]

theorem tangent : finrank K ↥(⨆ i, wedgePiece (planes K i) 1) = 6 := by
  rw [wedgeSum_eq, finrank_coordinateSpan_finset]
  decide +kernel

theorem cofactor : finrank K ↥(⨆ i, powerPiece (planes K i) 1) = 4 := by
  rw [powerSum_eq, finrank_coordinateSpan_finset]
  decide +kernel

theorem radial : finrank K ↥(⨆ i, powerPiece (planes K i) 2) = 2 := by
  rw [powerSum_eq, finrank_coordinateSpan_finset]
  decide +kernel

theorem cone : finrank K ↥(⨆ i, wedgePiece (planes K i) 2) = 4 := by
  rw [wedgeSum_eq, finrank_coordinateSpan_finset]
  decide +kernel

noncomputable def crossIndex : Fin 4 ≃ ↥cross :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe]
    decide +kernel)).symm

noncomputable def relation (j : Fin 4) (i : Fin 2) : ⋀[K]^2 (Ax → K) :=
  let v := (Pi.basisFun K Ax).exteriorPower 2 (crossIndex j).val
  if i = 0 then -v else v

theorem relation_mem (j : Fin 4) (i : Fin 2) :
    relation K j i ∈ wedgePiece (planes K i) 1 := by
  have h := Finset.mem_inter.mp (crossIndex j).property
  rw [wedgePiece_eq]
  fin_cases i
  · simpa [relation] using Submodule.neg_mem _ (basis_mem_coordinateSpan
      ((Pi.basisFun K Ax).exteriorPower 2) (P := (supports 2 1 0 : Set _)) h.1)
  · simpa [relation] using basis_mem_coordinateSpan
      ((Pi.basisFun K Ax).exteriorPower 2) (P := (supports 2 1 1 : Set _)) h.2

theorem relation_sum (j : Fin 4) : ∑ i, relation K j i = 0 := by
  simp [Fin.sum_univ_two, relation]

theorem radial_relation :
    finrank K ↥((⨆ i, powerPiece (planes K i) 2) ⊔
      Submodule.span K (range fun j => relation K j 1)) = 6 := by
  have h : Submodule.span K (range fun j => relation K j 1) =
      coordinateSpan ((Pi.basisFun K Ax).exteriorPower 2) (cross : Set _) := by
    rw [coordinateSpan]
    congr 1
    ext v
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨(crossIndex j).val, (crossIndex j).property, by simp [relation]⟩
    · rintro ⟨S, hS, rfl⟩
      obtain ⟨j, hj⟩ := crossIndex.surjective ⟨S, hS⟩
      exact ⟨j, by simp [relation, hj]⟩
  rw [powerSum_eq, h, sup_coordinateSpans, finrank_coordinateSpan_finset]
  decide +kernel

end

end BDD.GeneralDegree.FixedRectangular.Four
