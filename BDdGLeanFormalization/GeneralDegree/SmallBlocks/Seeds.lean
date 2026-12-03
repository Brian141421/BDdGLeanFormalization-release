module

public import BDdGLeanFormalization.GeneralDegree.SmallBlocks.SeedRanks
import Mathlib.Tactic

/-! # Closed FIVE and TWO ranks from the supplied signed probes -/

open Module Matrix Set exteriorPower

namespace BDD.GeneralDegree.SmallBlocks

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

private def pairIndex (j : Fin 3) : Fin 2 → Fin 3 := ![![0,1],![0,2],![1,2]] j

namespace Five
open SeedData.Five
open SeedData (finAt)

def framesActual : Frames 3 4 where
  bases := Frames.data frames complements
  unitDet i := by
    have check : ∀ j : Fin 3,
        let d := certificateDet 7 (Matrix.of (Frames.data (s := 3) (c := 4) frames complements j))
        d = 1 ∨ d = -1 := by decide +kernel
    rcases check i with h|h <;> rw [h] <;> simp

private def row2Raw (i : Fin 21) : Fin 2 → Fin 7 := rowsAt (by decide) rows2 i.val

private theorem row2Strict (i : Fin 21) : StrictMono (row2Raw i) := by
  have h : ∀ (a : Fin 21) (b c : Fin 2), b < c → row2Raw a b < row2Raw a c := by decide +kernel
  exact fun a b hab => h i a b hab

private def row2 (i : Fin 21) : Fin 2 ↪o Fin 7 :=
  OrderEmbedding.ofStrictMono (row2Raw i) (row2Strict i)

private theorem row2Surj : Function.Surjective row2 := by
  apply rows_surjective row2 _ (by decide)
  have h : ∀ i j : Fin 21, (∀ a : Fin 2, row2Raw i a = row2Raw j a) → i = j := by decide +kernel
  intro i j hij
  exact h i j (fun a => congrArg (fun e : Fin 2 ↪o Fin 7 => e a) hij)

private def row3Raw (i : Fin 35) : Fin 3 → Fin 7 := rowsAt (by decide) rows3 i.val

private theorem row3Strict (i : Fin 35) : StrictMono (row3Raw i) := by
  have h : ∀ (a : Fin 35) (b c : Fin 3), b < c → row3Raw a b < row3Raw a c := by decide +kernel
  exact fun a b hab => h i a b hab

private def row3 (i : Fin 35) : Fin 3 ↪o Fin 7 :=
  OrderEmbedding.ofStrictMono (row3Raw i) (row3Strict i)

private theorem row3Surj : Function.Surjective row3 := by
  apply rows_surjective row3 _ (by decide)
  have h : ∀ i j : Fin 35, (∀ a : Fin 3, row3Raw i a = row3Raw j a) → i = j := by decide +kernel
  intro i j hij
  exact h i j (fun a => congrArg (fun e : Fin 3 ↪o Fin 7 => e a) hij)

private def row4Raw (i : Fin 35) : Fin 4 → Fin 7 := rowsAt (by decide) rows4 i.val

private theorem row4Strict (i : Fin 35) : StrictMono (row4Raw i) := by
  have h : ∀ (a : Fin 35) (b c : Fin 4), b < c → row4Raw a b < row4Raw a c := by decide +kernel
  exact fun a b hab => h i a b hab

private def row4 (i : Fin 35) : Fin 4 ↪o Fin 7 :=
  OrderEmbedding.ofStrictMono (row4Raw i) (row4Strict i)

private theorem row4Surj : Function.Surjective row4 := by
  apply rows_surjective row4 _ (by decide)
  have h : ∀ i j : Fin 35, (∀ a : Fin 4, row4Raw i a = row4Raw j a) → i = j := by decide +kernel
  intro i j hij
  exact h i j (fun a => congrArg (fun e : Fin 4 ↪o Fin 7 => e a) hij)

abbrev tangentMatrix : Matrix (Fin 35) (Fin 39) ℤ :=
  coeffMatrix (n := 7) (p := 3) (by decide) rows3 tangentWedges

private theorem tangentFrames_match (j : Fin 39) :
    frameAt 7 3 (tangentWedges.getD j.val []) =
      framesActual.tangentFrame ((Frames.tangentIndex (s := 3) (c := 4)).symm j).1 ((Frames.tangentIndex (s := 3) (c := 4)).symm j).2 := by
  have h : ∀ (z : Fin 39) (a : Fin 3) (b : Fin 7),
      frameAt 7 3 (tangentWedges.getD z.val []) a b =
        framesActual.tangentFrame ((Frames.tangentIndex (s := 3) (c := 4)).symm z).1 ((Frames.tangentIndex (s := 3) (c := 4)).symm z).2 a b :=
    by decide +kernel
  exact funext fun a => funext (h j a)

private def firstRow : Fin 26 → Fin 35 :=
  fun i => finAt _ (by decide) first_tangent_rows i.val
private def firstCol (i : Fin 26) : Fin 39 := i.castLE (by decide)
private def quotientRow : Fin 8 → Fin 35 :=
  fun i => finAt _ (by decide) quotient_rows (quotientProbeRows.getD i.val 0)
private def pivotCol (i : Fin 8) : Fin 39 :=
  finAt _ (by decide) (quotient_pivot_cols.map (fun j => 26+j)) i.val
private def freeCol (i : Fin 5) : Fin 39 :=
  finAt _ (by decide) (free_cols.map (fun j => 26+j)) i.val

private def firstSigns : Matrix (Fin 26) (Fin 26) ℤ :=
  Matrix.diagonal (fun i => tangentMatrix (firstRow i) (firstCol i))

private theorem first_left_inv :
    firstSigns * tangentMatrix.submatrix firstRow firstCol = 1 := by
  have he : ∀ i j : Fin 26,
      ((firstSigns * tangentMatrix.submatrix firstRow firstCol) i j) =
        if i = j then 1 else 0 := by
    simp only [firstSigns,Matrix.diagonal_mul,Matrix.submatrix_apply]
    decide +kernel
  ext i j
  simpa only [Matrix.one_apply] using he i j

private theorem first_zero : tangentMatrix.submatrix quotientRow firstCol = 0 := by
  have h : ∀ (i : Fin 8) (j : Fin 26), tangentMatrix (quotientRow i) (firstCol j) = 0 := by decide +kernel
  ext i j
  exact h i j

private theorem quotient_matches : tangentMatrix.submatrix quotientRow pivotCol = quotientMinor := by
  have h : ∀ i j : Fin 8, tangentMatrix (quotientRow i) (pivotCol j) - quotientMinor i j = 0 := by decide +kernel
  ext i j
  exact sub_eq_zero.mp (h i j)

private theorem free_identity : relation_coefficients.submatrix freeCol id = 1 := by
  have h : ∀ i j : Fin 5, relation_coefficients (freeCol i) j = if i=j then 1 else 0 := by decide +kernel
  ext i j
  simpa only [Matrix.one_apply,Matrix.submatrix_apply,id_eq] using h i j

theorem relations_checked : tangentMatrix * relation_coefficients = 0 := by
  have h : ∀ (i : Fin 35) (j : Fin 5),
      (∑ a : Fin 39, if relation_coefficients a j = 0 then 0 else
        tangentMatrix i a * relation_coefficients a j) = 0 := by decide +kernel
  ext i j
  simpa only [Matrix.mul_apply,Matrix.zero_apply,ite_eq_right_iff] using
    (calc
      (∑ a : Fin 39, tangentMatrix i a * relation_coefficients a j) =
          ∑ a, if relation_coefficients a j = 0 then 0 else
            tangentMatrix i a * relation_coefficients a j := by
        apply Finset.sum_congr rfl
        intro a _
        split <;> simp_all
      _ = 0 := h i j)

theorem tangent_rank (K : Type*) [Field K] :
    finrank K ↥(⨆ i, wedgePiece (framesActual.plane K i) 2) = 34 := by
  rw [framesActual.tangent_rank K rows3 tangentWedges row3 (fun _ _ => rfl) row3Surj tangentFrames_match]
  apply le_antisymm
  · simpa only [Fintype.card_fin] using rank_cast_le_of_relations K freeCol relations_checked free_identity
  · have hi := rank_cast_ge_of_quotient K firstRow quotientRow firstCol pivotCol
      first_left_inv first_zero (quotient_matches ▸ quotientInverse_ok)
    simpa only [Fintype.card_fin] using hi

theorem relation_sum (K : Type*) [Field K] (j : Fin 5) :
    ∑ i, framesActual.relation K relation_coefficients j i = 0 :=
  framesActual.relation_sum_zero K relation_coefficients rows3 tangentWedges row3 (fun _ _ => rfl)
    row3Surj tangentFrames_match relations_checked j

private def cofactorMatrix : Matrix (Fin 21) (Fin 9) ℤ :=
  coeffMatrix (n := 7) (p := 2) (by decide) rows2 cofactorWedges

private def cofactorRow : Fin 9 → Fin 21 :=
  fun i => finAt _ (by decide) cofactorProbeRows i.val

private theorem cofactor_minor_eq : cofactorMatrix.submatrix cofactorRow id = cofactorMinor := by
  have h : ∀ i j : Fin 9, cofactorMatrix (cofactorRow i) j - cofactorMinor i j = 0 := by decide +kernel
  ext i j
  exact sub_eq_zero.mp (h i j)

private def cofactorFrame (j : Fin 9) : Fin 2 → Fin 7 → ℤ :=
  framesActual.frame ((finProdFinEquiv (m := 3) (n := 3)).symm j).1 ∘ pairIndex ((finProdFinEquiv (m := 3) (n := 3)).symm j).2

private theorem cofactor_frame_eq (j : Fin 9) :
    frameAt 7 2 (cofactorWedges.getD j.val []) = cofactorFrame j := by
  have h : ∀ (j : Fin 9) (a : Fin 2) (b : Fin 7),
      frameAt 7 2 (cofactorWedges.getD j.val []) a b = cofactorFrame j a b := by decide +kernel
  exact funext fun a => funext (h j a)

theorem cofactor_rank (K : Type*) [Field K] :
    finrank K ↥(⨆ i, powerPiece (framesActual.plane K i) 2) = 9 := by
  apply le_antisymm
  · have hu := finrank_fin_iSup_le (K := K) (fun i => powerPiece (framesActual.plane K i) 2)
      (d := 3) (fun i => by rw [finrank_cofactor _ (framesActual.plane_dim K i)])
    exact hu
  · apply finrank_seed_lower (by decide) rows2 cofactorWedges row2 (fun _ _ => rfl)
      row2Surj (m := 9)
    · intro j
      rw [cofactor_frame_eq]
      let ij : Fin 3 × Fin 3 := (finProdFinEquiv (m := 3) (n := 3)).symm j
      exact Submodule.mem_iSup_of_mem ij.1 (framesActual.cofactor_mem K ij.1 (pairIndex ij.2))
    · have him : cofactorInverse * cofactorMatrix.submatrix cofactorRow id = 1 := by
        rw [cofactor_minor_eq,cofactorInverse_ok]
      simpa only [Fintype.card_fin,cofactorMatrix] using rank_cast_of_minor (K := K) cofactorRow id him

private def radialMatrix : Matrix (Fin 35) (Fin 3) ℤ :=
  coeffMatrix (n := 7) (p := 3) (by decide) rows3 radialWedges

private def radialRow : Fin 3 → Fin 35 :=
  fun i => finAt _ (by decide) radialProbeRows i.val

private theorem radial_minor_eq : radialMatrix.submatrix radialRow id = radialMinor := by
  have h : ∀ i j : Fin 3, radialMatrix (radialRow i) j - radialMinor i j = 0 := by decide +kernel
  ext i j
  exact sub_eq_zero.mp (h i j)

private def radialFrame (j : Fin 3) : Fin 3 → Fin 7 → ℤ :=
  framesActual.frame j

private theorem radial_frame_eq (j : Fin 3) :
    frameAt 7 3 (radialWedges.getD j.val []) = radialFrame j := by
  have h : ∀ (j : Fin 3) (a : Fin 3) (b : Fin 7),
      frameAt 7 3 (radialWedges.getD j.val []) a b = radialFrame j a b := by decide +kernel
  exact funext fun a => funext (h j a)

theorem radial_rank (K : Type*) [Field K] :
    finrank K ↥(⨆ i, powerPiece (framesActual.plane K i) 3) = 3 := by
  apply le_antisymm
  · have hu := finrank_fin_iSup_le (K := K) (fun i => powerPiece (framesActual.plane K i) 3)
      (d := 1) (fun i => by rw [finrank_radial _ (framesActual.plane_dim K i)])
    exact hu
  · apply finrank_seed_lower (by decide) rows3 radialWedges row3 (fun _ _ => rfl)
      row3Surj (m := 3)
    · intro j
      rw [radial_frame_eq]
      exact Submodule.mem_iSup_of_mem j (framesActual.radial_mem K j)
    · have him : radialInverse * radialMatrix.submatrix radialRow id = 1 := by
        rw [radial_minor_eq,radialInverse_ok]
      simpa only [Fintype.card_fin,radialMatrix] using rank_cast_of_minor (K := K) radialRow id him

private def coneMatrix : Matrix (Fin 35) (Fin 12) ℤ :=
  coeffMatrix (n := 7) (p := 4) (by decide) rows4 coneWedges

private def coneRow : Fin 12 → Fin 35 :=
  fun i => finAt _ (by decide) coneProbeRows i.val

private theorem cone_minor_eq : coneMatrix.submatrix coneRow id = coneMinor := by
  have h : ∀ i j : Fin 12, coneMatrix (coneRow i) j - coneMinor i j = 0 := by decide +kernel
  ext i j
  exact sub_eq_zero.mp (h i j)

private def coneFrame (j : Fin 12) : Fin 4 → Fin 7 → ℤ :=
  Fin.lastCases (framesActual.complement ((finProdFinEquiv (m := 3) (n := 4)).symm j).1 ((finProdFinEquiv (m := 3) (n := 4)).symm j).2)
        (framesActual.frame ((finProdFinEquiv (m := 3) (n := 4)).symm j).1)

private theorem cone_frame_eq (j : Fin 12) :
    frameAt 7 4 (coneWedges.getD j.val []) = coneFrame j := by
  have h : ∀ (j : Fin 12) (a : Fin 4) (b : Fin 7),
      frameAt 7 4 (coneWedges.getD j.val []) a b = coneFrame j a b := by decide +kernel
  exact funext fun a => funext (h j a)

theorem cone_rank (K : Type*) [Field K] :
    finrank K ↥(⨆ i, wedgePiece (framesActual.plane K i) 3) = 12 := by
  apply le_antisymm
  · have hu := finrank_fin_iSup_le (K := K) (fun i => wedgePiece (framesActual.plane K i) 3)
      (d := 4) (fun i => by rw [finrank_cone _ (framesActual.plane_dim K i), Module.finrank_pi, Fintype.card_fin])
    exact hu
  · apply finrank_seed_lower (by decide) rows4 coneWedges row4 (fun _ _ => rfl)
      row4Surj (m := 12)
    · intro j
      rw [cone_frame_eq]
      let ij : Fin 3 × Fin 4 := (finProdFinEquiv (m := 3) (n := 4)).symm j
      exact Submodule.mem_iSup_of_mem ij.1 (framesActual.cone_mem K ij.1 ij.2)
    · have him : coneInverse * coneMatrix.submatrix coneRow id = 1 := by
        rw [cone_minor_eq,coneInverse_ok]
      simpa only [Fintype.card_fin,coneMatrix] using rank_cast_of_minor (K := K) coneRow id him

/-- These are the actual last components of the verified relations. -/
private theorem relation_last_probe (K : Type*) [Field K] (row : Fin 35) (j : Fin 5) :
    coordProbe K (row3 row) (framesActual.relation K relation_coefficients j (Fin.last 2)) =
      (last_components row j : K) := by
  rw [framesActual.relation_probe K relation_coefficients rows3 tangentWedges row3
    (fun _ _ => rfl) tangentFrames_match]
  have h : ∀ (i : Fin 35) (j : Fin 5),
      (∑ t : Fin 13, tangentMatrix i (Frames.columnInPlane (c := 4) (Fin.last 2) t) *
        relation_coefficients (Frames.columnInPlane (c := 4) (Fin.last 2) t) j) -
          last_components i j = 0 := by decide +kernel
  exact congrArg (Int.cast : ℤ → K) (sub_eq_zero.mp (h row j))

private def extraRow (i : Fin 8) : Fin 35 :=
  finAt _ (by decide) radialPlusLastProbeRows i.val

private theorem extraMinor_radial (i : Fin 8) (j : Fin 3) :
    radialMatrix (extraRow i) j = radialPlusLastMinor i (j.castAdd 5) := by
  have h : ∀ (i : Fin 8) (j : Fin 3),
      radialMatrix (extraRow i) j - radialPlusLastMinor i (j.castAdd 5) = 0 := by decide +kernel
  exact sub_eq_zero.mp (h i j)

private theorem extraMinor_relation (i : Fin 8) (j : Fin 5) :
    last_components (extraRow i) j = radialPlusLastMinor i (Fin.natAdd 3 j) := by
  have h : ∀ (i : Fin 8) (j : Fin 5),
      last_components (extraRow i) j - radialPlusLastMinor i (Fin.natAdd 3 j) = 0 := by decide +kernel
  exact sub_eq_zero.mp (h i j)

theorem radial_relation_rank (K : Type*) [Field K] :
    finrank K ↥((⨆ i, powerPiece (framesActual.plane K i) 3) ⊔
      Submodule.span K (range fun j : Fin 5 =>
        framesActual.relation K relation_coefficients j (Fin.last 2))) = 8 := by
  let Z := ⨆ i, powerPiece (framesActual.plane K i) 3
  let Y := Submodule.span K (range fun j : Fin 5 =>
    framesActual.relation K relation_coefficients j (Fin.last 2))
  let v : Fin (3+5) → ⋀[K]^3 (Fin 7 → K) :=
    (Sum.elim (fun j => wedgeAt K (framesActual.frame j))
      (fun j => framesActual.relation K relation_coefficients j (Fin.last 2))) ∘
        (finSumFinEquiv (m := 3) (n := 5)).symm
  apply le_antisymm
  · have hd := Submodule.finrank_sup_add_finrank_inf_eq Z Y
    have hZ : finrank K Z = 3 := radial_rank K
    have hY : finrank K Y ≤ 5 := by
      simpa only [Y,Fintype.card_fin,Set.finrank] using
        (finrank_range_le_card (R := K) (fun j : Fin 5 =>
          framesActual.relation K relation_coefficients j (Fin.last 2)))
    change finrank K ↥(Z ⊔ Y) ≤ _
    omega
  · have hi : LinearIndependent K v := by
      apply independent_of_probes (fun i => coordProbe K (row3 (extraRow i))) v radialPlusLastInverse_ok
      intro i j
      obtain ⟨k,rfl⟩ := (finSumFinEquiv (m := 3) (n := 5)).surjective j
      cases k with
      | inl k =>
        simp only [v,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl]
        change coordProbe K (row3 (extraRow i)) (wedgeAt K (framesActual.frame k)) =
          (radialPlusLastMinor i (k.castAdd 5) : K)
        rw [← extraMinor_radial,coordProbe_apply]
        have he := radial_frame_eq k
        change frameAt 7 3 (radialWedges.getD k.val []) = framesActual.frame k at he
        rw [← he]
        rfl
      | inr k =>
        simp only [v,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inr]
        change coordProbe K (row3 (extraRow i))
          (framesActual.relation K relation_coefficients k (Fin.last 2)) =
            (radialPlusLastMinor i (Fin.natAdd 3 k) : K)
        rw [relation_last_probe,extraMinor_relation]
    have hle : Submodule.span K (range v) ≤ Z ⊔ Y := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      obtain ⟨k,rfl⟩ := (finSumFinEquiv (m := 3) (n := 5)).surjective j
      cases k with
      | inl k =>
        simpa only [v,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl,SetLike.mem_coe] using
          (show Z ≤ Z ⊔ Y from le_sup_left) (Submodule.mem_iSup_of_mem k (framesActual.radial_mem K k))
      | inr k =>
        have hk : framesActual.relation K relation_coefficients k (Fin.last 2) ∈ Y :=
          Submodule.subset_span (mem_range_self k)
        simpa only [v,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inr,SetLike.mem_coe] using
          (show Y ≤ Z ⊔ Y from le_sup_right) hk
    have hcard := finrank_span_eq_card hi
    exact (by simpa only [Fintype.card_fin] using hcard.ge : 8 ≤
      finrank K (Submodule.span K (range v))).trans (Submodule.finrank_mono hle)

end Five

namespace Two
open SeedData.Two
open SeedData (finAt)

def framesActual : Frames 4 6 where
  bases := Frames.data frames complements
  unitDet i := by
    have check : ∀ j : Fin 4,
        let d := certificateDet 9 (Matrix.of (Frames.data (s := 4) (c := 6) frames complements j))
        d = 1 ∨ d = -1 := by decide +kernel
    rcases check i with h|h <;> rw [h] <;> simp

private def row2Raw (i : Fin 36) : Fin 2 → Fin 9 := rowsAt (by decide) rows2 i.val

private theorem row2Strict (i : Fin 36) : StrictMono (row2Raw i) := by
  have h : ∀ (a : Fin 36) (b c : Fin 2), b < c → row2Raw a b < row2Raw a c := by decide +kernel
  exact fun a b hab => h i a b hab

private def row2 (i : Fin 36) : Fin 2 ↪o Fin 9 :=
  OrderEmbedding.ofStrictMono (row2Raw i) (row2Strict i)

private theorem row2Surj : Function.Surjective row2 := by
  apply rows_surjective row2 _ (by decide)
  have h : ∀ i j : Fin 36, (∀ a : Fin 2, row2Raw i a = row2Raw j a) → i = j := by decide +kernel
  intro i j hij
  exact h i j (fun a => congrArg (fun e : Fin 2 ↪o Fin 9 => e a) hij)

private def row3Raw (i : Fin 84) : Fin 3 → Fin 9 := rowsAt (by decide) rows3 i.val

private theorem row3Strict (i : Fin 84) : StrictMono (row3Raw i) := by
  have h : ∀ (a : Fin 84) (b c : Fin 3), b < c → row3Raw a b < row3Raw a c := by decide +kernel
  exact fun a b hab => h i a b hab

private def row3 (i : Fin 84) : Fin 3 ↪o Fin 9 :=
  OrderEmbedding.ofStrictMono (row3Raw i) (row3Strict i)

private theorem row3Surj : Function.Surjective row3 := by
  apply rows_surjective row3 _ (by decide)
  have h : ∀ i j : Fin 84, (∀ a : Fin 3, row3Raw i a = row3Raw j a) → i = j := by decide +kernel
  intro i j hij
  exact h i j (fun a => congrArg (fun e : Fin 3 ↪o Fin 9 => e a) hij)

private def row4Raw (i : Fin 126) : Fin 4 → Fin 9 := rowsAt (by decide) rows4 i.val

private theorem row4Strict (i : Fin 126) : StrictMono (row4Raw i) := by
  have h : ∀ (a : Fin 126) (b c : Fin 4), b < c → row4Raw a b < row4Raw a c := by decide +kernel
  exact fun a b hab => h i a b hab

private def row4 (i : Fin 126) : Fin 4 ↪o Fin 9 :=
  OrderEmbedding.ofStrictMono (row4Raw i) (row4Strict i)

private theorem row4Surj : Function.Surjective row4 := by
  apply rows_surjective row4 _ (by decide)
  have h : ∀ i j : Fin 126, (∀ a : Fin 4, row4Raw i a = row4Raw j a) → i = j := by decide +kernel
  intro i j hij
  exact h i j (fun a => congrArg (fun e : Fin 4 ↪o Fin 9 => e a) hij)

abbrev tangentMatrix : Matrix (Fin 84) (Fin 76) ℤ :=
  coeffMatrix (n := 9) (p := 3) (by decide) rows3 tangentWedges

private theorem tangentFrames_match (j : Fin 76) :
    frameAt 9 3 (tangentWedges.getD j.val []) =
      framesActual.tangentFrame ((Frames.tangentIndex (s := 4) (c := 6)).symm j).1 ((Frames.tangentIndex (s := 4) (c := 6)).symm j).2 := by
  have h : ∀ (z : Fin 76) (a : Fin 3) (b : Fin 9),
      frameAt 9 3 (tangentWedges.getD z.val []) a b =
        framesActual.tangentFrame ((Frames.tangentIndex (s := 4) (c := 6)).symm z).1 ((Frames.tangentIndex (s := 4) (c := 6)).symm z).2 a b :=
    by decide +kernel
  exact funext fun a => funext (h j a)

private def firstRow : Fin 57 → Fin 84 :=
  fun i => finAt _ (by decide) first_tangent_rows i.val
private def firstCol (i : Fin 57) : Fin 76 := i.castLE (by decide)
private def quotientRow : Fin 17 → Fin 84 :=
  fun i => finAt _ (by decide) quotient_rows (quotientProbeRows.getD i.val 0)
private def pivotCol (i : Fin 17) : Fin 76 :=
  finAt _ (by decide) (quotient_pivot_cols.map (fun j => 57+j)) i.val
private def freeCol (i : Fin 2) : Fin 76 :=
  finAt _ (by decide) (free_cols.map (fun j => 57+j)) i.val

private def firstSigns : Matrix (Fin 57) (Fin 57) ℤ :=
  Matrix.diagonal (fun i => tangentMatrix (firstRow i) (firstCol i))

private theorem first_left_inv :
    firstSigns * tangentMatrix.submatrix firstRow firstCol = 1 := by
  have he : ∀ i j : Fin 57,
      ((firstSigns * tangentMatrix.submatrix firstRow firstCol) i j) =
        if i = j then 1 else 0 := by
    simp only [firstSigns,Matrix.diagonal_mul,Matrix.submatrix_apply]
    decide +kernel
  ext i j
  simpa only [Matrix.one_apply] using he i j

private theorem first_zero : tangentMatrix.submatrix quotientRow firstCol = 0 := by
  have h : ∀ (i : Fin 17) (j : Fin 57), tangentMatrix (quotientRow i) (firstCol j) = 0 := by decide +kernel
  ext i j
  exact h i j

private theorem quotient_matches : tangentMatrix.submatrix quotientRow pivotCol = quotientMinor := by
  have h : ∀ i j : Fin 17, tangentMatrix (quotientRow i) (pivotCol j) - quotientMinor i j = 0 := by decide +kernel
  ext i j
  exact sub_eq_zero.mp (h i j)

private theorem free_identity : relation_coefficients.submatrix freeCol id = 1 := by
  have h : ∀ i j : Fin 2, relation_coefficients (freeCol i) j = if i=j then 1 else 0 := by decide +kernel
  ext i j
  simpa only [Matrix.one_apply,Matrix.submatrix_apply,id_eq] using h i j

theorem relations_checked : tangentMatrix * relation_coefficients = 0 := by
  have h : ∀ (i : Fin 84) (j : Fin 2),
      (∑ a : Fin 76, if relation_coefficients a j = 0 then 0 else
        tangentMatrix i a * relation_coefficients a j) = 0 := by decide +kernel
  ext i j
  simpa only [Matrix.mul_apply,Matrix.zero_apply,ite_eq_right_iff] using
    (calc
      (∑ a : Fin 76, tangentMatrix i a * relation_coefficients a j) =
          ∑ a, if relation_coefficients a j = 0 then 0 else
            tangentMatrix i a * relation_coefficients a j := by
        apply Finset.sum_congr rfl
        intro a _
        split <;> simp_all
      _ = 0 := h i j)

theorem tangent_rank (K : Type*) [Field K] :
    finrank K ↥(⨆ i, wedgePiece (framesActual.plane K i) 2) = 74 := by
  rw [framesActual.tangent_rank K rows3 tangentWedges row3 (fun _ _ => rfl) row3Surj tangentFrames_match]
  apply le_antisymm
  · simpa only [Fintype.card_fin] using rank_cast_le_of_relations K freeCol relations_checked free_identity
  · have hi := rank_cast_ge_of_quotient K firstRow quotientRow firstCol pivotCol
      first_left_inv first_zero (quotient_matches ▸ quotientInverse_ok)
    simpa only [Fintype.card_fin] using hi

theorem relation_sum (K : Type*) [Field K] (j : Fin 2) :
    ∑ i, framesActual.relation K relation_coefficients j i = 0 :=
  framesActual.relation_sum_zero K relation_coefficients rows3 tangentWedges row3 (fun _ _ => rfl)
    row3Surj tangentFrames_match relations_checked j

private def cofactorMatrix : Matrix (Fin 36) (Fin 12) ℤ :=
  coeffMatrix (n := 9) (p := 2) (by decide) rows2 cofactorWedges

private def cofactorRow : Fin 12 → Fin 36 :=
  fun i => finAt _ (by decide) cofactorProbeRows i.val

private theorem cofactor_minor_eq : cofactorMatrix.submatrix cofactorRow id = cofactorMinor := by
  have h : ∀ i j : Fin 12, cofactorMatrix (cofactorRow i) j - cofactorMinor i j = 0 := by decide +kernel
  ext i j
  exact sub_eq_zero.mp (h i j)

private def cofactorFrame (j : Fin 12) : Fin 2 → Fin 9 → ℤ :=
  framesActual.frame ((finProdFinEquiv (m := 4) (n := 3)).symm j).1 ∘ pairIndex ((finProdFinEquiv (m := 4) (n := 3)).symm j).2

private theorem cofactor_frame_eq (j : Fin 12) :
    frameAt 9 2 (cofactorWedges.getD j.val []) = cofactorFrame j := by
  have h : ∀ (j : Fin 12) (a : Fin 2) (b : Fin 9),
      frameAt 9 2 (cofactorWedges.getD j.val []) a b = cofactorFrame j a b := by decide +kernel
  exact funext fun a => funext (h j a)

theorem cofactor_rank (K : Type*) [Field K] :
    finrank K ↥(⨆ i, powerPiece (framesActual.plane K i) 2) = 12 := by
  apply le_antisymm
  · have hu := finrank_fin_iSup_le (K := K) (fun i => powerPiece (framesActual.plane K i) 2)
      (d := 3) (fun i => by rw [finrank_cofactor _ (framesActual.plane_dim K i)])
    exact hu
  · apply finrank_seed_lower (by decide) rows2 cofactorWedges row2 (fun _ _ => rfl)
      row2Surj (m := 12)
    · intro j
      rw [cofactor_frame_eq]
      let ij : Fin 4 × Fin 3 := (finProdFinEquiv (m := 4) (n := 3)).symm j
      exact Submodule.mem_iSup_of_mem ij.1 (framesActual.cofactor_mem K ij.1 (pairIndex ij.2))
    · have him : cofactorInverse * cofactorMatrix.submatrix cofactorRow id = 1 := by
        rw [cofactor_minor_eq,cofactorInverse_ok]
      simpa only [Fintype.card_fin,cofactorMatrix] using rank_cast_of_minor (K := K) cofactorRow id him

private def radialMatrix : Matrix (Fin 84) (Fin 4) ℤ :=
  coeffMatrix (n := 9) (p := 3) (by decide) rows3 radialWedges

private def radialRow : Fin 4 → Fin 84 :=
  fun i => finAt _ (by decide) radialProbeRows i.val

private theorem radial_minor_eq : radialMatrix.submatrix radialRow id = radialMinor := by
  have h : ∀ i j : Fin 4, radialMatrix (radialRow i) j - radialMinor i j = 0 := by decide +kernel
  ext i j
  exact sub_eq_zero.mp (h i j)

private def radialFrame (j : Fin 4) : Fin 3 → Fin 9 → ℤ :=
  framesActual.frame j

private theorem radial_frame_eq (j : Fin 4) :
    frameAt 9 3 (radialWedges.getD j.val []) = radialFrame j := by
  have h : ∀ (j : Fin 4) (a : Fin 3) (b : Fin 9),
      frameAt 9 3 (radialWedges.getD j.val []) a b = radialFrame j a b := by decide +kernel
  exact funext fun a => funext (h j a)

theorem radial_rank (K : Type*) [Field K] :
    finrank K ↥(⨆ i, powerPiece (framesActual.plane K i) 3) = 4 := by
  apply le_antisymm
  · have hu := finrank_fin_iSup_le (K := K) (fun i => powerPiece (framesActual.plane K i) 3)
      (d := 1) (fun i => by rw [finrank_radial _ (framesActual.plane_dim K i)])
    exact hu
  · apply finrank_seed_lower (by decide) rows3 radialWedges row3 (fun _ _ => rfl)
      row3Surj (m := 4)
    · intro j
      rw [radial_frame_eq]
      exact Submodule.mem_iSup_of_mem j (framesActual.radial_mem K j)
    · have him : radialInverse * radialMatrix.submatrix radialRow id = 1 := by
        rw [radial_minor_eq,radialInverse_ok]
      simpa only [Fintype.card_fin,radialMatrix] using rank_cast_of_minor (K := K) radialRow id him

private def coneMatrix : Matrix (Fin 126) (Fin 24) ℤ :=
  coeffMatrix (n := 9) (p := 4) (by decide) rows4 coneWedges

private def coneRow : Fin 24 → Fin 126 :=
  fun i => finAt _ (by decide) coneProbeRows i.val

private theorem cone_minor_eq : coneMatrix.submatrix coneRow id = coneMinor := by
  have h : ∀ i j : Fin 24, coneMatrix (coneRow i) j - coneMinor i j = 0 := by decide +kernel
  ext i j
  exact sub_eq_zero.mp (h i j)

private def coneFrame (j : Fin 24) : Fin 4 → Fin 9 → ℤ :=
  Fin.lastCases (framesActual.complement ((finProdFinEquiv (m := 4) (n := 6)).symm j).1 ((finProdFinEquiv (m := 4) (n := 6)).symm j).2)
        (framesActual.frame ((finProdFinEquiv (m := 4) (n := 6)).symm j).1)

private theorem cone_frame_eq (j : Fin 24) :
    frameAt 9 4 (coneWedges.getD j.val []) = coneFrame j := by
  have h : ∀ (j : Fin 24) (a : Fin 4) (b : Fin 9),
      frameAt 9 4 (coneWedges.getD j.val []) a b = coneFrame j a b := by decide +kernel
  exact funext fun a => funext (h j a)

theorem cone_rank (K : Type*) [Field K] :
    finrank K ↥(⨆ i, wedgePiece (framesActual.plane K i) 3) = 24 := by
  apply le_antisymm
  · have hu := finrank_fin_iSup_le (K := K) (fun i => wedgePiece (framesActual.plane K i) 3)
      (d := 6) (fun i => by rw [finrank_cone _ (framesActual.plane_dim K i), Module.finrank_pi, Fintype.card_fin])
    exact hu
  · apply finrank_seed_lower (by decide) rows4 coneWedges row4 (fun _ _ => rfl)
      row4Surj (m := 24)
    · intro j
      rw [cone_frame_eq]
      let ij : Fin 4 × Fin 6 := (finProdFinEquiv (m := 4) (n := 6)).symm j
      exact Submodule.mem_iSup_of_mem ij.1 (framesActual.cone_mem K ij.1 ij.2)
    · have him : coneInverse * coneMatrix.submatrix coneRow id = 1 := by
        rw [cone_minor_eq,coneInverse_ok]
      simpa only [Fintype.card_fin,coneMatrix] using rank_cast_of_minor (K := K) coneRow id him

/-- These are the actual last components of the verified relations. -/
private theorem relation_last_probe (K : Type*) [Field K] (row : Fin 84) (j : Fin 2) :
    coordProbe K (row3 row) (framesActual.relation K relation_coefficients j (Fin.last 3)) =
      (last_components row j : K) := by
  rw [framesActual.relation_probe K relation_coefficients rows3 tangentWedges row3
    (fun _ _ => rfl) tangentFrames_match]
  have h : ∀ (i : Fin 84) (j : Fin 2),
      (∑ t : Fin 19, tangentMatrix i (Frames.columnInPlane (c := 6) (Fin.last 3) t) *
        relation_coefficients (Frames.columnInPlane (c := 6) (Fin.last 3) t) j) -
          last_components i j = 0 := by decide +kernel
  exact congrArg (Int.cast : ℤ → K) (sub_eq_zero.mp (h row j))

private def extraRow (i : Fin 6) : Fin 84 :=
  finAt _ (by decide) radialPlusLastProbeRows i.val

private theorem extraMinor_radial (i : Fin 6) (j : Fin 4) :
    radialMatrix (extraRow i) j = radialPlusLastMinor i (j.castAdd 2) := by
  have h : ∀ (i : Fin 6) (j : Fin 4),
      radialMatrix (extraRow i) j - radialPlusLastMinor i (j.castAdd 2) = 0 := by decide +kernel
  exact sub_eq_zero.mp (h i j)

private theorem extraMinor_relation (i : Fin 6) (j : Fin 2) :
    last_components (extraRow i) j = radialPlusLastMinor i (Fin.natAdd 4 j) := by
  have h : ∀ (i : Fin 6) (j : Fin 2),
      last_components (extraRow i) j - radialPlusLastMinor i (Fin.natAdd 4 j) = 0 := by decide +kernel
  exact sub_eq_zero.mp (h i j)

theorem radial_relation_rank (K : Type*) [Field K] :
    finrank K ↥((⨆ i, powerPiece (framesActual.plane K i) 3) ⊔
      Submodule.span K (range fun j : Fin 2 =>
        framesActual.relation K relation_coefficients j (Fin.last 3))) = 6 := by
  let Z := ⨆ i, powerPiece (framesActual.plane K i) 3
  let Y := Submodule.span K (range fun j : Fin 2 =>
    framesActual.relation K relation_coefficients j (Fin.last 3))
  let v : Fin (4+2) → ⋀[K]^3 (Fin 9 → K) :=
    (Sum.elim (fun j => wedgeAt K (framesActual.frame j))
      (fun j => framesActual.relation K relation_coefficients j (Fin.last 3))) ∘
        (finSumFinEquiv (m := 4) (n := 2)).symm
  apply le_antisymm
  · have hd := Submodule.finrank_sup_add_finrank_inf_eq Z Y
    have hZ : finrank K Z = 4 := radial_rank K
    have hY : finrank K Y ≤ 2 := by
      simpa only [Y,Fintype.card_fin,Set.finrank] using
        (finrank_range_le_card (R := K) (fun j : Fin 2 =>
          framesActual.relation K relation_coefficients j (Fin.last 3)))
    change finrank K ↥(Z ⊔ Y) ≤ _
    omega
  · have hi : LinearIndependent K v := by
      apply independent_of_probes (fun i => coordProbe K (row3 (extraRow i))) v radialPlusLastInverse_ok
      intro i j
      obtain ⟨k,rfl⟩ := (finSumFinEquiv (m := 4) (n := 2)).surjective j
      cases k with
      | inl k =>
        simp only [v,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl]
        change coordProbe K (row3 (extraRow i)) (wedgeAt K (framesActual.frame k)) =
          (radialPlusLastMinor i (k.castAdd 2) : K)
        rw [← extraMinor_radial,coordProbe_apply]
        have he := radial_frame_eq k
        change frameAt 9 3 (radialWedges.getD k.val []) = framesActual.frame k at he
        rw [← he]
        rfl
      | inr k =>
        simp only [v,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inr]
        change coordProbe K (row3 (extraRow i))
          (framesActual.relation K relation_coefficients k (Fin.last 3)) =
            (radialPlusLastMinor i (Fin.natAdd 4 k) : K)
        rw [relation_last_probe,extraMinor_relation]
    have hle : Submodule.span K (range v) ≤ Z ⊔ Y := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      obtain ⟨k,rfl⟩ := (finSumFinEquiv (m := 4) (n := 2)).surjective j
      cases k with
      | inl k =>
        simpa only [v,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl,SetLike.mem_coe] using
          (show Z ≤ Z ⊔ Y from le_sup_left) (Submodule.mem_iSup_of_mem k (framesActual.radial_mem K k))
      | inr k =>
        have hk : framesActual.relation K relation_coefficients k (Fin.last 3) ∈ Y :=
          Submodule.subset_span (mem_range_self k)
        simpa only [v,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inr,SetLike.mem_coe] using
          (show Y ≤ Z ⊔ Y from le_sup_right) hk
    have hcard := finrank_span_eq_card hi
    exact (by simpa only [Fintype.card_fin] using hcard.ge : 6 ≤
      finrank K (Submodule.span K (range v))).trans (Submodule.finrank_mono hle)

end Two

end
end BDD.GeneralDegree.SmallBlocks
