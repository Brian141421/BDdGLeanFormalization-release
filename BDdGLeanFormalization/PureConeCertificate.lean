module

public import BDdGLeanFormalization.PureConeInterpolation
public import BDdGLeanFormalization.Rank.Lifting
public import BDdGLeanFormalization.Rank.Elimination
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Fintype.Fin
import BDdGLeanFormalization.TangentCoordinates

/-! # A signed finite auxiliary witness for the degree-four, height-three state -/

namespace PureCone

@[expose] public section

/-- Increasing triples of coordinates, in lexicographic order. -/
def rows43 : Fin 20 → Fin 3 → Fin 6 := ![
  ![0, 1, 2],
  ![0, 1, 3],
  ![0, 1, 4],
  ![0, 1, 5],
  ![0, 2, 3],
  ![0, 2, 4],
  ![0, 2, 5],
  ![0, 3, 4],
  ![0, 3, 5],
  ![0, 4, 5],
  ![1, 2, 3],
  ![1, 2, 4],
  ![1, 2, 5],
  ![1, 3, 4],
  ![1, 3, 5],
  ![1, 4, 5],
  ![2, 3, 4],
  ![2, 3, 5],
  ![2, 4, 5],
  ![3, 4, 5]
]

/-- The four graph-chart frames in the supplied (4,3) witness. -/
def masks43 : Fin 4 → Fin 2 → ℕ := ![![13, 18], ![5, 46], ![25, 30], ![9, 6]]

def frame43 (i : Fin 4) (j : Fin 2) (k : Fin 6) : ℤ :=
  if (masks43 i j).testBit k then 1 else 0

def columnFrame43 (i : Fin 16) (j : Fin 3) (k : Fin 6) : ℤ :=
  if hj : j.val < 2 then frame43 ⟨i.val / 4, by omega⟩ ⟨j.val, hj⟩ k
  else if k.val = i.val % 4 + 2 then 1 else 0

/-- Signed exterior minors of two frame vectors and a complementary coordinate vector. -/
def matrix43 : Matrix (Fin 20) (Fin 16) ℤ :=
  fun r c =>
    let a := fun i j => columnFrame43 c i (rows43 r j)
    a 0 0 * (a 1 1 * a 2 2 - a 1 2 * a 2 1) -
      a 0 1 * (a 1 0 * a 2 2 - a 1 2 * a 2 0) +
      a 0 2 * (a 1 0 * a 2 1 - a 1 1 * a 2 0)

theorem matrix43_eq_det (r : Fin 20) (c : Fin 16) :
    matrix43 r c = (Matrix.of fun i j => columnFrame43 c i (rows43 r j)).det := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, matrix43]
  ring

def inverseMasks43 : Fin 16 → ℕ :=
  ![55852, 38217, 7955, 20488, 20544, 49416, 53768, 16392, 50459, 61964, 46541, 32768, 20342, 42575, 30930, 36872]

/-- A left inverse certificate, encoded as binary row masks. -/
def leftInverse43 : Matrix (Fin 16) (Fin 20) (ZMod 2) :=
  fun i j => if (inverseMasks43 i).testBit j then 1 else 0

theorem matrix43_leftInverse :
    leftInverse43 * matrix43.map (Int.castRingHom (ZMod 2)) = 1 := by
  have hc : ∀ i j : Fin 16,
      (leftInverse43 * matrix43.map (Int.castRingHom (ZMod 2))) i j =
        (1 : Matrix (Fin 16) (Fin 16) (ZMod 2)) i j := by
    let (i j : Fin 16) : Decidable
        ((leftInverse43 * matrix43.map (Int.castRingHom (ZMod 2))) i j =
          (1 : Matrix (Fin 16) (Fin 16) (ZMod 2)) i j) :=
      ZMod.decidableEq 2 _ _
    let (i : Fin 16) : Decidable (∀ j : Fin 16,
        (leftInverse43 * matrix43.map (Int.castRingHom (ZMod 2))) i j =
          (1 : Matrix (Fin 16) (Fin 16) (ZMod 2)) i j) :=
      Fintype.decidableForallFintype
    exact of_decide_eq_true rfl
  exact Matrix.ext hc

theorem matrix43_rank_binary :
    (matrix43.map (Int.castRingHom (ZMod 2))).rank = 16 := by
  have hl := Matrix.rank_mul_le_right leftInverse43 (matrix43.map (Int.castRingHom (ZMod 2)))
  rw [matrix43_leftInverse, Matrix.rank_one, Fintype.card_fin] at hl
  have hu := Matrix.rank_le_card_width (matrix43.map (Int.castRingHom (ZMod 2)))
  rw [Fintype.card_fin] at hu
  exact le_antisymm hu hl

/-- The reference elimination checker has the certified pivot count on this
input. The proof uses its soundness theorem and the checked left inverse. -/
theorem matrix43_eliminate_count :
    (RankCertificate.eliminate (List.finRange 20)
      ((List.finRange 16).map (matrix43.map (Int.castRingHom (ZMod 2))).col)).pivots.length = 16 := by
  exact (RankCertificate.eliminate_matrix_rank _ _ _ (fun _ => by simp) (fun _ => by simp)).trans
    matrix43_rank_binary

theorem matrix43_rank_charZero (K : Type*) [Field K] [CharZero K] :
    (matrix43.map (Int.castRingHom K)).rank = 16 := by
  have hl := RankCertificate.rank_zmod_le_charZero (L := K) matrix43 2
  rw [matrix43_rank_binary] at hl
  have hu := Matrix.rank_le_card_width (matrix43.map (Int.castRingHom K))
  rw [Fintype.card_fin] at hu
  exact le_antisymm hu hl

open Module exteriorPower Set.powersetCard

section Geometry

variable {K : Type*} [Field K]

abbrev ambient43 (K : Type*) := Fin 6 → K

def vectors43 (i : Fin 4) (j : Fin 2) : ambient43 K :=
  fun t => frame43 i j t

noncomputable def planes43 (i : Fin 4) : Submodule K (ambient43 K) :=
  Submodule.span K (Set.range (vectors43 i))

theorem frame43_chart (i : Fin 4) (j t : Fin 2) :
    frame43 i j (Fin.castLE (by decide) t) = if t = j then 1 else 0 := by
  revert i j t
  decide +kernel

theorem planes43_finrank (i : Fin 4) : finrank K (planes43 (K := K) i) = 2 := by
  let p : ambient43 K →ₗ[K] (Fin 2 → K) :=
    LinearMap.pi fun t => LinearMap.proj (Fin.castLE (by decide) t)
  have h : p ∘ vectors43 (K := K) i = Pi.basisFun K (Fin 2) := by
    funext j t
    change (frame43 i j (Fin.castLE (by decide) t) : K) = Pi.basisFun K (Fin 2) j t
    rw [frame43_chart, Pi.basisFun_apply]
    split_ifs with ht
    · subst t
      simp
    · simp [Pi.single_eq_of_ne ht]
  have hi := LinearIndependent.of_comp
    (v := vectors43 (K := K) i) p (h.symm ▸ (Pi.basisFun K (Fin 2)).linearIndependent)
  rw [planes43, finrank_span_eq_card hi, Fintype.card_fin]

theorem rows43_strictMono (i : Fin 20) : StrictMono (rows43 i) := by
  have hh : ∀ i : Fin 20, ∀ j k : Fin 3, j < k → rows43 i j < rows43 i k := by
    decide +kernel
  exact fun _ _ h => hh i _ _ h

def rowEmbedding43 (i : Fin 20) : Fin 3 ↪o Fin 6 :=
  OrderEmbedding.ofStrictMono (rows43 i) (rows43_strictMono i)

noncomputable def coords43 : (⋀[K]^3 (ambient43 K)) →ₗ[K] (Fin 20 → K) :=
  LinearMap.pi fun i => ((Pi.basisFun K (Fin 6)).exteriorPower 3).coord
    (ofFinEmbEquiv (rowEmbedding43 i))

noncomputable def wedge43 (i : Fin 16) : ⋀[K]^3 (ambient43 K) :=
  ιMulti K 3 (fun j t => columnFrame43 i j t)

theorem coords43_wedge (i : Fin 16) :
    coords43 (wedge43 (K := K) i) = (matrix43.map (Int.castRingHom K)).col i := by
  funext j
  change ((Pi.basisFun K (Fin 6)).exteriorPower 3).repr
    (ιMulti K 3 (fun l t => (columnFrame43 i l t : K))) (ofFinEmbEquiv (rowEmbedding43 j)) =
      (matrix43 j i : K)
  rw [repr_ιMulti_eq_det, Equiv.symm_apply_apply, matrix43_eq_det]
  let M : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun a b => columnFrame43 i a (rows43 j b)
  have he : Matrix.of (fun a b : Fin 3 =>
      (Pi.basisFun K (Fin 6)).coord (rowEmbedding43 j b) (fun t => (columnFrame43 i a t : K))) =
        (Int.castRingHom K).mapMatrix M := by
    ext a b
    change (Pi.basisFun K (Fin 6)).coord (rows43 j b) (fun t => (columnFrame43 i a t : K)) = _
    simp [M]
  rw [he]
  exact ((Int.castRingHom K).map_det M).symm

def planeIndex43 (i : Fin 16) : Fin 4 := ⟨i.val/4, by omega⟩

def paddedFrame43 (i : Fin 16) (j : Fin 3) : ambient43 K :=
  if hj : j.val < 2 then vectors43 (planeIndex43 i) ⟨j.val, hj⟩ else 0

theorem span_paddedFrame43 (i : Fin 16) :
    Submodule.span K (Set.range (paddedFrame43 (K := K) i)) = planes43 (planeIndex43 i) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    by_cases hj : j.val < 2
    · rw [paddedFrame43, dite_eq_left hj]
      exact Submodule.subset_span (Set.mem_range_self _)
    · rw [paddedFrame43, dite_eq_right hj]
      exact Submodule.zero_mem _
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    have hj : (Fin.castLE (by decide : 2 ≤ 3) j).val < 2 := j.isLt
    exact Submodule.subset_span ⟨Fin.castLE (by decide) j, dite_eq_left hj⟩

def complement43 (i : Fin 16) : ambient43 K :=
  fun t => if t.val = i.val % 4 + 2 then 1 else 0

theorem columnFrame43_eq_update (i : Fin 16) :
    Function.update (paddedFrame43 (K := K) i) 2 (complement43 i) =
      fun j t => (columnFrame43 i j t : K) := by
  funext j t
  by_cases hj : j.val < 2
  · have hj' : j ≠ (2 : Fin 3) := by
      intro hh
      subst j
      omega
    rw [Function.update_of_ne hj', paddedFrame43, dite_eq_left hj,
      columnFrame43, dite_eq_left hj]
    rfl
  · have hj' : j = (2 : Fin 3) := Fin.ext (by have := j.isLt; omega)
    rw [hj', Function.update_self, complement43, columnFrame43, dite_eq_right (by decide)]
    split <;> simp

theorem wedge43_mem_cone (i : Fin 16) :
    wedge43 (K := K) i ∈ cone 3 (planes43 (planeIndex43 i)) := by
  have hmem : ιMulti K 3 (Function.update (paddedFrame43 (K := K) i) 2 (complement43 (K := K) i)) ∈
      wedgePiece (Submodule.span K (Set.range (paddedFrame43 (K := K) i))) 2 := by
    rw [wedgePiece_eq_span_replacements]
    exact Submodule.subset_span ⟨(2, complement43 (K := K) i), rfl⟩
  rw [columnFrame43_eq_update, span_paddedFrame43 i] at hmem
  have hc : cone 3 (planes43 (K := K) (planeIndex43 i)) = wedgePiece (planes43 (planeIndex43 i)) 2 :=
    degreeFiltration_succ _ _
  rw [hc]
  exact hmem

variable [CharZero K]

set_option maxHeartbeats 800000 in
theorem rank_cones43 :
    finrank K ↥(⨆ i, cone 3 (planes43 (K := K) i)) = 16 := by
  let C := fun i => cone 3 (planes43 (K := K) i)
  let S := ⨆ i, C i
  have hm : Submodule.span K (Set.range (matrix43.map (Int.castRingHom K)).col) ≤
      S.map coords43 := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨wedge43 i, (le_iSup C (planeIndex43 i)) (wedge43_mem_cone i), coords43_wedge i⟩
  have hl := (Submodule.finrank_mono hm).trans (Submodule.finrank_map_le coords43 S)
  rw [← Matrix.rank_eq_finrank_span_cols, matrix43_rank_charZero] at hl
  have hd (i : Fin 4) : finrank K (C i) = 4 := by
    have he : C i = wedgePiece (planes43 (K := K) i) 2 := degreeFiltration_succ _ _
    have hv : finrank K (ambient43 K) = 6 := ExteriorSquare.finrank_coord K 6
    rw [he]
    exact (finrank_cone (planes43 (K := K) i) (planes43_finrank i)).trans
      (congrArg (· - 2) hv)
  exact (finrank_iSup_fin_le C (fun i => (hd i).le)).antisymm hl

/-- Fully linked auxiliary independence for the first state of the reduced plan. -/
theorem auxiliary43 : AuxiliaryIndependent K 4 3 := by
  have hc : outsideCount 4 3 = 4 := by decide
  have hp : pairCount 4 3 = 0 := by decide
  have hb : projectedBudget 4 3 = 16 := by decide
  let I : Fin (outsideCount 4 3) ≃ Fin 4 := Fin.castOrderIso hc |>.toEquiv
  have hz : IsEmpty (Fin (pairCount 4 3)) := ⟨fun i => by have := i.isLt; omega⟩
  let := hz
  let A : Fin (outsideCount 4 3) → Submodule K (ambient43 K) := fun i => planes43 (I i)
  let X : Fin (pairCount 4 3) → Submodule K (ambient43 K) := fun i => (hz.false i).elim
  refine ⟨A, X, X, fun i => planes43_finrank (I i), fun i => (hz.false i).elim, ?_⟩
  have hx : (⨆ i, cone 3 (X i) ⊔ cone 3 (X i)) = ⊥ := iSup_of_empty _
  change finrank K ↥((⨆ i, cone 3 (A i)) ⊔ (⨆ i, cone 3 (X i) ⊔ cone 3 (X i))) = _
  have hA : (⨆ i, cone 3 (A i)) = (⨆ i, cone 3 (planes43 (K := K) i)) :=
    I.iSup_congr (fun _ => rfl)
  rw [hx, sup_bot_eq, hb, hA]
  exact rank_cones43

end Geometry

end

end PureCone
