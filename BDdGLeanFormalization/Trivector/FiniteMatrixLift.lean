module

public import BDdGLeanFormalization.Trivector.FiniteClassification
public import BDdGLeanFormalization.Rank.RectCertificate

/-! # Lifting specified cubic witness matrices -/

open Module

namespace Trivector

@[expose] public section

/-- The integer lift of archived binary frame rows. -/
def archivedBitFrame {P : Type*} {n : ℕ} (rows : Array (Array ℕ)) (index : P → ℕ) :
    P → Frame ℤ (Fin n) :=
  fun p i j => if ((rows[index p]!)[i.val]!).testBit j.val then 1 else 0

/-- Reconstruct an archived graph frame from its packed rows, enforcing its
identity chart and allowed support in the coordinate construction. -/
def archivedGraphFrame {P : Type*} {n : ℕ} (allowed : P → Fin n → Prop) [DecidableRel allowed]
    (base index : P → ℕ) (rows : Array (Array ℕ)) : P → Frame ℤ (Fin n) :=
  fun p i j => if allowed p j then
    if base p ≤ j.val ∧ j.val < base p+3 then
      if j.val = base p+i.val then 1 else 0
    else archivedBitFrame rows index p i j
  else 0

theorem ordinary_of_archived_matrix {K : Type*} [Field K] [CharZero K] {n r R : ℕ}
    (v : Fin r → Frame ℤ (Fin n))
    (h : R ≤ ((frameMatrix v).map (Int.castRingHom (ZMod 2))).rank) :
    R ≤ fullGenericRank K n r := by
  have hl := h.trans (RankCertificate.rank_zmod_le_charZero (L := K) (frameMatrix v) 2)
  rw [frameMatrix_map] at hl
  exact hl.trans (rank_le_fullGenericRank _)

theorem mixed_of_archived_graph {K P : Type*} [Field K] [CharZero K] [Fintype P]
    {n R : ℕ} (allowed : P → Fin n → Prop) [DecidableRel allowed]
    (base index : P → ℕ) (rows : Array (Array ℕ))
    (hbase : ∀ p, base p+3 ≤ n)
    (hchart : ∀ p (j : Fin 3), allowed p ⟨base p+j.val, by have := hbase p; omega⟩)
    (J : Set (Set.powersetCard (Fin n) 3)) [Fintype J]
    (h : R ≤ ((restrictRows (J := J)
      (frameMatrix (archivedGraphFrame allowed base index rows))).map
        (Int.castRingHom (ZMod 2))).rank) :
    MixedWitness (K := K) (maskedPattern allowed) J R := by
  let v := archivedGraphFrame allowed base index rows
  let g (p : P) (i : Fin 3) (j : Fin n) : K := v p i j
  have hm : patternFrame (maskedPattern allowed) (fun t => g t.1 t.2.1 t.2.2) = g := by
    funext p i j
    by_cases he : allowed p j <;>
      simp [patternFrame, maskedPattern, he, g, v, archivedGraphFrame]
  refine ⟨fun t => g t.1 t.2.1 t.2.2, ?_, ?_⟩
  · rw [hm]
    intro p
    let col (j : Fin 3) : Fin n := ⟨base p+j.val, by have := hbase p; omega⟩
    let f : (Fin n → K) →ₗ[K] (Fin 3 → K) := LinearMap.pi (fun j => LinearMap.proj (col j))
    apply LinearIndependent.of_comp f
    have hf : f ∘ g p = fun i => Pi.single i (1 : K) := by
      funext i j
      change (v p i (col j) : K) = _
      have hi : base p ≤ base p+j.val ∧ base p+j.val < base p+3 := by omega
      simp [v, archivedGraphFrame, col, hchart, hi, Pi.single_apply, Fin.ext_iff]
    rw [hf]
    exact Pi.linearIndependent_single_one _ _
  · rw [hm]
    have hl := h.trans
      (RankCertificate.rank_zmod_le_charZero (L := K) (restrictRows (J := J) (frameMatrix v)) 2)
    change R ≤ (restrictRows (J := J) ((frameMatrix v).map (Int.castRingHom K))).rank at hl
    rwa [frameMatrix_map] at hl

/-- Rectangular witness transfer from its selected signed 3-pair columns. -/
theorem rect_of_archived_matrix {K : Type*} [Field K] [CharZero K] {d p : ℕ}
    [Fact p.Prime] (hd : 0 < d)
    (a b : Fin d → RectFrame ℤ (Fin 9) (Fin d)) (c : Fin 9 → RectFrame ℤ (Fin 9) (Fin 9))
    (ha : ∀ i, rectIndependent (castRectFrame (K := K) (a i)))
    (hb : ∀ i, rectIndependent (castRectFrame (K := K) (b i)))
    (hc : ∀ i, rectIndependent (castRectFrame (K := K) (c i)))
    (h : rectWidth d ≤ ((rectCertificateMatrix hd a b c).map (Int.castRingHom (ZMod p))).rank) :
    Rect K d := by
  refine ⟨castRectFrame ∘ a, castRectFrame ∘ b, castRectFrame ∘ c, ha,hb,hc,?_⟩
  have hlo := h.trans (RankCertificate.rank_zmod_le_charZero (L := K) (rectCertificateMatrix hd a b c) p)
  let M : Matrix (Fin 9 × Fin 9 × Fin d) (RectLabel d) K :=
    Matrix.of fun i j => rectCol (castRectFrame ∘ a) (castRectFrame ∘ b) (castRectFrame ∘ c) j i
  have heq : (rectCertificateMatrix hd a b c).map (Int.castRingHom K) =
      M.submatrix (rectRow d) (rectLabel hd) := by
    ext i j
    exact rectCol_intCast _ _ _ _ _
  rw [heq] at hlo
  have ht := hlo.trans (Matrix.rank_submatrix_le M (rectRow d) (rectLabel hd))
  apply Submodule.eq_top_of_finrank_eq
  change finrank K (Submodule.span K (Set.range M.col)) = _
  rw [← Matrix.rank_eq_finrank_span_cols M, finrank_pi, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]
  exact ht.antisymm' (by simpa [rectWidth] using Matrix.rank_le_card_height M)

end
end Trivector
