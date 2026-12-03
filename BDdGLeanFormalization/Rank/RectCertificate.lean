module

public import BDdGLeanFormalization.Rank.FrameCertificate
public import BDdGLeanFormalization.Trivector.Rectangular
import Mathlib.Tactic

/-! # Rank certificates for rectangular cross wedges -/

open Matrix Module

namespace Trivector

@[expose] public section

abbrev RectLabel (d : ℕ) :=
  (Fin d × Fin 9 × Fin 3 × Fin 3) ⊕ (Fin d × Fin 9 × Fin 3 × Fin 3) ⊕
    (Fin 9 × Fin d × Fin 3 × Fin 3)

def rectWidth (d : ℕ) := 9*(9*d)

def rectRow (d : ℕ) : Fin (rectWidth d) ≃ Fin 9 × Fin 9 × Fin d :=
  (@finProdFinEquiv 9 (9*d)).symm.trans
    (Equiv.prodCongr (Equiv.refl _) (@finProdFinEquiv 9 d).symm)

def rectLabel {d : ℕ} (hd : 0 < d) (j : Fin (rectWidth d)) : RectLabel d :=
  let pair : Fin 3 × Fin 3 := (![0,0,1] ⟨j.val%3, by omega⟩, ![1,2,2] ⟨j.val%3, by omega⟩)
  let p : Fin d := ⟨j.val/27%d, Nat.mod_lt _ hd⟩
  let i : Fin 9 := ⟨j.val/3%9, by omega⟩
  if j.val < 27*d then .inl (p,i,pair)
  else if j.val < 54*d then .inr (.inl (p,i,pair))
  else .inr (.inr (⟨j.val/(3*d)%9, by omega⟩, ⟨j.val/3%d, Nat.mod_lt _ hd⟩, pair))

def integerRectFrame {s t : ℕ} (word : Fin 3 → ℕ) : RectFrame ℤ (Fin s) (Fin t) :=
  fun i => (fun j => if (word i).testBit j.val then 1 else 0,
    fun j => if (word i).testBit (s+j.val) then 1 else 0)

def castRectFrame {K I J : Type*} [Ring K] (v : RectFrame ℤ I J) : RectFrame K I J :=
  fun i => (fun j => (v i).1 j, fun j => (v i).2 j)

theorem rectCol_intCast {K : Type*} [Ring K] {d : ℕ}
    (a : Fin d → RectFrame ℤ (Fin 9) (Fin d)) (b : Fin d → RectFrame ℤ (Fin 9) (Fin d))
    (c : Fin 9 → RectFrame ℤ (Fin 9) (Fin 9)) (j : RectLabel d) (i : Fin 9 × Fin 9 × Fin d) :
    ((rectCol a b c j i : ℤ) : K) = rectCol (castRectFrame ∘ a) (castRectFrame ∘ b) (castRectFrame ∘ c) j i := by
  rcases j with j | (j | j)
  · by_cases h : j.2.1 = i.1 <;> simp [rectCol, cross, castRectFrame, indicator, h]
  · by_cases h : j.2.1 = i.2.1 <;> simp [rectCol, cross, castRectFrame, indicator, h]
  · by_cases h : j.2.1 = i.2.2 <;> simp [rectCol, cross, castRectFrame, indicator, h]

def rectCertificateMatrix {d : ℕ} (hd : 0 < d)
    (a : Fin d → RectFrame ℤ (Fin 9) (Fin d)) (b : Fin d → RectFrame ℤ (Fin 9) (Fin d))
    (c : Fin 9 → RectFrame ℤ (Fin 9) (Fin 9)) : Matrix (Fin (rectWidth d)) (Fin (rectWidth d)) ℤ :=
  Matrix.of fun i j => rectCol a b c (rectLabel hd j) (rectRow d i)

def rectFrameMinor {s t : ℕ} (v : RectFrame ℤ (Fin s) (Fin t)) (cs : Fin 3 → Fin s ⊕ Fin t) :
    Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j => match cs j with
    | .inl l => (v i).1 l
    | .inr l => (v i).2 l

theorem rectIndependent_of_minor {K : Type*} [Field K] [CharZero K] {s t : ℕ}
    (v : RectFrame ℤ (Fin s) (Fin t)) (cs : Fin 3 → Fin s ⊕ Fin t)
    (h : BDD.GeneralDegree.certificateDet 3 (rectFrameMinor v cs) ≠ 0) :
    rectIndependent (castRectFrame (K := K) v) := by
  let f : ((Fin s → K) × (Fin t → K)) →ₗ[K] (Fin 3 → K) :=
    LinearMap.pi fun j => match cs j with
    | .inl i => (LinearMap.proj i).comp (LinearMap.fst ..)
    | .inr i => (LinearMap.proj i).comp (LinearMap.snd ..)
  unfold rectIndependent
  apply LinearIndependent.of_comp f
  have he : f ∘ castRectFrame v = ((rectFrameMinor v cs).map (Int.castRingHom K)).row := by
    funext i j
    cases hc : cs j <;> simp [hc, f, castRectFrame, rectFrameMinor, Matrix.row]
  rw [he]
  apply Matrix.linearIndependent_rows_of_det_ne_zero
  change ((Int.castRingHom K).mapMatrix (rectFrameMinor v cs)).det ≠ 0
  rw [← RingHom.map_det, ← BDD.GeneralDegree.certificateDet_eq]
  intro hh
  apply h
  change ((BDD.GeneralDegree.certificateDet 3 (rectFrameMinor v cs) : ℤ) : K) = 0 at hh
  exact_mod_cast hh

theorem rect_of_binaryCertificate {K : Type*} [Field K] [CharZero K] {d : ℕ} (hd : 0 < d)
    (a : Fin d → RectFrame ℤ (Fin 9) (Fin d)) (b : Fin d → RectFrame ℤ (Fin 9) (Fin d))
    (c : Fin 9 → RectFrame ℤ (Fin 9) (Fin 9))
    (ha : ∀ i, rectIndependent (castRectFrame (K := K) (a i)))
    (hb : ∀ i, rectIndependent (castRectFrame (K := K) (b i)))
    (hc : ∀ i, rectIndependent (castRectFrame (K := K) (c i)))
    (xs : List ℕ) (hlen : xs.length = rectWidth d)
    (he : ∀ (i j : Fin (rectWidth d)),
      RankCertificate.decodeBinary (rectWidth d) (xs[j.val]'(by simp [hlen])) i =
        (rectCertificateMatrix hd a b c i j : ZMod 2))
    (hr : rectWidth d ≤ RankCertificate.binaryRankAux (rectWidth d) (rectWidth d) xs) :
    Rect K d := by
  refine ⟨castRectFrame ∘ a, castRectFrame ∘ b, castRectFrame ∘ c, ha,hb,hc,?_⟩
  have hlo := RankCertificate.rank_ge_of_binaryRankAux (K := K) _ xs hlen he hr
  let M : Matrix (Fin 9 × Fin 9 × Fin d) (RectLabel d) K :=
    Matrix.of fun i j => rectCol (castRectFrame ∘ a) (castRectFrame ∘ b) (castRectFrame ∘ c) j i
  have heq : (rectCertificateMatrix hd a b c).map (Int.castRingHom K) =
      M.submatrix (rectRow d) (rectLabel hd) := by
    ext i j
    exact rectCol_intCast _ _ _ _ _
  rw [heq] at hlo
  have htop := hlo.trans (Matrix.rank_submatrix_le M (rectRow d) (rectLabel hd))
  apply Submodule.eq_top_of_finrank_eq
  change finrank K (Submodule.span K (Set.range M.col)) = _
  rw [← Matrix.rank_eq_finrank_span_cols M, finrank_pi, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]
  exact htop.antisymm' (by simpa [rectWidth] using Matrix.rank_le_card_height M)

end

end Trivector
