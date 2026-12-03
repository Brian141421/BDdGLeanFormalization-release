module

public import BDdGLeanFormalization.Rank.FrameCertificate
public import Mathlib.LinearAlgebra.Matrix.Block
public import BDdGLeanFormalization.Rank.PackedDot
import Mathlib.Tactic

/-! # Rank certification by exact triangular factors over a residue field -/

namespace RankCertificate

@[expose] public section

/-- An exact triangular factorization of a selected modular minor certifies its
full characteristic-zero rank. The checker only needs entry and diagonal equations. -/
theorem rank_ge_of_triangular_factors (K : Type*) [Field K] [CharZero K]
    {m n : Type*} [Fintype m] [Fintype n] {r p : ℕ} [Fact p.Prime] (M : Matrix m n ℤ)
    (a : Fin r → m) (b : Fin r → n)
    (L U : Matrix (Fin r) (Fin r) (ZMod p))
    (hL : L.IsLowerTriangular) (hU : U.IsUpperTriangular)
    (dL : ∀ i, L i i ≠ 0) (dU : ∀ i, U i i ≠ 0)
    (factor : ((M.submatrix a b).map (Int.castRingHom (ZMod p))) = L * U) :
    r ≤ (M.map (Int.castRingHom K)).rank := by
  have hd : (L * U).det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_of_isLowerTriangular L hL, Matrix.det_of_isUpperTriangular hU]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => dL i)
      (Finset.prod_ne_zero_iff.mpr fun i _ => dU i)
  have hr := RankCertificate.rank_zmod_le_charZero (L := K) (M.submatrix a b) p
  rw [factor, Matrix.rank_of_det_ne_zero hd, Fintype.card_fin, ← Matrix.submatrix_map] at hr
  exact hr.trans (Matrix.rank_submatrix_le _ _ _)

/-- A packed entry equation proves the entry of the matrix product in a
modular factorization. All arithmetic checked from data can use natural digits. -/
theorem packed_factors_entry {n p base : ℕ} [NeZero p] (hn : 0 < n)
    (hb : 2*n*((p-1)*(p-1)) < base) (l u : Fin n → ℕ)
    (hl : ∀ i, l i ≤ p-1) (hu : ∀ i, u i ≤ p-1)
    {a row col : ℕ} {z : ℤ}
    (hr : row = packCoefficients base n (fun t => l ⟨t % n, Nat.mod_lt _ hn⟩))
    (hc : col = packCoefficients base n (fun t => u ⟨(n-1-t) % n, Nat.mod_lt _ hn⟩))
    (entry : (z.emod p).toNat = a)
    (digit : (row*col / base^(n-1) % base) % p = a) :
    (z : ZMod p) = ∑ t : Fin n, (l t : ZMod p) * (u t : ZMod p) := by
  have hdot := packed_dot base n (p-1) hn hb
    (fun t => l ⟨t % n, Nat.mod_lt _ hn⟩) (fun t => u ⟨t % n, Nat.mod_lt _ hn⟩)
    (fun _ _ => hl _) (fun _ _ => hu _)
  rw [hr, hc, hdot] at digit
  apply ZMod.val_injective p
  simp_rw [← Nat.cast_mul]
  rw [← Nat.cast_sum, ZMod.val_natCast]
  have hs : (∑ i : Fin n, l i * u i) =
      ∑ t ∈ Finset.range n, l ⟨t % n, Nat.mod_lt _ hn⟩ * u ⟨t % n, Nat.mod_lt _ hn⟩ := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    have he : (⟨i.val % n, Nat.mod_lt _ hn⟩ : Fin n) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    rw [he]
  rw [hs, digit]
  exact (congrArg Int.toNat (ZMod.val_intCast (n := p) z)).trans entry

end

end RankCertificate
