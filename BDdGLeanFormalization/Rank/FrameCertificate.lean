module

public import BDdGLeanFormalization.Rank.BinaryChunks
public import BDdGLeanFormalization.GeneralDegree.FrameRank
import Mathlib.Tactic

/-! # Integral frame minors for binary rank certificates -/

open Matrix Set.powersetCard

namespace BDD.GeneralDegree

@[expose] public section

/-- Sparse Laplace evaluation of the signed determinant. -/
def certificateDet : (n : ℕ) → Matrix (Fin n) (Fin n) ℤ → ℤ
  | 0, _ => 1
  | n+1, A => ∑ j : Fin (n+1), if A 0 j = 0 then 0
    else (-1)^j.val * A 0 j * certificateDet n (A.submatrix Fin.succ j.succAbove)

theorem certificateDet_eq (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) :
    certificateDet n A = A.det := by
  induction n with
  | zero => simp [certificateDet]
  | succ n ih =>
    rw [certificateDet, Matrix.det_succ_row_zero]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : A 0 j = 0 <;> simp [h, ih]

/-- A compact encoding of raw integer frames with entries zero or one. -/
def binaryFrame {p n r : ℕ} (points : Fin r → Fin (p+1) → ℕ) : Fin r → Frame ℤ (Fin n) p :=
  fun l i j => if (points l i).testBit j.val then 1 else 0

/-- A signed cofactor formula exploiting the one sparse replacement row. -/
def replacementEntry {p n r : ℕ} (v : Fin r → Frame ℤ (Fin n) p)
    (row : Fin (p+1) → Fin n) (c : Fin r × Fin (p+1) × Fin n) : ℤ :=
  ∑ j : Fin (p+1), if row j = c.2.2 then
    (-1)^(c.2.1.val+j.val) *
      certificateDet p (Matrix.of fun a b => v c.1 (c.2.1.succAbove a) (row (j.succAbove b)))
    else 0

theorem replacementEntry_eq {p n r : ℕ} (v : Fin r → Frame ℤ (Fin n) p)
    (row : Fin (p+1) ↪o Fin n) (c : Fin r × Fin (p+1) × Fin n) :
    replacementEntry v row c = frameMatrix v (ofFinEmbEquiv row) c := by
  unfold replacementEntry frameMatrix
  rw [Matrix.of_apply, ofFinEmbEquiv.symm_apply_apply, Matrix.det_succ_row _ c.2.1]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.of_apply, ite_eq_left]
  by_cases h : row j = c.2.2
  · rw [ite_eq_left h, ite_eq_left h, mul_one, certificateDet_eq]
    congr 1
    apply congrArg Matrix.det
    ext a b
    simp [Fin.succAbove_ne]
  · simp [h]

/-- The data enumerate selected rows and columns of the full signed matrix. -/
def signedCertificateMatrix {p n r m l : ℕ} (v : Fin r → Frame ℤ (Fin n) p)
    (rows : Fin m → Fin (p+1) → Fin n) (cols : Fin l → Fin r × Fin (p+1) × Fin n) :
    Matrix (Fin m) (Fin l) ℤ := Matrix.of fun i j => replacementEntry v (rows i) (cols j)

theorem signedCertificateMatrix_eq {p n r m l : ℕ} (v : Fin r → Frame ℤ (Fin n) p)
    (rows : Fin m → Fin (p+1) → Fin n) (cols : Fin l → Fin r × Fin (p+1) × Fin n)
    (hrows : ∀ i, StrictMono (rows i)) :
    signedCertificateMatrix v rows cols =
      (frameMatrix v).submatrix (fun i => ofFinEmbEquiv (OrderEmbedding.ofStrictMono _ (hrows i))) cols := by
  ext i j
  exact replacementEntry_eq v (OrderEmbedding.ofStrictMono _ (hrows i)) (cols j)

theorem genericRank_ge_of_binaryCertificate
    (K : Type*) [Field K] [CharZero K] {p n r m l s : ℕ}
    (v : Fin r → Frame ℤ (Fin n) p)
    (rows : Fin m → Fin (p+1) → Fin n) (cols : Fin l → Fin r × Fin (p+1) × Fin n)
    (hrows : ∀ i, StrictMono (rows i))
    (xs : List ℕ) (hlen : xs.length = l)
    (hentry : ∀ (i : Fin m) (j : Fin l),
      RankCertificate.decodeBinary m (xs[j.val]'(by simp [hlen])) i =
        (signedCertificateMatrix v rows cols i j : ZMod 2))
    (hcount : s ≤ RankCertificate.binaryRankAux m l xs) :
    s ≤ fullGenericRank K p n r := by
  have h := RankCertificate.rank_ge_of_binaryRankAux (K := K)
    (signedCertificateMatrix v rows cols) xs hlen hentry hcount
  rw [signedCertificateMatrix_eq _ _ _ hrows, ← Matrix.submatrix_map, frameMatrix_map] at h
  exact h.trans ((Matrix.rank_submatrix_le _ _ _).trans (rank_le_fullGenericRank _))

end

end BDD.GeneralDegree
