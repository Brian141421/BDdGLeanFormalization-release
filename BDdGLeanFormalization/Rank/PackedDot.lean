module

public import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic

/-! # Exact natural dot products by packed multiplication -/

open Polynomial Finset
open scoped Polynomial

namespace RankCertificate

@[expose] public section

/-- Pack a bounded coefficient list into a natural number in base `base`. -/
def packCoefficients (base n : ℕ) (u : ℕ → ℕ) :=
  ∑ i ∈ range n, u i * base^i

private noncomputable def coefficientPoly (n : ℕ) (u : ℕ → ℕ) : ℕ[X] :=
  ∑ i ∈ range n, monomial i (u i)

private theorem coeff_coefficientPoly (n : ℕ) (u : ℕ → ℕ) (k : ℕ) :
    (coefficientPoly n u).coeff k = if k < n then u k else 0 := by
  classical
  rw [coefficientPoly, finsetSum_coeff]
  simp only [coeff_monomial]
  by_cases h : k < n
  · rw [ite_eq_left h, sum_eq_single k]
    · simp
    · intro i _ hne
      simp [Ne.symm hne]
    · exact fun hn => (hn (mem_range.mpr h)).elim
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro i hi
    have he : i ≠ k := fun he => h (he ▸ mem_range.mp hi)
    simp [Ne.symm he]

private theorem eval_coefficientPoly (base n : ℕ) (u : ℕ → ℕ) :
    (coefficientPoly n u).eval base = packCoefficients base n u := by
  simp [coefficientPoly, packCoefficients, eval_finsetSum]

private theorem digit_eq_coeff {base : ℕ} (hb : 0 < base) (P : ℕ[X])
    (bounds : ∀ i, P.coeff i < base) (k : ℕ) :
    P.eval base / base^k % base = P.coeff k := by
  have hsum (Q : ℕ[X]) : Q.eval base = base * Q.divX.eval base + Q.coeff 0 := by
    have he := congrArg (Polynomial.eval base) (X_mul_divX_add Q)
    simpa [eval_mul, eval_add] using he.symm
  induction k generalizing P with
  | zero =>
    rw [pow_zero, Nat.div_one, hsum P, Nat.mul_add_mod, Nat.mod_eq_of_lt (bounds 0)]
  | succ k ih =>
    have hd : P.eval base / base = P.divX.eval base := by
      rw [hsum P, Nat.mul_add_div hb, Nat.div_eq_of_lt (bounds 0), Nat.add_zero]
    rw [pow_succ', ← Nat.div_div_eq_div_mul, hd,
      ih P.divX (fun i => by rw [coeff_divX]; exact bounds _), coeff_divX]

/-- The middle digit of a packed product is the dot product. The second input
is encoded in reverse order. The base bound rules out carries in every digit. -/
theorem packed_dot (base n m : ℕ) (hn : 0 < n) (hb : 2*n*(m*m) < base)
    (u v : ℕ → ℕ) (hu : ∀ i, i < n → u i ≤ m) (hv : ∀ i, i < n → v i ≤ m) :
    packCoefficients base n u * packCoefficients base n (fun i => v (n-1-i)) /
        base^(n-1) % base =
      ∑ i ∈ range n, u i * v i := by
  let A := coefficientPoly n u
  let B := coefficientPoly n (fun i => v (n-1-i))
  have hA (i : ℕ) : A.coeff i = if i < n then u i else 0 := coeff_coefficientPoly _ _ _
  have hB (i : ℕ) : B.coeff i = if i < n then v (n-1-i) else 0 := coeff_coefficientPoly _ _ _
  have hprod (k : ℕ) : (A*B).coeff k = ∑ i ∈ range (k+1), A.coeff i * B.coeff (k-i) := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hbnd (k : ℕ) : (A*B).coeff k < base := by
    rw [hprod]
    by_cases hk : k < 2*n
    · have hle : (∑ i ∈ range (k+1), A.coeff i * B.coeff (k-i)) ≤ (k+1)*(m*m) := by
        have he : (∑ _i ∈ range (k+1), m*m) = (k+1)*(m*m) := by simp
        rw [← he]
        apply Finset.sum_le_sum
        intro i hi
        apply Nat.mul_le_mul
        · rw [hA]
          split
          · exact hu _ (by assumption)
          · exact Nat.zero_le _
        · rw [hB]
          split
          · exact hv _ (by omega)
          · exact Nat.zero_le _
      exact (hle.trans (Nat.mul_le_mul_right _ (by omega))).trans_lt hb
    · have hz : (∑ i ∈ range (k+1), A.coeff i * B.coeff (k-i)) = 0 := by
        apply sum_eq_zero
        intro i hi
        rw [hA,hB]
        split_ifs <;> omega
      rw [hz]
      omega
  have he : (A*B).coeff (n-1) = ∑ i ∈ range n, u i * v i := by
    rw [hprod, show n-1+1=n by omega]
    apply sum_congr rfl
    intro i hi
    have hil := mem_range.mp hi
    rw [hA, hB, ite_eq_left hil, ite_eq_left (by omega : n-1-i < n),
      show n-1-(n-1-i) = i by omega]
  rw [← he, ← eval_coefficientPoly, ← eval_coefficientPoly, ← eval_mul]
  exact digit_eq_coeff (by omega) (A*B) hbnd _

end

end RankCertificate
