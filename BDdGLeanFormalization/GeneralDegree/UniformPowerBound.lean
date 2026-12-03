module

public import BDdGLeanFormalization.GeneralDegree.Arithmetic
import Mathlib.Tactic

/-! # The root power bound in unbounded degree and height -/

namespace BDD.GeneralDegree

@[expose] public section

private theorem factorial_reserve_260 : 40 * (260-2 : ℕ).factorial < 260^(260-8 : ℕ) := by
  decide +kernel

/-- The factorial reserve at the diagonal boundary increases with the degree. -/
theorem factorial_reserve {k : ℕ} (hk : 260 ≤ k) : 40*(k-2).factorial < k^(k-8) := by
  induction k, hk using Nat.le_induction with
  | base => exact factorial_reserve_260
  | succ k hk ih =>
    have hk1 : 0 < k-1 := by omega
    have he : k+1-2 = (k-2)+1 := by omega
    have hp : k+1-8 = (k-8)+1 := by omega
    rw [he, Nat.factorial_succ, hp, pow_succ, ← mul_assoc, mul_comm 40,
      mul_assoc, show k-2+1 = k-1 by omega]
    calc
      (k-1)*(40*(k-2).factorial) < (k-1)*k^(k-8) := Nat.mul_lt_mul_of_pos_left ih hk1
      _ ≤ (k+1)^(k-8)*(k+1) := by
        rw [mul_comm (k-1)]
        exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by omega)

/-- The root power inequality holds throughout the normalized unbounded
region with degree at least eight and height at least 260. -/
theorem normalized_root_power_bound {k d : ℕ} (hk : 8 ≤ k) (hkd : k ≤ d) (hd : 260 ≤ d) :
    fixedDegreeBound k d := by
  by_cases h : k ≤ 259
  · exact fixed_degree_root_bound hk h hd
  have hk' : 260 ≤ k := by omega
  unfold fixedDegreeBound
  calc
    40*k^3*(k-2).factorial = (40*(k-2).factorial)*k^3 := by ring
    _ < k^(k-8)*k^3 := Nat.mul_lt_mul_of_pos_right (factorial_reserve hk') (by positivity)
    _ = k^(k-5) := by rw [← pow_add, show k-8+3 = k-5 by omega]
    _ ≤ d^(k-5) := Nat.pow_le_pow_left hkd _

end

end BDD.GeneralDegree
