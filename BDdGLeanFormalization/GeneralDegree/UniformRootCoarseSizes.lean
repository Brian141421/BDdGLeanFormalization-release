module

public import BDdGLeanFormalization.GeneralDegree.UniformPowerBound
public import BDdGLeanFormalization.GeneralDegree.Budgets
import Mathlib.Tactic

/-! # Unbounded capacity bounds for the three coarse UNIT removals -/

namespace BDD.GeneralDegree.UniformRoot

@[expose] public section

def G1 (q h : ℕ) : Prop :=
  2*(q+h)*(h+1)*(9*(tangentSize q h)^2+21*tangentSize q h) < capacity q h

def G2 (q h : ℕ) : Prop :=
  26*(h+1)^2*(tangentSize q h)^2 < capacity q h*(q-1)

theorem pow_le_factorial_mul_choose {n j d : ℕ} (h : d+j ≤ n+1) :
    d^j ≤ j.factorial*n.choose j := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.descFactorial_succ,pow_succ']
    exact Nat.mul_le_mul (by omega) (ih (by omega))

private theorem cancel_factorial {j d u n : ℕ}
    (h : d+j ≤ n+1) (hu : j.factorial*u < d^j) :
    u < n.choose j :=
  Nat.lt_of_mul_lt_mul_left (hu.trans_le (pow_le_factorial_mul_choose h))

theorem root_capacity_bounds {k d : ℕ} (hk : 8 ≤ k) (hkd : k ≤ d) (hd : 260 ≤ d) :
    40*k^2*d^4 < capacity k (d-1) ∧
    40*k^3*d^3 < capacity d (k-1) ∧ 40*k^3*d^3 < capacity d (k-2) := by
  let F := (k-2).factorial
  have hF : 40*k^3*F < d^(k-5) := normalized_root_power_bound hk hkd hd
  have he1 : (k-1).factorial = (k-1)*F := by
    dsimp [F]
    conv_lhs => rw [show k-1=k-2+1 by omega,Nat.factorial_succ]
    rw [show k-2+1=k-1 by omega]
  have he2 : k.factorial = k*((k-1)*F) := by
    conv_lhs => rw [show k=k-1+1 by omega,Nat.factorial_succ]
    rw [he1,show k-1+1=k by omega]
  have mulpow (j : ℕ) (hm : k-5+j = k-(5-j)) :
      (40*k^3*F)*d^j < d^(k-(5-j)) := by
    rw [← hm,pow_add]
    exact Nat.mul_lt_mul_of_pos_right hF (pow_pos (by omega) _)
  have he : k-1 ≤ d := by omega
  constructor
  · unfold capacity
    apply cancel_factorial (d := d) (by omega)
    calc
      k.factorial*(40*k^2*d^4) = (40*k^3*F)*d^4*(k-1) := by rw [he2]; ring
      _ ≤ (40*k^3*F)*d^4*d := Nat.mul_le_mul_left _ he
      _ = (40*k^3*F)*d^5 := by ring
      _ < d^k := by simpa using mulpow 5 (by omega)
  · constructor
    · unfold capacity
      rw [Nat.choose_symm_add]
      apply cancel_factorial (d := d) (by omega)
      calc
        (k-1).factorial*(40*k^3*d^3) = (40*k^3*F)*d^3*(k-1) := by rw [he1]; ring
        _ ≤ (40*k^3*F)*d^3*d := Nat.mul_le_mul_left _ he
        _ = (40*k^3*F)*d^4 := by ring
        _ < d^(k-1) := by simpa using mulpow 4 (by omega)
    · unfold capacity
      rw [Nat.choose_symm_add]
      apply cancel_factorial (d := d) (by omega)
      change F*(40*k^3*d^3) < _
      calc
        F*(40*k^3*d^3) = (40*k^3*F)*d^3 := by ring
        _ < d^(k-2) := by simpa using mulpow 3 (by omega)

private theorem coarse_size_of_capacity {q h d H t : ℕ} (hq : 6 ≤ q) (hh : 4 ≤ h)
    (hs : q+h ≤ 2*d) (hH : h+1 ≤ H) (ht : tangentSize q h ≤ t)
    (hD : H ≤ d) (hN : 40*d*H*t^2 < capacity q h) :
    G1 q h ∧ G2 q h := by
  let T := tangentSize q h
  have hT : 21 ≤ T := by
    unfold T tangentSize
    have := Nat.mul_le_mul hq hh
    omega
  have hp : 9*T^2+21*T ≤ 10*t^2 := calc
    9*T^2+21*T ≤ 9*T^2+T*T := Nat.add_le_add_left (Nat.mul_le_mul_right _ hT) _
    _ = 10*T^2 := by ring
    _ ≤ 10*t^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht 2)
  have h1 : 2*(q+h)*(h+1)*(9*T^2+21*T) ≤ 40*d*H*t^2 := calc
    _ ≤ (2*(2*d))*H*(10*t^2) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hs) hH) hp
    _ = _ := by ring
  have h2 : 26*(h+1)^2*T^2 ≤ 40*d*H*t^2 := calc
    _ = (26*(h+1))*(h+1)*T^2 := by ring
    _ ≤ (40*d)*H*t^2 := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (by decide : 26 ≤ 40) (hH.trans hD)) hH)
      (Nat.pow_le_pow_left ht 2)
  exact ⟨h1.trans_lt hN, h2.trans_lt (hN.trans_le
    (by simpa using Nat.mul_le_mul_left (capacity q h) (show 1 ≤ q-1 by omega)))⟩

theorem root_coarse_sizes {k d : ℕ} (hk : 8 ≤ k) (hkd : k ≤ d) (hd : 260 ≤ d) :
    (G1 k (d-1) ∧ G2 k (d-1)) ∧
      (G1 d (k-1) ∧ G2 d (k-1)) ∧ (G1 d (k-2) ∧ G2 d (k-2)) := by
  obtain ⟨hl,hr₁,hr₂⟩ := root_capacity_bounds hk hkd hd
  have ht (q h : ℕ) (hq : 1 ≤ q) : tangentSize q h ≤ q*(h+1) := by
    unfold tangentSize
    rw [Nat.mul_succ]
    omega
  refine ⟨coarse_size_of_capacity (d := d) (H := d) (t := k*d) (by omega) (by omega)
    (by omega) (by omega) ((ht k (d-1) (by omega)).trans (by rw [show d-1+1=d by omega]))
    le_rfl ((by ring_nf at hl ⊢; exact hl)), ?_, ?_⟩
  · apply coarse_size_of_capacity (d := d) (H := k) (t := k*d) (by omega) (by omega)
      (by omega) (by omega) ((ht d (k-1) (by omega)).trans
        (by rw [show k-1+1=k by omega,Nat.mul_comm])) hkd
    ring_nf at hr₁ ⊢
    exact hr₁
  · apply coarse_size_of_capacity (d := d) (H := k) (t := k*d) (by omega) (by omega)
      (by omega) (by omega) ((ht d (k-2) (by omega)).trans
        (by rw [Nat.mul_comm k d]; exact Nat.mul_le_mul_left d (by omega))) hkd
    ring_nf at hr₂ ⊢
    exact hr₂

end
end BDD.GeneralDegree.UniformRoot
