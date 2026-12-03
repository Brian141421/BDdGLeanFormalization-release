module

public import BDdGLeanFormalization.GeneralDegree.QuarticUniform.Arithmetic
public import BDdGLeanFormalization.GeneralDegree.QuarticUniform.Margins
import Mathlib.Tactic

/-! # Interpreting the rational formulas as actual checker capacities -/

namespace BDD.GeneralDegree.QuarticUniform

open Margins

@[expose] public section

theorem cap_root_left {d : ℕ} (hd : 1 ≤ d) :
    (capacity 4 (d-1) : ℚ) = capLroot d := by
  rw [capacity_four_rat, Nat.cast_sub hd]
  unfold capLroot
  ring

theorem cap_root_right (d : ℕ) : (capacity 3 d : ℚ) = capRroot d := by
  rw [capacity_three_rat]
  unfold capRroot
  ring

theorem cap_left_right₁ {d : ℕ} (hd : 1 ≤ d) :
    (capacity 3 (d-1) : ℚ) = capRleft1 d := by
  rw [capacity_three_rat, Nat.cast_sub hd]
  unfold capRleft1
  ring

theorem cap_left_right₂ {d : ℕ} (hd : 2 ≤ d) :
    (capacity 3 (d-2) : ℚ) = capRleft2 d := by
  rw [capacity_three_rat, Nat.cast_sub hd]
  unfold capRleft2
  ring

theorem cap_funnel {d : ℕ} (hd : 3 ≤ d) :
    (capacity 4 (d-3) : ℚ) = capFunnel d := by
  rw [capacity_four_rat, Nat.cast_sub hd]
  unfold capFunnel
  ring

theorem cap_square (d : ℕ) : (capacity 2 d : ℚ) = capSquare d := by
  rw [capacity_two_rat]
  unfold capSquare
  ring

theorem signed_to_natural {x : ℤ} {a : ℕ} (h0 : (0 : ℚ) ≤ (x : ℚ))
    (h1 : (x : ℚ) ≤ (a : ℚ)) :
    x.toNat ≤ a ∧ (x.toNat : ℤ) = x ∧ (x.toNat : ℚ) = (x : ℚ) := by
  have hx : 0 ≤ x := by exact_mod_cast h0
  have he := Int.toNat_of_nonneg hx
  have hl : x ≤ (a : ℤ) := by exact_mod_cast h1
  refine ⟨?_,he,by exact_mod_cast he⟩
  exact_mod_cast he.trans_le hl

end
end BDD.GeneralDegree.QuarticUniform
