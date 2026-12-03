module

public import BDdGLeanFormalization.GraphTransfer
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-!
# Nominal dimensions for the hyperplane induction rule
-/

open Module

namespace HyperplaneBudgets

@[expose] public section

/-- Nominal left dimension with `α` inside tangents and `β` inside cones. -/
def leftBudget (q h a α β : ℕ) : ℕ :=
  α * (q * (h - 1) + 1) + (a - α + β) * h

/-- Nominal right dimension with `α` inside tangents and `β` inside cones. -/
def rightBudget (q h a b α β : ℕ) : ℕ :=
  (a - α) * ((q - 1) * h + 1) + α * q + (b - β) * (h + 1) + β

theorem leftBudget_eq (q h a α β : ℕ) (hq : 1 ≤ q) (hh : 1 ≤ h) (ha : α ≤ a) :
    leftBudget q h a α β = a * h + α * ((q - 1) * (h - 1)) + β * h := by
  have eq : q = (q - 1) + 1 := (Nat.sub_add_cancel hq).symm
  have e : q * (h - 1) + 1 = h + (q - 1) * (h - 1) := by
    conv_lhs => rw [eq]
    calc
      _ = (h - 1 + 1) + (q - 1) * (h - 1) := by ring
      _ = _ := by rw [Nat.sub_add_cancel hh]
  rw [leftBudget, e]
  calc
    _ = (a - α + α) * h + α * ((q - 1) * (h - 1)) + β * h := by ring
    _ = _ := by rw [Nat.sub_add_cancel ha]

theorem budget_sum (q h a b α β : ℕ) (hq : 1 ≤ q) (hh : 1 ≤ h)
    (ha : α ≤ a) (hb : β ≤ b) :
    leftBudget q h a α β + rightBudget q h a b α β =
      a * (q * h + 1) + b * (h + 1) := by
  have el : q * (h - 1) + 1 + q = q * h + 1 := by
    calc
      _ = q * (h - 1 + 1) + 1 := by ring
      _ = _ := by rw [Nat.sub_add_cancel hh]
  have er : h + ((q - 1) * h + 1) = q * h + 1 := by
    calc
      _ = (q - 1 + 1) * h + 1 := by ring
      _ = _ := by rw [Nat.sub_add_cancel hq]
  rw [leftBudget, rightBudget]
  calc
    _ = α * (q * (h - 1) + 1 + q) +
        (a - α) * (h + ((q - 1) * h + 1)) + (b - β + β) * (h + 1) := by ring
    _ = _ := by rw [el, er, ← Nat.add_mul, Nat.add_comm α, Nat.sub_add_cancel ha,
        Nat.sub_add_cancel hb]

theorem capacity_sum (q h : ℕ) (hq : 1 ≤ q) :
    (q+h-1).choose q + (q+h-1).choose (q-1) = (q+h).choose q := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  rw [show k + 1 + h - 1 = k + h by omega, show k + 1 + h = k + h + 1 by omega,
    Nat.succ_sub_one, Nat.choose_succ_succ, add_comm]

theorem min_add_min_eq {PL PR NL NR : ℕ}
    (h : (PL ≤ NL ∧ PR ≤ NR) ∨ (NL ≤ PL ∧ NR ≤ PR)) :
    min PL NL + min PR NR = min (PL + PR) (NL + NR) := by
  rcases h with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · rw [min_eq_left hl, min_eq_left hr, min_eq_left (Nat.add_le_add hl hr)]
  · rw [min_eq_right hl, min_eq_right hr, min_eq_right (Nat.add_le_add hl hr)]

/-- A sign-compatible budget certifies maximal rank from bounds on the actual
right projection and the actual left intersection. -/
theorem finrank_graphSum_eq_min_of_bounds
    {K L R X : Type*} [Field K] [AddCommGroup L] [Module K L] [FiniteDimensional K L]
    [AddCommGroup R] [Module K R] [FiniteDimensional K R] [AddCommGroup X] [Module K X]
    (L₀ : Submodule K L) (A : X →ₗ[K] R) (B : X →ₗ[K] L) {PL PR : ℕ}
    (h : (PL ≤ finrank K L ∧ PR ≤ finrank K R) ∨
      (finrank K L ≤ PL ∧ finrank K R ≤ PR))
    (hl : min PL (finrank K L) ≤ finrank K (GraphTransfer.leftPart L₀ A B))
    (hr : min PR (finrank K R) ≤ finrank K A.range)
    (hu : finrank K (GraphTransfer.graphSum L₀ A B) ≤ PL + PR) :
    finrank K (GraphTransfer.graphSum L₀ A B) = min (PL + PR) (finrank K (L × R)) := by
  apply le_antisymm (le_min hu (Submodule.finrank_le _))
  rw [Module.finrank_prod, ← min_add_min_eq h, GraphTransfer.finrank_graphSum, add_comm]
  exact Nat.add_le_add hr hl

end

end HyperplaneBudgets
