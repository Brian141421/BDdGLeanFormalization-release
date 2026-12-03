module

public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic
import Mathlib.Data.Nat.Choose.Bounds

/-! # Arithmetic of the degree-three critical orders and mixed budgets -/

namespace Trivector

@[expose] public section

def D (n : ℕ) := 3*n-8
def M (n : ℕ) := n.choose 3
def A (n : ℕ) := (9*n*n-3*n)/2+5
def Q (n : ℕ) := A n / 81
def H (n : ℕ) := A n % 81
def E (n : ℕ) := M n - D n * Q n
def W (n : ℕ) := M n - M (n-27)
def restrictedCount (n : ℕ) := 3*n-122
def freeCount (n : ℕ) := 3*n-41
def insideCount (n e : ℕ) := Q (n-27)+e

theorem twice_A (n : ℕ) : 2 * A n = 9*n*n-3*n+10 := by
  have hc : 9*n*n-3*n = (3*n)*(3*n-1) := by
    cases n with
    | zero => rfl
    | succ n =>
      rw [Nat.mul_sub_left_distrib, mul_one]
      congr 1
      ring
  have he : (9*n*n-3*n)%2 = 0 := by
    rw [hc, Nat.mul_mod]
    by_cases h : (3*n)%2 = 0
    · simp [h]
    · have h₁ : (3*n-1)%2 = 0 := by omega
      simp [h₁]
  have h := Nat.mod_add_div (9*n*n-3*n) 2
  unfold A
  omega

theorem remainder (n : ℕ) : A n = 81*Q n+H n := by
  have h := Nat.mod_add_div (A n) 81
  unfold Q H
  omega

theorem remainder_bounds (n : ℕ) : 2 ≤ H n ∧ H n ≤ 80 ∧ H n % 3 = 2 := by
  have hd : 3*n ≤ 9*n*n := by
    cases n with
    | zero => simp
    | succ n => nlinarith
  have h := twice_A n
  have hmod : (9*n*n)%3 = 0 := by
    rw [show 9*n*n = 3*(3*n*n) by ring]
    simp
  have hA : A n % 3 = 2 := by omega
  have hr := remainder n
  have ht : H n < 81 := Nat.mod_lt _ (by decide)
  omega

private theorem six_M (n : ℕ) : 6*M n = n*(n-1)*(n-2) := by
  rw [M, ← show (3 : ℕ).factorial = 6 by decide, ← Nat.descFactorial_eq_factorial_mul_choose]
  simp [Nat.descFactorial, mul_assoc, mul_comm]

theorem division_identity {n : ℕ} (hn : 3 ≤ n) : 81*M n = D n*A n+40 := by
  have h1 : 1 ≤ n := by omega
  have h2 : 2 ≤ n := by omega
  have h3 : 8 ≤ 3*n := by omega
  have h4 : 3*n ≤ 9*n*n := by nlinarith
  have ha := congrArg (fun x : ℕ => (x : ℤ)) (twice_A n)
  have hm := congrArg (fun x : ℕ => (x : ℤ)) (six_M n)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub h1, Nat.cast_sub h2,
    Nat.cast_sub h4] at ha hm
  have he : (81 : ℤ)*M n = (3*(n : ℤ)-8)*A n+40 := by
    have he : 2*((81 : ℤ)*M n - ((3*(n : ℤ)-8)*A n+40)) = 0 := by
      linear_combination 27 * hm - (3*(n : ℤ)-8) * ha
    omega
  have hd : ((D n : ℕ) : ℤ) = 3*(n : ℤ)-8 := by simp [D, Nat.cast_sub h3]
  rw [← hd] at he
  exact_mod_cast he

theorem step_A (n : ℕ) :
    A (n+27) = A n+81*(3*n+40) := by
  have h1 : 3*n ≤ 9*n*n := by cases n <;> nlinarith
  have h2 : 3*(n+27) ≤ 9*(n+27)*(n+27) := by nlinarith
  have ha := congrArg (fun x : ℕ => (x : ℤ)) (twice_A n)
  have hb := congrArg (fun x : ℕ => (x : ℤ)) (twice_A (n+27))
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub h1, Nat.cast_sub h2] at ha hb
  have he : (A (n+27) : ℤ) = A n+81*(3*(n : ℤ)+40) := by
    have he : 2*((A (n+27) : ℤ) - (A n+81*(3*(n : ℤ)+40))) = 0 := by
      linear_combination hb - ha
    omega
  exact_mod_cast he

theorem step_Q (n : ℕ) : Q (n+27) = Q n+3*n+40 := by
  unfold Q
  rw [step_A, Nat.add_mul_div_left _ _ (by decide : 0 < 81)]
  omega

theorem step_H (n : ℕ) : H (n+27) = H n := by
  simp [H, step_A, Nat.add_mod]

theorem step_D {n : ℕ} (hn : 3 ≤ n) : D (n+27) = D n+81 := by
  unfold D
  omega

/-- Euclidean quotient and residual budget, valid even below the critical-floor range. -/
theorem budget_identity {n : ℕ} (hn : 3 ≤ n) :
    M n = D n*Q n+E n ∧ 81*E n = D n*H n+40 := by
  have h := division_identity hn
  rw [remainder n, mul_add, ← mul_assoc, mul_comm (D n) 81, mul_assoc] at h
  unfold E
  omega

theorem critical_floor {n : ℕ} (hn : 17 ≤ n) :
    M n / D n = Q n ∧ 0 < E n ∧ E n < D n := by
  obtain ⟨he, hr⟩ := budget_identity (n := n) (by omega)
  obtain ⟨_, hh, _⟩ := remainder_bounds n
  have hd : 40 < D n := by unfold D; omega
  have hb : D n*H n ≤ D n*80 := Nat.mul_le_mul_left _ hh
  have hl : E n < D n := by omega
  refine ⟨?_, by omega, hl⟩
  rw [he, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hl, add_zero]

theorem critical_ceiling {n : ℕ} (hn : 17 ≤ n) :
    (M n + D n - 1) / D n = Q n+1 := by
  obtain ⟨_, hp, hl⟩ := critical_floor hn
  have he := (budget_identity (n := n) (by omega)).1
  have hd : 0 < D n := by unfold D; omega
  have h : M n+D n-1 = (Q n+1)*D n+(E n-1) := by
    rw [he, add_mul, one_mul, mul_comm (Q n)]
    omega
  rw [h, mul_comm (Q n+1), Nat.mul_add_div hd, Nat.div_eq_of_lt (by omega : E n-1 < D n), add_zero]

theorem step_E {n : ℕ} (hn : 3 ≤ n) : E (n+27) = E n+H n := by
  have ha := (budget_identity hn).2
  have hb := (budget_identity (n := n+27) (by omega)).2
  rw [step_D hn, step_H, add_mul] at hb
  omega

theorem mixed_counts {n e : ℕ} (hn : 58 ≤ n) :
    insideCount n e = insideCount (n-27) e+restrictedCount n ∧
    freeCount n = restrictedCount n+81 ∧
    freeCount (n-27) = restrictedCount n := by
  have he : n-54+27 = n-27 := by omega
  have hq := step_Q (n-54)
  rw [he] at hq
  unfold insideCount restrictedCount freeCount
  rw [hq, show n-27-27 = n-54 by omega]
  omega

theorem ordinary_counts {n e : ℕ} (hn : 44 ≤ n) :
    Q n+e = insideCount n e+freeCount n := by
  have h := step_Q (n-27)
  rw [show n-27+27=n by omega] at h
  unfold insideCount freeCount
  omega

theorem quotient_budget {n : ℕ} (hn : 31 ≤ n) :
    W n = 81*insideCount n 0+D n*freeCount n+H n := by
  let t := n-27
  have ht : 3 ≤ t := by dsimp [t]; omega
  have htn : t+27 = n := by dsimp [t]; omega
  have h := budget_identity ht
  have h' := budget_identity (n := t+27) (by omega)
  rw [step_D ht, step_Q, step_E ht] at h'
  have hc : freeCount n = 3*t+40 := by unfold freeCount; dsimp [t]; omega
  have hq : insideCount n 0 = Q t := by simp [insideCount,t]
  have hh : H n = H t := by rw [← htn, step_H]
  have hd : D n = D t+81 := by rw [← htn, step_D ht]
  have he : M n = M t + (81*Q t+(D t+81)*(3*t+40)+H t) := by
    rw [← htn]
    rw [h'.1, h.1]
    ring
  unfold W
  rw [show n-27=t from rfl, hq, hc, hd, hh, he]
  omega

theorem step_W {n : ℕ} (hn : 58 ≤ n) :
    W n = W (n-27)+729*(n-28) := by
  let t := n-54
  have ht : 4 ≤ t := by dsimp [t]; omega
  have hm₀ := congrArg (fun x : ℕ => (x : ℤ)) (six_M t)
  have hm₁ := congrArg (fun x : ℕ => (x : ℤ)) (six_M (t+27))
  have hm₂ := congrArg (fun x : ℕ => (x : ℤ)) (six_M (t+54))
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add,
    Nat.cast_sub (show 1 ≤ t by omega), Nat.cast_sub (show 2 ≤ t by omega),
    Nat.cast_sub (show 1 ≤ t+27 by omega), Nat.cast_sub (show 2 ≤ t+27 by omega),
    Nat.cast_sub (show 1 ≤ t+54 by omega), Nat.cast_sub (show 2 ≤ t+54 by omega)] at hm₀ hm₁ hm₂
  have hd : (M (t+54) : ℤ)-2*(M (t+27) : ℤ)+M t = 729*((t : ℤ)+26) := by
    have he : 6*((M (t+54) : ℤ)-2*(M (t+27) : ℤ)+M t - 729*((t : ℤ)+26))=0 := by
      linear_combination hm₂-2*hm₁+hm₀
    omega
  have hc : M t ≤ M (t+27) := Nat.choose_le_choose _ (by omega)
  have hc' : M (t+27) ≤ M (t+54) := Nat.choose_le_choose _ (by omega)
  have hn₁ : n-27 = t+27 := by dsimp [t]; omega
  have hn₂ : n-27-27 = t := by dsimp [t]; omega
  have hn₃ : n-28 = t+26 := by dsimp [t]; omega
  have hn₄ : n = t+54 := by dsimp [t]; omega
  unfold W
  rw [hn₂, hn₁, hn₃, hn₄]
  omega

theorem rectangular_budget {n : ℕ} (hn : 54 ≤ n) :
    2*81*restrictedCount n+81*D n = 729*(n-28) := by
  unfold restrictedCount D
  omega

/-- Unbounded coverage of the simplified B recurrence. -/
theorem b_coverage (B : ℕ → Prop) (base : B 54)
    (step : ∀ n d, 54 ≤ n → 4 ≤ d → d ≤ 7 → B n → B (n+d)) :
    ∀ n, 58 ≤ n → B n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases h : n ≤ 61
    · exact (show 54+(n-54)=n by omega) ▸ step 54 (n-54) (by decide) (by omega) (by omega) base
    · exact (show n-4+4=n by omega) ▸ step (n-4) 4 (by omega) (by decide) (by decide)
        (ih (n-4) (by omega) (by omega))

/-- All mixed orders follow from the 27 consecutive base dimensions and the step rule. -/
theorem f_coverage (B : ℕ → Prop) (F : ℕ → Fin 2 → Prop)
    (b : ∀ n, 58 ≤ n → B n)
    (base : ∀ n, 31 ≤ n → n ≤ 57 → ∀ e, F n e)
    (step : ∀ n e, 58 ≤ n → B n → F (n-27) e → F n e) :
    ∀ n, 31 ≤ n → ∀ e, F n e := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn e
    by_cases h : n ≤ 57
    · exact base n hn h e
    · exact step n e (by omega) (b n (by omega)) (ih (n-27) (by omega) (by omega) e)

end

end Trivector
