module

public import BDdGLeanFormalization.GeneralDegree.QuarticUniform.Capacity
import Mathlib.Tactic

/-! # The two rounded quartic removals, with their exact displacement intervals -/

namespace BDD.GeneralDegree.QuarticUniform

open UniformMixed (N L)

@[expose] public section

theorem rounded_quartic_balance {h a b G j shift : ℕ} {e : ℤ} (hh : 1 ≤ h)
    (hb : (a : ℤ)*(4*(h : ℤ)+1)+b*((h : ℤ)+1)+G = N 4 h+e) :
    ∃ α β : ℤ,
      let H : ℚ := h
      let s := H+4
      let z := (α : ℚ)-(a : ℚ)*H/s
      (shift : ℚ)*H ≤ z ∧ z < ((shift : ℚ)+1)*H ∧
      (β : ℚ) = (b : ℚ)*(H+1)/s+((G : ℚ)-(e : ℚ))/s-3*(H-1)/H*z-j ∧
      3*((h : ℤ)-1)*α+(h : ℤ)*β = L 4 h-(a : ℤ)*h-(j : ℤ)*h := by
  obtain ⟨α,β,hlo,hhi,he⟩ := shifted_round h a j shift hh
  let H : ℚ := h
  let s := H+4
  let z := (α : ℚ)-(a : ℚ)*H/s
  have hp : 0 < H := by dsimp [H]; exact_mod_cast (show 0 < h by omega)
  have hs : 0 < s := by dsimp [s]; linarith
  have h₀ : (a : ℚ)*H+(shift : ℚ)*H*s ≤ s*(α : ℚ) := by
    dsimp [s,H]
    exact_mod_cast (by linarith only [hlo] : (a : ℤ)*h+(shift : ℤ)*h*((h : ℤ)+4) ≤ ((h : ℤ)+4)*α)
  have h₁ : s*(α : ℚ) < (a : ℚ)*H+((shift : ℚ)+1)*H*s := by
    dsimp [s,H]
    exact_mod_cast (by linarith only [hhi] : ((h : ℤ)+4)*α < (a : ℤ)*h+((shift : ℤ)+1)*h*((h : ℤ)+4))
  have eL : 3*(H-1)*(α : ℚ)+H*(β : ℚ) =
      (capacity 4 (h-1) : ℚ)-(a : ℚ)*H-(j : ℚ)*H := by
    dsimp [H]
    dsimp [L] at he
    exact_mod_cast he
  have eN : (a : ℚ)*(4*H+1)+(b : ℚ)*(H+1)+G = (capacity 4 h : ℚ)+(e : ℚ) := by
    dsimp [H]
    exact_mod_cast hb
  have hc : H*(capacity 4 h : ℚ) = (4+H)*(capacity 4 (h-1) : ℚ) := by
    have hq := (UniformMixed.capacities (q := 4) (h := h) (by decide) hh).2.2.2
    dsimp [H]
    exact_mod_cast hq
  refine ⟨α,β,?_,?_,?_,he⟩
  · change (shift : ℚ)*H ≤ z
    unfold z
    have h : ((a : ℚ)*H+(shift : ℚ)*H*s)/s ≤ (α : ℚ) :=
      (div_le_iff₀ hs).2 (by linarith only [h₀])
    rw [add_div, mul_div_cancel_right₀ _ hs.ne'] at h
    linarith only [h]
  · change z < ((shift : ℚ)+1)*H
    dsimp [z]
    have h : (α : ℚ) < ((a : ℚ)*H+((shift : ℚ)+1)*H*s)/s :=
      (lt_div_iff₀ hs).2 (by linarith only [h₁])
    rw [add_div, mul_div_cancel_right₀ _ hs.ne'] at h
    linarith only [h]
  · change (β : ℚ) = (b : ℚ)*(H+1)/s+((G : ℚ)-(e : ℚ))/s-3*(H-1)/H*z-j
    dsimp [z]
    field_simp [hs.ne',hp.ne']
    dsimp [s]
    linear_combination (H+4)*eL - hc - H*eN

structure QuarticSplit (h a b j : ℕ) where
  alpha : ℕ
  beta : ℕ
  alpha_le : alpha ≤ a
  beta_le : beta ≤ b
  left : ((HyperplaneBudgets.leftBudget 4 h a alpha beta+j*h : ℕ) : ℤ) = L 4 h

/-- Bounds propagate uniformly for either displacement, including the second removal's shift. -/
theorem split_with_bounds {h a b G j shift : ℕ} {e : ℤ} (hh : 1 ≤ h)
    (hbudget : (a : ℤ)*(4*(h : ℤ)+1)+b*((h : ℤ)+1)+G = N 4 h+e)
    (al au bl lo hi : ℚ)
    (ha₀ : al ≤ (a : ℚ)) (ha₁ : (a : ℚ) ≤ au) (hb : bl ≤ (b : ℚ))
    (hx₀ : lo ≤ ((G : ℚ)-(e : ℚ))/((h : ℚ)+4)-j)
    (hx₁ : ((G : ℚ)-(e : ℚ))/((h : ℚ)+4)-j ≤ hi)
    (hα : 0 < 4*al/((h : ℚ)+4)-((shift : ℚ)+1)*h)
    (hβ₀ : 0 < bl*((h : ℚ)+1)/((h : ℚ)+4)+lo-3*((h : ℚ)-1)*((shift : ℚ)+1))
    (hβ₁ : 0 < 3*bl/((h : ℚ)+4)-hi+3*((h : ℚ)-1)*(shift : ℚ)) :
    ∃ S : QuarticSplit h a b j,
      let H : ℚ := h
      let s := H+4
      let βlo := bl*(H+1)/s+lo-3*(H-1)*((shift : ℚ)+1)
      al*H/s+(shift : ℚ)*H ≤ (S.alpha : ℚ) ∧
      (S.alpha : ℚ) ≤ au*H/s+((shift : ℚ)+1)*H ∧
      βlo ≤ (S.beta : ℚ) ∧
      4*al/s+βlo-((shift : ℚ)+1)*H ≤ ((a-S.alpha+S.beta : ℕ) : ℚ) ∧
      ((a-S.alpha : ℕ) : ℚ) ≤ 4*au/s := by
  obtain ⟨α,β,hz₀,hz₁,hy,he⟩ := rounded_quartic_balance (j := j) (shift := shift) hh hbudget
  let H : ℚ := h
  let s := H+4
  let z := (α : ℚ)-(a : ℚ)*H/s
  let g := 3*(H-1)
  let βlo := bl*(H+1)/s+lo-g*((shift : ℚ)+1)
  have hH : 1 ≤ H := by dsimp [H]; exact_mod_cast hh
  have hp : 0 < H := by linarith
  have hs : 0 < s := by dsimp [s]; linarith
  have hg : 0 ≤ g := by dsimp [g]; linarith
  change (shift : ℚ)*H ≤ z at hz₀
  change z < ((shift : ℚ)+1)*H at hz₁
  change (β : ℚ) = (b : ℚ)*(H+1)/s+((G : ℚ)-e)/s-g/H*z-j at hy
  have hz : 0 ≤ z := (mul_nonneg (by positivity) hp.le).trans hz₀
  have hgz₀ : g*(shift : ℚ) ≤ g/H*z := by
    have h := mul_le_mul_of_nonneg_left hz₀ (div_nonneg hg hp.le)
    rwa [show g/H*((shift : ℚ)*H) = g*shift by field_simp [hp.ne']] at h
  have hgz₁ : g/H*z ≤ g*((shift : ℚ)+1) := by
    have h := mul_le_mul_of_nonneg_left hz₁.le (div_nonneg hg hp.le)
    rwa [show g/H*(((shift : ℚ)+1)*H) = g*((shift : ℚ)+1) by field_simp [hp.ne']] at h
  have hal := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ha₀ hp.le) hs.le
  have hau := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ha₁ hp.le) hs.le
  have hαl := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha₀ (by norm_num : (0:ℚ) ≤ 4)) hs.le
  have hαu := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha₁ (by norm_num : (0:ℚ) ≤ 4)) hs.le
  have hbl := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb (by linarith : 0 ≤ H+1)) hs.le
  have hb₁ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℚ) ≤ 3)) hs.le
  have ha_eq : (a : ℚ)*H/s+4*(a : ℚ)/s = a := by field_simp [hs.ne']; dsimp [s]
  have hb_eq : (b : ℚ)*(H+1)/s+3*(b : ℚ)/s = b := by field_simp [hs.ne']; dsimp [s]; ring
  have hdec : (a : ℚ)-(α : ℚ) = 4*(a : ℚ)/s-z := by dsimp [z]; linarith only [ha_eq]
  have hβ : βlo ≤ (β : ℚ) := by dsimp [βlo]; linarith only [hy,hx₀,hbl,hgz₁]
  have ha0 : 0 ≤ (α : ℚ) := by
    change (0:ℚ) ≤ (α : ℚ)-(a : ℚ)*H/s at hz
    have h : 0 ≤ (a : ℚ)*H/s := div_nonneg (mul_nonneg (by positivity) hp.le) hs.le
    linarith only [hz,h]
  have ha1 : (α : ℚ) ≤ a := by
    change 0 < 4*al/s-((shift : ℚ)+1)*H at hα
    linarith only [hα,hαl,hdec,hz₁]
  have hb0 : 0 ≤ (β : ℚ) := (show 0 < βlo from hβ₀).le.trans hβ
  have hb1 : (β : ℚ) ≤ b := by
    change 0 < 3*bl/s-hi+g*(shift : ℚ) at hβ₁
    linarith only [hy,hx₁,hgz₀,hb₁,hβ₁,hb_eq]
  obtain ⟨haN,ea,ea'⟩ := signed_to_natural ha0 ha1
  obtain ⟨hbN,eb,eb'⟩ := signed_to_natural hb0 hb1
  have hleft : ((HyperplaneBudgets.leftBudget 4 h a α.toNat β.toNat+j*h : ℕ) : ℤ) = L 4 h := by
    rw [HyperplaneBudgets.leftBudget_eq _ _ _ _ _ (by decide) hh haN]
    norm_num [Nat.cast_sub hh,ea,eb]
    linarith only [he]
  refine ⟨⟨α.toNat,β.toNat,haN,hbN,hleft⟩,?_⟩
  dsimp only
  rw [Nat.cast_add,Nat.cast_sub haN,ea',eb']
  change al*H/s+(shift : ℚ)*H ≤ (α : ℚ) ∧ (α : ℚ) ≤ au*H/s+((shift : ℚ)+1)*H ∧
    βlo ≤ (β : ℚ) ∧ 4*al/s+βlo-((shift : ℚ)+1)*H ≤ (a : ℚ)-(α : ℚ)+(β : ℚ) ∧
    (a : ℚ)-(α : ℚ) ≤ 4*au/s
  change (shift : ℚ)*H ≤ (α : ℚ)-(a : ℚ)*H/s at hz₀
  have hu : (α : ℚ)-(a : ℚ)*H/s < ((shift : ℚ)+1)*H := hz₁
  exact ⟨by linarith only [hz₀,hal],by linarith only [hu,hau],hβ,
    by linarith only [hdec,hαl,hβ,hz₁],by linarith only [hdec,hαu,hz]⟩

end
end BDD.GeneralDegree.QuarticUniform
