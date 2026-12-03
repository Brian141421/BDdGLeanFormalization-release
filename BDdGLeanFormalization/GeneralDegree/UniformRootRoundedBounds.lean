module

public import BDdGLeanFormalization.GeneralDegree.UniformRootRemoval
import Mathlib.Tactic

/-! # Rational form of the exact rounded count equations -/

namespace BDD.GeneralDegree.UniformRoot

open UnitTransfer
open UniformMixed (N L R capacities)

@[expose] public section

structure Rounded (q h a b m : ℕ) (tag : GroupTag) (e α β : ℤ) : Prop where
  exactLeft : ((q : ℤ)-1)*((h : ℤ)-1)*α+(h : ℤ)*β =
    L q h-(a : ℤ)*h-(m : ℤ)*(removalProjection q h tag).left
  lower : 0 ≤ (α : ℚ)-(a : ℚ)*h/((q : ℚ)+h)
  upper : (α : ℚ)-(a : ℚ)*h/((q : ℚ)+h) < h
  cone : (β : ℚ) =
    (b : ℚ)*(h+1)/((q : ℚ)+h)+
    ((m : ℚ)*(removalProjection q h tag).nominal-(e : ℚ))/((q : ℚ)+h) -
    (((q : ℚ)-1)*(h-1)/h)*((α : ℚ)-(a : ℚ)*h/((q : ℚ)+h)) -
    (m : ℚ)*leftMultiplier tag

theorem rounded_of_balance {q h a b m : ℕ} {tag : GroupTag} {e : ℤ}
    (hq : 6 ≤ q) (hh : 4 ≤ h)
    (hp : (unitNominal q h a b m tag : ℤ) = N q h+e) :
    ∃ α β : ℤ, Rounded q h a b m tag e α β := by
  obtain ⟨α,β,hl,hu,he⟩ := exists_rounded_removal (a := a) (m := m) hq hh tag
  let Q : ℚ := q
  let H : ℚ := h
  let S := Q+H
  have hh' : 0 < H := by change 0 < (h : ℚ); exact_mod_cast (show 0 < h by omega)
  have hs : 0 < S := add_pos_of_nonneg_of_pos (by dsimp [Q]; positivity) hh'
  refine ⟨α,β,he,?_,?_,?_⟩
  · apply sub_nonneg.mpr
    exact (div_le_iff₀ hs).2 (by
      have h : (a : ℚ)*h ≤ ((q : ℚ)+h)*(α : ℚ) := by exact_mod_cast hl
      simpa [S,Q,H,mul_comm] using h)
  · change (α : ℚ)-(a : ℚ)*H/S < H
    have h' : (α : ℚ) < ((a : ℚ)*H+S*H)/S :=
      (lt_div_iff₀ hs).2 (by
        dsimp [S,Q,H]
        have hu' : ((q : ℚ)+h)*(α : ℚ) < (a : ℚ)*h+((q : ℚ)+h)*h := by exact_mod_cast hu
        simpa [mul_comm] using hu')
    rw [add_div,mul_div_cancel_left₀ _ hs.ne'] at h'
    linarith only [h']
  · let G : ℚ := (removalProjection q h tag).nominal
    let J : ℚ := leftMultiplier tag
    let NN : ℚ := capacity q h
    let LL : ℚ := capacity q (h-1)
    have hLL : H*NN = S*LL := by
      dsimp [H,NN,S,LL,Q]
      exact_mod_cast (capacities (q := q) (h := h) (by omega) (by omega)).2.2.2
    have hb : (a : ℚ)*(Q*H+1)+(b : ℚ)*(H+1)+(m : ℚ)*G = NN+(e : ℚ) := by
      dsimp [Q,H,G,NN]
      simp only [unitNominal,tangentSize,Nat.cast_add,Nat.cast_mul,Nat.cast_one] at hp
      exact_mod_cast hp
    have he' : (Q-1)*(H-1)*(α : ℚ)+H*(β : ℚ) =
        LL-(a : ℚ)*H-(m : ℚ)*J*H := by
      rw [(projection_dimensions hq hh tag).1,Nat.cast_mul] at he
      dsimp [Q,H,LL,J]
      have he'' : ((q : ℚ)-1)*((h : ℚ)-1)*(α : ℚ)+(h : ℚ)*(β : ℚ) =
          (capacity q (h-1) : ℚ)-(a : ℚ)*h-(m : ℚ)*(leftMultiplier tag*h : ℚ) := by
        exact_mod_cast he
      linear_combination he''
    change (β : ℚ) = (b : ℚ)*(H+1)/S+((m : ℚ)*G-(e : ℚ))/S -
      ((Q-1)*(H-1)/H)*((α : ℚ)-(a : ℚ)*H/S)-(m : ℚ)*J
    field_simp [hh'.ne',hs.ne']
    linear_combination S*he' - H*hb - hLL

theorem naturals_of_rounded {q h a b m : ℕ} {tag : GroupTag} {e α β : ℤ}
    (hq : 6 ≤ q) (hh : 4 ≤ h)
    (hp : (unitNominal q h a b m tag : ℤ) = N q h+e)
    (hr : Rounded q h a b m tag e α β)
    (ha : 0 ≤ α ∧ α ≤ a) (hb : 0 ≤ β ∧ β ≤ b) :
    ∃ an bn : ℕ, (an : ℤ) = α ∧ (bn : ℤ) = β ∧ an ≤ a ∧ bn ≤ b ∧
      RemovalBudgets q h a b m an bn tag e := by
  refine ⟨α.toNat,β.toNat,Int.toNat_of_nonneg ha.1,Int.toNat_of_nonneg hb.1,
    by omega,by omega,?_⟩
  apply removal_budgets hq hh (by omega) (by omega) hp
  rw [Int.toNat_of_nonneg ha.1,Int.toNat_of_nonneg hb.1]
  exact hr.exactLeft

end
end BDD.GeneralDegree.UniformRoot
