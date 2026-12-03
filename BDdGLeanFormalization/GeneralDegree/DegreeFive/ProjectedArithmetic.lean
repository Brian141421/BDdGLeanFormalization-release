module

public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Checks
public import BDdGLeanFormalization.GeneralDegree.UniformMixedLargeBase
import Mathlib.Tactic

/-! # Exact rounded budgets for the actual projection of a unit split -/

namespace BDD.GeneralDegree.DegreeFive

open UnitTransfer
open UniformMixed (N L R capacities)

@[expose] public section

theorem exists_projected_round {q h a m l : ℕ} (hq : 5 ≤ q) (hh : 3 ≤ h)
    (P : Projection) (hleft : P.left = l*h) :
    ∃ α β : ℤ, (a : ℤ)*h ≤ ((q : ℤ)+h)*α ∧ ((q : ℤ)+h)*α < (a : ℤ)*h+((q : ℤ)+h)*h ∧
      ((q : ℤ)-1)*((h : ℤ)-1)*α+(h : ℤ)*β =
        L q h-(a : ℤ)*h-(m : ℤ)*P.left := by
  obtain ⟨α,β,hα,hα',he⟩ := UniformMixed.rounded_split (a := a) (q := q) (h := h)
    (by omega) (by omega) ((a : ℤ)*h) ((q : ℤ)+h) (by omega)
  refine ⟨α,β-m*(l : ℤ),hα,hα',?_⟩
  rw [hleft,Nat.cast_mul]
  linear_combination he

theorem nominal_projectedRight {q h a b m α β : ℕ} {P : Projection} {e : ℤ} :
    (projectedRight q h a b m α β P e).nominal =
      (a-α)*tangentSize (q-1) h+α*q+(b-β)*(h+1)+m*P.right+β := by
  by_cases hm : m = 0 <;> simp [projectedRight,RightSystem.nominal,hm,Nat.add_assoc]

structure ProjectedBudgets (q h a b m α β : ℕ) (P : Projection) (e : ℤ) : Prop where
  left : ((HyperplaneBudgets.leftBudget q h a α β+
          m*P.left : ℕ) : ℤ) = L q h
  right : ((projectedRight q h a b m α β P e).nominal : ℤ) = R q h+e
  next : (unitNominal q (h-1) α (a-α+β) (projectedUnits m P) .cone : ℤ) = L q h

theorem projected_budgets {q h a b m α β : ℕ} {tag : GroupTag} {dual : Bool} {P : Projection} {e : ℤ}
    (hq : 5 ≤ q) (hh : 3 ≤ h) (F : ProjectionFacts q h tag dual P) (ha : α ≤ a) (hb : β ≤ b)
    (hparent : (unitNominal q h a b m tag : ℤ) = N q h+e)
    (hr : ((q : ℤ)-1)*((h : ℤ)-1)*α+(h : ℤ)*β =
      L q h-(a : ℤ)*h-(m : ℤ)*P.left) :
    ProjectedBudgets q h a b m α β P e := by
  have hq' : ((q-1 : ℕ) : ℤ) = q-1 := Nat.cast_sub (by omega)
  have hh' : ((h-1 : ℕ) : ℤ) = h-1 := Nat.cast_sub (by omega)
  have ht : (tangentSize q h : ℤ) = q*(h : ℤ)+1 := by simp [tangentSize]
  have htr : (tangentSize (q-1) h : ℤ) = ((q : ℤ)-1)*h+1 := by simp [tangentSize,hq']
  have hl : ((HyperplaneBudgets.leftBudget q h a α β+
      m*P.left : ℕ) : ℤ) = L q h := by
    simp only [HyperplaneBudgets.leftBudget, Nat.cast_add, Nat.cast_mul, Nat.cast_sub ha,
      Nat.cast_one, hh']
    linear_combination hr
  refine ⟨hl,?_,?_⟩
  · rw [nominal_projectedRight]
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_sub (R := ℤ) ha,
      Nat.cast_sub (R := ℤ) hb]
    rw [htr]
    have hp : (P.nominal : ℤ) =
        P.left+P.right := by exact_mod_cast localProjection_budget (by omega : 1 ≤ q) F.parent
    rw [unitNominal, ← F.nominal] at hparent
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, ht, hp] at hparent
    linear_combination hparent-hr+(capacities (q := q) (h := h) (by omega) (by omega)).1
  · have he : (projectedUnits m P)*(removalProjection q (h-1) .cone).nominal =
        m*P.left := by
      cases hc : P.continues <;> simp [F.left,projectedUnits,hc,removalProjection,show h-1+1=h by omega]
    change ((α*tangentSize q (h-1)+(a-α+β)*(h-1+1)+
      projectedUnits m P*(removalProjection q (h-1) .cone).nominal : ℕ) : ℤ) = _
    rw [he,show h-1+1=h by omega]
    exact hl

structure ProjectedRound (q h a b m l : ℕ) (P : Projection) (e α β : ℤ) : Prop where
  exactLeft : ((q : ℤ)-1)*((h : ℤ)-1)*α+(h : ℤ)*β =
    L q h-(a : ℤ)*h-(m : ℤ)*P.left
  lower : 0 ≤ (α : ℚ)-(a : ℚ)*h/((q : ℚ)+h)
  upper : (α : ℚ)-(a : ℚ)*h/((q : ℚ)+h) < h
  cone : (β : ℚ) =
    (b : ℚ)*(h+1)/((q : ℚ)+h)+
    ((m : ℚ)*P.nominal-(e : ℚ))/((q : ℚ)+h) -
    (((q : ℚ)-1)*(h-1)/h)*((α : ℚ)-(a : ℚ)*h/((q : ℚ)+h)) -
    (m : ℚ)*l

theorem projected_round_of_balance {q h a b m l : ℕ} {tag : GroupTag} {P : Projection} {e : ℤ}
    (hq : 5 ≤ q) (hh : 3 ≤ h) (hleft : P.left = l*h)
    (hnom : P.nominal = (removalProjection q h tag).nominal)
    (hp : (unitNominal q h a b m tag : ℤ) = N q h+e) :
    ∃ α β : ℤ, ProjectedRound q h a b m l P e α β := by
  obtain ⟨α,β,hl,hu,he⟩ := exists_projected_round (a := a) (m := m) hq hh P hleft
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
  · let G : ℚ := P.nominal
    let J : ℚ := l
    let NN : ℚ := capacity q h
    let LL : ℚ := capacity q (h-1)
    have hLL : H*NN = S*LL := by
      dsimp [H,NN,S,LL,Q]
      exact_mod_cast (capacities (q := q) (h := h) (by omega) (by omega)).2.2.2
    have hb : (a : ℚ)*(Q*H+1)+(b : ℚ)*(H+1)+(m : ℚ)*G = NN+(e : ℚ) := by
      dsimp [Q,H,G,NN]
      rw [unitNominal,← hnom] at hp
      simp only [tangentSize,Nat.cast_add,Nat.cast_mul,Nat.cast_one] at hp
      exact_mod_cast hp
    have he' : (Q-1)*(H-1)*(α : ℚ)+H*(β : ℚ) =
        LL-(a : ℚ)*H-(m : ℚ)*J*H := by
      rw [hleft,Nat.cast_mul] at he
      dsimp [Q,H,LL,J]
      have he'' : ((q : ℚ)-1)*((h : ℚ)-1)*(α : ℚ)+(h : ℚ)*(β : ℚ) =
          (capacity q (h-1) : ℚ)-(a : ℚ)*h-(m : ℚ)*(l*h : ℚ) := by
        exact_mod_cast he
      linear_combination he''
    change (β : ℚ) = (b : ℚ)*(H+1)/S+((m : ℚ)*G-(e : ℚ))/S -
      ((Q-1)*(H-1)/H)*((α : ℚ)-(a : ℚ)*H/S)-(m : ℚ)*J
    field_simp [hh'.ne',hs.ne']
    linear_combination S*he' - H*hb - hLL

theorem projected_naturals {q h a b m l : ℕ} {tag : GroupTag} {dual : Bool} {P : Projection} {e α β : ℤ}
    (hq : 5 ≤ q) (hh : 3 ≤ h) (F : ProjectionFacts q h tag dual P)
    (hp : (unitNominal q h a b m tag : ℤ) = N q h+e)
    (hr : ProjectedRound q h a b m l P e α β)
    (ha : 0 ≤ α ∧ α ≤ a) (hb : 0 ≤ β ∧ β ≤ b) :
    ∃ an bn : ℕ, (an : ℤ) = α ∧ (bn : ℤ) = β ∧ an ≤ a ∧ bn ≤ b ∧
      ProjectedBudgets q h a b m an bn P e := by
  refine ⟨α.toNat,β.toNat,Int.toNat_of_nonneg ha.1,Int.toNat_of_nonneg hb.1,
    by omega,by omega,?_⟩
  apply projected_budgets hq hh F (by omega) (by omega) hp
  rw [Int.toNat_of_nonneg ha.1,Int.toNat_of_nonneg hb.1]
  exact hr.exactLeft

end
end BDD.GeneralDegree.DegreeFive
