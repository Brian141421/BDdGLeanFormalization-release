module

public import BDdGLeanFormalization.GeneralDegree.UniformRootCounts
public import BDdGLeanFormalization.GeneralDegree.UniformMixedLargeArithmetic
import Mathlib.Tactic

/-! # The rounded UNIT removal and its two exact budgets -/

namespace BDD.GeneralDegree.UniformRoot

open UnitTransfer
open UniformMixed (N L R capacities)

@[expose] public section

def leftMultiplier : GroupTag → ℕ
  | .tangent => 3
  | _ => 0

theorem projection_dimensions {q h : ℕ} (hq : 6 ≤ q) (hh : 4 ≤ h) (tag : GroupTag) :
    let P := removalProjection q h tag
    P.left = leftMultiplier tag*h ∧ P.nominal = P.left+P.right ∧
      0 < P.right ∧ P.nominal ≤ 3*tangentSize q h ∧ P.right ≤ 3*tangentSize q h := by
  have hqd : 5 ≤ q-1 := by omega
  have ht : tangentSize q h = tangentSize (q-1) h+h := by
    unfold tangentSize
    conv_lhs => rw [show q = q-1+1 by omega]
    simp [Nat.add_mul,Nat.add_right_comm]
  have hl : h+1 ≤ tangentSize (q-1) h := by
    unfold tangentSize
    have := Nat.mul_le_mul_right h (show 1 ≤ q-1 by omega)
    omega
  cases tag <;> simp [removalProjection,leftMultiplier] <;> omega

theorem exists_rounded_removal {q h a m : ℕ} (hq : 6 ≤ q) (hh : 4 ≤ h)
    (tag : GroupTag) :
    ∃ α β : ℤ, (a : ℤ)*h ≤ ((q : ℤ)+h)*α ∧ ((q : ℤ)+h)*α < (a : ℤ)*h+((q : ℤ)+h)*h ∧
      ((q : ℤ)-1)*((h : ℤ)-1)*α+(h : ℤ)*β =
        L q h-(a : ℤ)*h-(m : ℤ)*(removalProjection q h tag).left := by
  obtain ⟨α,β,hα,hα',he⟩ := UniformMixed.rounded_split (a := a) (q := q) (h := h)
    (by omega) (by omega) ((a : ℤ)*h) ((q : ℤ)+h) (by omega)
  refine ⟨α,β-m*(leftMultiplier tag : ℤ),hα,hα',?_⟩
  rw [(projection_dimensions hq hh tag).1,Nat.cast_mul]
  linear_combination he

theorem nominal_removalRight {q h a b m α β : ℕ} {tag : GroupTag} {e : ℤ} :
    (removalRight q h a b m α β tag e).nominal =
      (a-α)*tangentSize (q-1) h+α*q+(b-β)*(h+1)+m*(removalProjection q h tag).right+β := by
  by_cases hm : m = 0 <;> simp [removalRight,RightSystem.nominal,hm,Nat.add_assoc]

structure RemovalBudgets (q h a b m α β : ℕ) (tag : GroupTag) (e : ℤ) : Prop where
  left : ((HyperplaneBudgets.leftBudget q h a α β+
          m*(removalProjection q h tag).left : ℕ) : ℤ) = L q h
  right : ((removalRight q h a b m α β tag e).nominal : ℤ) = R q h+e
  next : (unitNominal q (h-1) α (a-α+β) (continuingUnits m tag) .cone : ℤ) = L q h

theorem removal_budgets {q h a b m α β : ℕ} {tag : GroupTag} {e : ℤ}
    (hq : 6 ≤ q) (hh : 4 ≤ h) (ha : α ≤ a) (hb : β ≤ b)
    (hparent : (unitNominal q h a b m tag : ℤ) = N q h+e)
    (hr : ((q : ℤ)-1)*((h : ℤ)-1)*α+(h : ℤ)*β =
      L q h-(a : ℤ)*h-(m : ℤ)*(removalProjection q h tag).left) :
    RemovalBudgets q h a b m α β tag e := by
  have hdims := projection_dimensions hq hh tag
  dsimp only at hdims
  have hq' : ((q-1 : ℕ) : ℤ) = q-1 := Nat.cast_sub (by omega)
  have hh' : ((h-1 : ℕ) : ℤ) = h-1 := Nat.cast_sub (by omega)
  have ht : (tangentSize q h : ℤ) = q*(h : ℤ)+1 := by simp [tangentSize]
  have htr : (tangentSize (q-1) h : ℤ) = ((q : ℤ)-1)*h+1 := by simp [tangentSize,hq']
  have hl : ((HyperplaneBudgets.leftBudget q h a α β+
      m*(removalProjection q h tag).left : ℕ) : ℤ) = L q h := by
    simp only [HyperplaneBudgets.leftBudget, Nat.cast_add, Nat.cast_mul, Nat.cast_sub ha,
      Nat.cast_one, hh']
    linear_combination hr
  refine ⟨hl,?_,?_⟩
  · rw [nominal_removalRight]
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_sub (R := ℤ) ha,
      Nat.cast_sub (R := ℤ) hb]
    rw [htr]
    have hp : ((removalProjection q h tag).nominal : ℤ) =
        (removalProjection q h tag).left+(removalProjection q h tag).right := by exact_mod_cast hdims.2.1
    simp only [unitNominal, Nat.cast_add, Nat.cast_mul, Nat.cast_one, ht, hp] at hparent
    linear_combination hparent-hr+(capacities (q := q) (h := h) (by omega) (by omega)).1
  · have he : (continuingUnits m tag)*(removalProjection q (h-1) .cone).nominal =
        m*(removalProjection q h tag).left := by
      cases tag <;> simp [continuingUnits,removalProjection,show h-1+1=h by omega]
    change ((α*tangentSize q (h-1)+(a-α+β)*(h-1+1)+
      continuingUnits m tag*(removalProjection q (h-1) .cone).nominal : ℕ) : ℤ) = _
    rw [he,show h-1+1=h by omega]
    exact hl

theorem removal_checked {q h a b m α β : ℕ} {tag : GroupTag} {dual : Bool} {e : ℤ}
    (hq : 6 ≤ q) (hh : 4 ≤ h) (ha : α ≤ a) (hb : β ≤ b)
    (hparent : (unitNominal q h a b m tag : ℤ) = N q h+e)
    (budgets : RemovalBudgets q h a b m α β tag e)
    (accepted : (removalRight q h a b m α β tag e).rect = true) :
    (InternalStep.mk α β 0).check (unitState q h a b m tag dual e) =
      some (removalChild q h a m α β tag dual 0,removalRight q h a b m α β tag e) := by
  simpa only [sub_zero,add_zero] using check_removal (el := 0) (dual := dual) hq hh ha hb
    (by simpa using compatible_right e) hparent (by simpa using budgets.left) (by simpa using accepted)

end
end BDD.GeneralDegree.UniformRoot
