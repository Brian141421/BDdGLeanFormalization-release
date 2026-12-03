module

public import BDdGLeanFormalization.GeneralDegree.UnitMixedRank
import Mathlib.Tactic

/-! # Inverse extraction for the existing unit-only replay checkers -/

namespace BDD.GeneralDegree.UnitTransfer

@[expose] public section

theorem unitBlocks_injective : Function.Injective unitBlocks := by
  intro m n h
  by_cases hm : m = 0 <;> by_cases hn : n = 0 <;>
    simp_all [unitBlocks]

def unitProjections (m : ℕ) (P : Projection) : List (BlockMultiplicity × Projection) :=
  if m = 0 then [] else [(⟨.unit,m⟩,P)]

theorem unitState_projections {q h a b m : ℕ} {tag : GroupTag} {dual : Bool} {e : ℤ}
    {P : Projection} (hp : localProjection q h tag dual .unit = some P) :
    (unitState q h a b m tag dual e).projections = some (unitProjections m P) := by
  by_cases hm : m = 0 <;>
    simp [unitState, MixedState.projections, unitBlocks, unitProjections, hm, hp]

def unitNominal (q h a b m : ℕ) (tag : GroupTag) : ℕ :=
  a*tangentSize q h+b*(h+1)+m*(removalProjection q h tag).nominal

theorem unitValid_iff {q h a b m : ℕ} {tag : GroupTag} {dual : Bool} {e : ℤ} {P : Projection}
    (hp : P.nominal = (removalProjection q h tag).nominal) :
    (unitState q h a b m tag dual e).validBudget (unitProjections m P) = true ↔
      2 ≤ q ∧ 2 ≤ h ∧ (unitNominal q h a b m tag : ℤ) = (capacity q h : ℤ)+e := by
  by_cases hm : m = 0 <;>
    simp [MixedState.validBudget, unitState, blocksValid_unitBlocks,
      unitProjections, unitNominal, replayCapacity_eq, hm, hp]

theorem unitAchieves_rank {K : Type*} [Field K] [CharZero K] {q h a b m : ℕ}
    {tag : GroupTag} {dual : Bool} {e : ℤ}
    (H : UnitAchieves K (unitState q h a b m tag dual e)) :
    UnitMixedRank K q h a b m tag (min (capacity q h) (unitNominal q h a b m tag)) := by
  obtain ⟨n, ps, hn, _, _, hr⟩ := H
  have h : m = n := unitBlocks_injective hn
  subst n
  exact hr

theorem unitAchieves_of_rank {K : Type*} [Field K] [CharZero K] {q h a b m : ℕ}
    {tag : GroupTag} {dual : Bool} {e : ℤ} {P : Projection}
    (hp : localProjection q h tag dual .unit = some P)
    (hv : (unitState q h a b m tag dual e).validBudget (unitProjections m P) = true)
    (hr : UnitMixedRank K q h a b m tag (min (capacity q h) (unitNominal q h a b m tag))) :
    UnitAchieves K (unitState q h a b m tag dual e) :=
  ⟨m, unitProjections m P, rfl, unitState_projections hp, hv, hr⟩

def continuingUnits (m : ℕ) (tag : GroupTag) := if tag = .tangent then m else 0

structure RemovalFacts (q h a b m α β : ℕ) (tag : GroupTag) (dual : Bool) (e el : ℤ)
    (child : MixedState) (right : RightSystem) : Prop where
  insideTangents_le : α ≤ a
  insideCones_le : β ≤ b
  compatible : Compatible e el (e-el)
  child_eq : child = removalChild q h a m α β tag dual el
  right_eq : right = removalRight q h a b m α β tag (e-el)
  parent_valid : (unitState q h a b m tag dual e).validBudget
    (unitProjections m (removalProjection q h tag)) = true
  child_balance : (unitNominal q (h-1) α (a-α+β) (continuingUnits m tag) .cone : ℤ) =
    (capacity q (h-1) : ℤ)+el
  rect : right.rect = true

set_option maxHeartbeats 1200000 in
theorem removalFacts_of_height {q h a b m α β : ℕ} {tag : GroupTag} {dual : Bool} {e el : ℤ}
    {child : MixedState} {right : RightSystem}
    (hq : 6 ≤ q) (hh : 3 ≤ h) (ht : tag = .cone ∨ 4 ≤ h)
    (hc : (InternalStep.mk α β el).check (unitState q h a b m tag dual e) = some (child,right)) :
    RemovalFacts q h a b m α β tag dual e el child right := by
  have hp : localProjection q h tag dual .unit = some (removalProjection q h tag) := by
    rcases ht with rfl | ht
    · exact localProjection_unit_cone hq hh dual
    · exact localProjection_unit hq ht tag dual
  have hcp (htan : tag = .tangent) :=
    localProjection_unit_cone hq (show 3 ≤ h-1 by
      have ht' := ht.resolve_left (by simp [htan])
      omega) dual
  have hh' : h-1+1 = h := by omega
  have hz : ((h-1 : ℕ) : ℤ)+1 = h := by exact_mod_cast hh'
  cases tag <;> by_cases hm : m = 0 <;>
    simp [InternalStep.check, unitState, unitBlocks, MixedState.projections,
      hm, hp, hcp, removalProjection, replayCapacity_eq, hh'] at hc
  all_goals
    rcases hc with ⟨⟨hpv,_,ha,hb,hcompat⟩,⟨⟨_,hcv⟩,hr⟩,hchild,hright⟩
    refine ⟨ha,hb,hcompat,?_,?_,?_,?_,hright ▸ hr⟩
    · simpa [removalChild, unitState, unitBlocks, hm] using hchild.symm
    · simpa [removalRight, hm, replayCapacity_eq, removalProjection] using hright.symm
    · simpa [unitState, unitBlocks, unitProjections, hm, removalProjection] using hpv
    · have h := hcv
      simp [MixedState.validBudget] at h
      simpa [unitNominal, continuingUnits, hm, replayCapacity_eq, removalProjection, hh',hz] using h.2.2.2

theorem removalFacts {q h a b m α β : ℕ} {tag : GroupTag} {dual : Bool} {e el : ℤ}
    {child : MixedState} {right : RightSystem}
    (hq : 6 ≤ q) (hh : 4 ≤ h)
    (hc : (InternalStep.mk α β el).check (unitState q h a b m tag dual e) = some (child,right)) :
    RemovalFacts q h a b m α β tag dual e el child right :=
  removalFacts_of_height hq (by omega) (Or.inr hh) hc

structure RootFacts (key : RootKey) (step : RootStep) (m : ℕ)
    (left right : MixedState) : Prop where
  order_eq : step.inside+step.outside = key.order
  units_le : 3*m ≤ step.outside
  compatible : Compatible ((key.nominal : ℤ)-key.ambient) step.leftOffset step.rightOffset
  left_eq : left = unitState (step.orientedDegree key) (step.orientedHeight key-1)
    step.inside (step.outside-3*m) m .enhanced false step.leftOffset
  right_eq : right = unitState (step.orientedHeight key) (step.orientedDegree key-1)
    (step.outside-3*m) step.inside m .tangent true step.rightOffset
  left_balance :
    (unitNominal (step.orientedDegree key) (step.orientedHeight key-1)
      step.inside (step.outside-3*m) m .enhanced : ℤ) =
      (capacity (step.orientedDegree key) (step.orientedHeight key-1) : ℤ)+step.leftOffset
  right_balance :
    (unitNominal (step.orientedHeight key) (step.orientedDegree key-1)
      (step.outside-3*m) step.inside m .tangent : ℤ) =
      (capacity (step.orientedHeight key) (step.orientedDegree key-1) : ℤ)+step.rightOffset

set_option maxHeartbeats 1200000 in
theorem rootFacts {key : RootKey} {step : RootStep} {m : ℕ} {left right : MixedState}
    (hq : 5 ≤ step.orientedDegree key) (hh : 5 ≤ step.orientedHeight key)
    (hb : step.blocks = unitBlocks m) (hc : step.check key = some (left,right)) :
    RootFacts key step m left right := by
  obtain ⟨P,hP,hn⟩ := rootEnhancedProjection hq hh
  have hR := rootTangentProjection hq hh
  let q := step.orientedDegree key
  let h := step.orientedHeight key
  let a := step.inside
  let b := step.outside
  have hvL : P.nominal = (removalProjection q (h-1) .enhanced).nominal := by
    rw [hn]
    change 3*h+1 = 3*(h-1+1)+1
    rw [show h-1+1=h by dsimp [h]; omega]
  have hpL := unitState_projections (a := a) (b := b-3*m) (m := m)
    (e := step.leftOffset) hP
  have hpR := unitState_projections (a := b-3*m) (b := a) (m := m)
    (e := step.rightOffset) hR
  simp only [RootStep.check, hb] at hc
  have hJ : ((unitBlocks m).map fun x => x.count*x.block.shape.planes).sum = 3*m := by
    by_cases hm : m = 0 <;> simp [unitBlocks,hm,LocalBlock.shape,Nat.mul_comm]
  have hC : ((unitBlocks m).map fun x => x.count*x.block.shape.loss).sum = m := by
    by_cases hm : m = 0 <;> simp [unitBlocks,hm,LocalBlock.shape]
  rw [hJ,hC] at hc
  simp only [unitState, a, b, RootStep.orientedDegree, RootStep.orientedHeight] at hpL hpR
  simp [hpL,hpR,replayCapacity_eq] at hc
  obtain ⟨hguard,⟨hL,hR⟩,heL,heR⟩ := hc
  exact ⟨hguard.1.1.2.1,hguard.1.1.2.2,hguard.2.1,
    heL.symm,heR.symm,((unitValid_iff hvL).mp hL).2.2,((unitValid_iff rfl).mp hR).2.2⟩

end
end BDD.GeneralDegree.UnitTransfer
