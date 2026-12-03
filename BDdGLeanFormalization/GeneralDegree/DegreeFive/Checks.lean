module

public import BDdGLeanFormalization.GeneralDegree.UnitSoundnessChecks
public import BDdGLeanFormalization.GeneralDegree.UniformRootCounts
import Mathlib.Tactic

/-! # Exact projection and checker equations for degree-five unit splits -/

namespace BDD.GeneralDegree.DegreeFive

open UnitTransfer

@[expose] public section

def fiveEnhanced (h : ℕ) : Projection := ⟨3*(h+1)+1,3*h,4,true⟩

theorem localProjection_five_enhanced {h : ℕ} (hh : 4 ≤ h) :
    localProjection 5 h .enhanced false .unit = some (fiveEnhanced h) := by
  simp [localProjection,LocalBlock.shape,LocalBlock.valid,LocalBlock.small,fiveEnhanced,
    hh,show 8 ≤ 5+h by omega]

theorem localProjection_five_cone {h : ℕ} (hh : 3 ≤ h) :
    localProjection 5 h .cone false .unit = some (removalProjection 5 h .cone) := by
  simp [localProjection,LocalBlock.shape,LocalBlock.valid,LocalBlock.small,removalProjection,
    show 4 ≤ h+1 by omega,show 8 ≤ 5+h by omega]

/-- Counts and dimensions in the original right-system order. -/
def projectedRight (q h a b m α β : ℕ) (P : Projection) (er : ℤ) : RightSystem :=
  ⟨replayCapacity (q-1) h,[(a-α,tangentSize (q-1) h),(α,q),(b-β,h+1)] ++
    (if m = 0 then [] else [(m,P.right)]),β,er⟩

def projectedUnits (m : ℕ) (P : Projection) : ℕ := if P.continues then m else 0

def projectedChild (q h a m α β : ℕ) (P : Projection) (dual : Bool) (el : ℤ) : MixedState :=
  unitState q (h-1) α (a-α+β) (projectedUnits m P) .cone dual el

/-- The hypotheses certify the two projections used by the unmodified checker. -/
structure ProjectionFacts (q h : ℕ) (tag : GroupTag) (dual : Bool) (P : Projection) : Prop where
  parent : localProjection q h tag dual .unit = some P
  child : P.continues = true →
    localProjection q (h-1) .cone dual .unit = some (removalProjection q (h-1) .cone)
  nominal : P.nominal = (removalProjection q h tag).nominal
  left : P.left = if P.continues then 3*h else 0

theorem enhancedFacts {h : ℕ} (hh : 4 ≤ h) : ProjectionFacts 5 h .enhanced false (fiveEnhanced h) :=
  ⟨localProjection_five_enhanced hh,fun _ => localProjection_five_cone (by omega),rfl,rfl⟩

theorem fiveConeFacts {h : ℕ} (hh : 3 ≤ h) :
    ProjectionFacts 5 h .cone false (removalProjection 5 h .cone) :=
  ⟨localProjection_five_cone hh,fun h => by contradiction,rfl,rfl⟩

theorem coneFacts {q h : ℕ} (hq : 6 ≤ q) (hh : 3 ≤ h) (dual : Bool) :
    ProjectionFacts q h .cone dual (removalProjection q h .cone) :=
  ⟨localProjection_unit_cone hq hh dual,fun h => by contradiction,rfl,rfl⟩

theorem tangentFacts {q h : ℕ} (hq : 6 ≤ q) (hh : 4 ≤ h) (dual : Bool) :
    ProjectionFacts q h .tangent dual (removalProjection q h .tangent) :=
  ⟨localProjection_unit hq hh .tangent dual,
    fun _ => localProjection_unit_cone hq (by omega) dual,rfl,rfl⟩

structure ProjectedRemovalFacts (q h a b m α β : ℕ) (tag : GroupTag) (dual : Bool)
    (P : Projection) (e el : ℤ) (child : MixedState) (right : RightSystem) : Prop where
  insideTangents_le : α ≤ a
  insideCones_le : β ≤ b
  compatible : Compatible e el (e-el)
  child_eq : child = projectedChild q h a m α β P dual el
  right_eq : right = projectedRight q h a b m α β P (e-el)
  parent_valid : (unitState q h a b m tag dual e).validBudget (unitProjections m P) = true
  child_balance : (unitNominal q (h-1) α (a-α+β) (projectedUnits m P) .cone : ℤ) =
    (capacity q (h-1) : ℤ)+el
  rect : right.rect = true

set_option maxHeartbeats 1200000 in
theorem projectedRemovalFacts {q h a b m α β : ℕ} {tag : GroupTag} {dual : Bool}
    {P : Projection} {e el : ℤ} {child : MixedState} {right : RightSystem}
    (F : ProjectionFacts q h tag dual P)
    (hc : (InternalStep.mk α β el).check (unitState q h a b m tag dual e) = some (child,right)) :
    ProjectedRemovalFacts q h a b m α β tag dual P e el child right := by
  have hp := F.parent
  have hcp := F.child
  by_cases hm : m = 0 <;> cases ht : P.continues <;>
    simp [InternalStep.check,unitState,unitBlocks,MixedState.projections,hm,hp,hcp,ht] at hc
  all_goals
    rcases hc with ⟨⟨hpv,hh,ha,hb,hcompat⟩,⟨⟨_,hcv⟩,hr⟩,hchild,hright⟩
    refine ⟨ha,hb,hcompat,?_,?_,?_,?_,hright ▸ hr⟩
    · simpa [projectedChild,projectedUnits,unitState,unitBlocks,hm,ht] using hchild.symm
    · simpa [projectedRight,hm] using hright.symm
    · simpa [unitState,unitBlocks,unitProjections,hm] using hpv
    · have hs : h-1+1 = h := by omega
      have hz : ((h-1 : ℕ) : ℤ)+1 = (h : ℤ) := by exact_mod_cast hs
      simp [MixedState.validBudget] at hcv
      simpa [unitNominal,projectedUnits,hm,ht,replayCapacity_eq,removalProjection,hs,hz] using hcv.2.2.2

set_option maxHeartbeats 1200000 in
theorem check_projected_removal {q h a b m α β : ℕ} {tag : GroupTag} {dual : Bool}
    {P : Projection} {e el : ℤ}
    (hq : 2 ≤ q) (hh : 3 ≤ h) (F : ProjectionFacts q h tag dual P)
    (ha : α ≤ a) (hb : β ≤ b) (hc : Compatible e el (e-el))
    (hp : (unitNominal q h a b m tag : ℤ) = (capacity q h : ℤ)+e)
    (hl : ((HyperplaneBudgets.leftBudget q h a α β+m*P.left : ℕ) : ℤ) =
      (capacity q (h-1) : ℤ)+el)
    (hr : (projectedRight q h a b m α β P (e-el)).rect = true) :
    (InternalStep.mk α β el).check (unitState q h a b m tag dual e) =
      some (projectedChild q h a m α β P dual el,projectedRight q h a b m α β P (e-el)) := by
  have hv := (unitValid_iff (a := a) (b := b) (m := m) (dual := dual) F.nominal).2
    ⟨hq,by omega,hp⟩
  have hs : h-1+1=h := by omega
  have hz : ((h-1 : ℕ) : ℤ)+1 = (h : ℤ) := by exact_mod_cast hs
  have h₂ : 2 ≤ h-1 := by omega
  have hleft := F.left
  have hpp := F.parent
  have hcp := F.child
  by_cases hm : m = 0 <;> cases ht : P.continues <;>
    simp_all [InternalStep.check,unitState,unitBlocks,MixedState.projections,unitProjections,
      projectedRight,projectedChild,projectedUnits,replayCapacity_eq,MixedState.validBudget,
      blocksValid,LocalBlock.valid,Nat.pos_of_ne_zero,HyperplaneBudgets.leftBudget,tangentSize,
      removalProjection]

end
end BDD.GeneralDegree.DegreeFive
