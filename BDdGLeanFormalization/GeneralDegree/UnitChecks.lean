module

public import BDdGLeanFormalization.GeneralDegree.Replay
public import BDdGLeanFormalization.GeneralDegree.OrdinaryChecks
import Mathlib.Tactic

/-! # Scalar budgets for the existing unit-only replay checker -/

namespace BDD.GeneralDegree.UnitTransfer

@[expose] public section

/-- A multiplicity of zero is represented by the empty list. -/
def unitBlocks (m : ℕ) : List BlockMultiplicity :=
  if m = 0 then [] else [⟨.unit,m⟩]

def unitState (q h a b m : ℕ) (tag : GroupTag) (dual : Bool) (e : ℤ) : MixedState :=
  ⟨q,h,a,b,unitBlocks m,tag,dual,e⟩

/-- The unit-only restriction leaves the original checker in place. -/
def UnitOnly (s : MixedState) : Prop := ∃ m, s.blocks = unitBlocks m

/-- Budgets for the three splits on a common factor. -/
def removalProjection (q h : ℕ) : GroupTag → Projection
  | .tangent => ⟨3*tangentSize q h-1,3*h,3*tangentSize (q-1) h-1,true⟩
  | .cone => ⟨3*(h+1),0,3*(h+1),false⟩
  | .enhanced => ⟨3*(h+1)+1,0,3*(h+1)+1,false⟩

theorem localProjection_unit {q h : ℕ} (hq : 6 ≤ q) (hh : 4 ≤ h)
    (tag : GroupTag) (dual : Bool) :
    localProjection q h tag dual .unit = some (removalProjection q h tag) := by
  have hs : 8 ≤ q+h := by omega
  have ht : 1 ≤ 3*tangentSize (q-1) h := by unfold tangentSize; omega
  cases dual <;> cases tag <;>
    simp [localProjection, removalProjection, LocalBlock.shape, LocalBlock.valid,
      LocalBlock.small, hs, ht, hh, show 5 ≤ q by omega, hq, show 4 ≤ h+1 by omega]

/-- The cone child of a unit split is valid even at height three. -/
theorem localProjection_unit_cone {q h : ℕ} (hq : 6 ≤ q) (hh : 3 ≤ h) (dual : Bool) :
    localProjection q h .cone dual .unit = some (removalProjection q h .cone) := by
  cases dual <;>
    simp [localProjection, removalProjection, LocalBlock.shape, LocalBlock.valid,
      LocalBlock.small, show 8 ≤ q+h by omega, show 5 ≤ q by omega, hq, show 4 ≤ h+1 by omega]

theorem blocksValid_unitBlocks (m : ℕ) : blocksValid (unitBlocks m) = true := by
  by_cases hm : m = 0 <;>
    simp [unitBlocks, blocksValid, hm, LocalBlock.valid, Nat.pos_of_ne_zero]

/-- Exact right list, preserving the three ordinary labels and the unit
label even when two sizes coincide. -/
def removalRight (q h a b m α β : ℕ) (tag : GroupTag) (er : ℤ) : RightSystem :=
  ⟨replayCapacity (q-1) h,[(a-α,tangentSize (q-1) h),(α,q),(b-β,h+1)] ++
    (if m = 0 then [] else [(m,(removalProjection q h tag).right)]),β,er⟩

def removalChild (q h a m α β : ℕ) (tag : GroupTag) (dual : Bool) (el : ℤ) : MixedState :=
  unitState q (h-1) α (a-α+β) (if tag = .tangent then m else 0) .cone dual el

set_option maxHeartbeats 1200000 in
/-- Constructor for the actual internal checker from the signed parent
and child balances and the labelled rectangular budget. -/
theorem check_removal {q h a b m α β : ℕ} {tag : GroupTag} {dual : Bool} {e el : ℤ}
    (hq : 6 ≤ q) (hh : 4 ≤ h) (ha : α ≤ a) (hb : β ≤ b) (hc : Compatible e el (e-el))
    (hp : ((a*tangentSize q h+b*(h+1)+m*(removalProjection q h tag).nominal : ℕ) : ℤ) =
      (capacity q h : ℤ)+e)
    (hl : ((HyperplaneBudgets.leftBudget q h a α β+m*(removalProjection q h tag).left : ℕ) : ℤ) =
      (capacity q (h-1) : ℤ)+el)
    (hr : (removalRight q h a b m α β tag (e-el)).rect = true) :
    (InternalStep.mk α β el).check (unitState q h a b m tag dual e) =
      some (removalChild q h a m α β tag dual el, removalRight q h a b m α β tag (e-el)) := by
  have h₁ : 2 ≤ q := by omega
  have h₂ : 2 ≤ h := by omega
  have h₃ : 2 ≤ h-1 := by omega
  have h₄ : 3 ≤ h := by omega
  have hs : h-1+1 = h := by omega
  have hz : ((h-1 : ℕ) : ℤ)+1 = (h : ℤ) := by exact_mod_cast hs
  cases tag <;> by_cases hm : m = 0 <;>
    simp_all [InternalStep.check, unitState, unitBlocks, removalRight, removalChild,
      MixedState.projections, MixedState.validBudget, localProjection_unit hq hh,
      localProjection_unit_cone hq (show 3 ≤ h-1 by omega),
      blocksValid, LocalBlock.valid, removalProjection, replayCapacity_eq,
      HyperplaneBudgets.leftBudget, tangentSize, Nat.pos_of_ne_zero]

theorem rootEnhancedProjection {q h : ℕ} (hq : 5 ≤ q) (hh : 5 ≤ h) :
    ∃ P, localProjection q (h-1) .enhanced false .unit = some P ∧ P.nominal = 3*h+1 := by
  have hs : h-1+1 = h := by omega
  by_cases hq' : 6 ≤ q
  · exact ⟨removalProjection q (h-1) .enhanced, localProjection_unit hq' (by omega) _ _, by
      simp [removalProjection, hs]⟩
  · refine ⟨⟨3*h+1,3*(h-1),4,true⟩, ?_, rfl⟩
    simp [localProjection, LocalBlock.shape, LocalBlock.valid, LocalBlock.small,
      show 8 ≤ q+(h-1) by omega, show 4 ≤ h-1 by omega, hq, hq', hs]

theorem rootTangentProjection {q h : ℕ} (hq : 5 ≤ q) (hh : 5 ≤ h) :
    localProjection h (q-1) .tangent true .unit = some (removalProjection h (q-1) .tangent) := by
  simp [localProjection, LocalBlock.shape, LocalBlock.valid, removalProjection, hh,
    show 8 ≤ h+(q-1) by omega, show 4 ≤ q-1 by omega,
    show 1 ≤ 3*tangentSize (h-1) (q-1) by unfold tangentSize; omega]

set_option maxHeartbeats 1400000 in
/-- Scalar constructor for the actual root checker, including the legal
degree-five root boundary. Neither orientation needs a modified checker. -/
theorem check_root_units {key : RootKey} {swap : Bool} {a b m : ℕ} {el er : ℤ}
    (hw : key.wellFormed = true)
    (hq : 5 ≤ (RootStep.mk swap a b (unitBlocks m) el er).orientedDegree key)
    (hh : 5 ≤ (RootStep.mk swap a b (unitBlocks m) el er).orientedHeight key)
    (horder : a+b = key.order) (hj : 3*m ≤ b)
    (hcompat : Compatible ((key.nominal : ℤ)-capacity key.degree key.height) el er)
    (hleft : let q := (RootStep.mk swap a b (unitBlocks m) el er).orientedDegree key
      let h := (RootStep.mk swap a b (unitBlocks m) el er).orientedHeight key
      (a : ℤ)*((q : ℤ)*((h : ℤ)-1)+1)+b*(h : ℤ)+m =
        (capacity q (h-1) : ℤ)+el)
    (hright : let q := (RootStep.mk swap a b (unitBlocks m) el er).orientedDegree key
      let h := (RootStep.mk swap a b (unitBlocks m) el er).orientedHeight key
      (b : ℤ)*(((q : ℤ)-1)*h+1)+a*(q : ℤ)-m =
        (capacity (q-1) h : ℤ)+er) :
    let step := RootStep.mk swap a b (unitBlocks m) el er
    let q := step.orientedDegree key
    let h := step.orientedHeight key
    step.check key = some (unitState q (h-1) a (b-3*m) m .enhanced false el,
      unitState h (q-1) (b-3*m) a m .tangent true er) := by
  dsimp only [RootStep.orientedDegree, RootStep.orientedHeight] at *
  generalize heq : (if swap then key.height else key.degree) = q at *
  generalize heh : (if swap then key.degree else key.height) = h at *
  have hh' : h-1+1=h := by omega
  have hq' : q-1+1=q := by omega
  have hqn : ((q-1 : ℕ) : ℤ) = (q : ℤ)-1 := by omega
  have hhn : ((h-1 : ℕ) : ℤ) = (h : ℤ)-1 := by omega
  have hn : 1 ≤ 3*tangentSize h (q-1) := by unfold tangentSize; omega
  have hcast : ((b-3*m : ℕ) : ℤ) = (b : ℤ)-3*m := by
    rw [Nat.cast_sub hj]
    push_cast
    rfl
  obtain ⟨P,hP,hPn⟩ := rootEnhancedProjection hq hh
  have hR := rootTangentProjection hq hh
  have hLv : ((a*tangentSize q (h-1)+(b-3*m)*h+m*P.nominal : ℕ) : ℤ) =
      (capacity q (h-1) : ℤ)+el := by
    rw [hPn]
    unfold tangentSize
    push_cast
    rw [hcast,hhn]
    linear_combination hleft
  have hRv : (((b-3*m)*tangentSize h (q-1)+a*q+
      m*(removalProjection h (q-1) .tangent).nominal : ℕ) : ℤ) = (capacity (q-1) h : ℤ)+er := by
    simp only [removalProjection]
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hn,
      hcast, Nat.cast_mul]
    unfold tangentSize
    push_cast
    rw [hqn]
    linear_combination hright
  have hsym : capacity (q-1) h = capacity h (q-1) := by
    simp only [← replayCapacity_eq, replayCapacity, Nat.add_comm (q-1) h, min_comm (q-1) h]
  unfold RootStep.check
  dsimp only
  rw [heq, heh]
  by_cases hm : m = 0 <;>
    simp_all [unitState,unitBlocks,blocksValid,LocalBlock.shape,LocalBlock.valid,
      MixedState.projections,MixedState.validBudget,replayCapacity_eq,Nat.pos_of_ne_zero,
      show 2 ≤ q-1 by omega, show 2 ≤ h-1 by omega, show 2 ≤ q by omega,
      show 2 ≤ h by omega, mul_comm m 3, show 4 < q by omega, show 4 < h by omega]

end

end BDD.GeneralDegree.UnitTransfer
