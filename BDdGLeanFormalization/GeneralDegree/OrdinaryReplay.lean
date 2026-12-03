module

public import BDdGLeanFormalization.GeneralDegree.OrdinarySplit
public import BDdGLeanFormalization.GeneralDegree.ReplayTransitions
import Mathlib.Tactic

/-! # Geometric meaning of an arithmetic-checked ordinary internal step -/

open Module exteriorPower

namespace BDD.GeneralDegree

@[expose] public section

/-- Each summand supplies independent parameters for one kind of frame. -/
abbrev OrdinaryIndices (s : MixedState) (step : InternalStep) :=
  Fin step.insideTangents ⊕ Fin (s.tangents-step.insideTangents) ⊕
    Fin step.insideCones ⊕ Fin (s.cones-step.insideCones)

def ordinaryTag (s : MixedState) (step : InternalStep) : OrdinaryIndices s step → OrdinaryBlock
  | .inl _ => .insideTangent
  | .inr (.inl _) => .outsideTangent
  | .inr (.inr (.inl _)) => .insideCone
  | .inr (.inr (.inr _)) => .outsideCone

variable {K H ι : Type*} [Field K] [Infinite K] [AddCommGroup H] [Module K H]
  [FiniteDimensional K H] [Fintype ι] [LinearOrder ι]

/-- For an ordinary checked split, the two concrete child witnesses imply the
parent's target. The witnesses can come from different tuples. The arithmetic
check supplies the signed compatibility and conserves the nominal budget. -/
theorem InternalStep.ordinary_rank_of_check (b : Basis ι K H)
    {s child : MixedState} {step : InternalStep} {right : RightSystem} {k : ℕ}
    (hdeg : s.degree = k+2) (hcard : Fintype.card ι = s.degree+s.height-1)
    (hb : s.blocks = []) (checked : step.check s = some (child,right))
    (hL : ∃ f : ∀ i : OrdinaryIndices s step, Fin ((ordinaryTag s step i).length k) → H,
      min (capacity s.degree (s.height-1))
        (HyperplaneBudgets.leftBudget s.degree s.height s.tangents
          step.insideTangents step.insideCones) ≤ finrank K ↥(⨆ i,
        OrdinaryBlock.left k (ordinaryFrameSpan (K := K) k (ordinaryTag s step) f i)))
    (hR : ∃ f : ∀ i : OrdinaryIndices s step, Fin ((ordinaryTag s step i).length k) → H,
      min right.ambient right.nominal ≤ finrank K ↥(⨆ i,
        (ordinaryTag s step i).right k (ordinaryFrameSpan (K := K) k (ordinaryTag s step) f i))) :
    ∃ f : ∀ i : OrdinaryIndices s step, Fin ((ordinaryTag s step i).length k) → H,
      (∀ i, LinearIndependent K (f i)) ∧
      min (capacity s.degree s.height)
        (s.tangents*tangentSize s.degree s.height+s.cones*(s.height+1)) ≤
          finrank K ↥(⨆ i, (ordinaryTag s step i).parent k
            (ordinaryFrameSpan (K := K) k (ordinaryTag s step) f i)) := by
  let q := s.degree
  let h := s.height
  let l := capacity q (h-1)
  let r := capacity (q-1) h
  let pL := HyperplaneBudgets.leftBudget q h s.tangents step.insideTangents step.insideCones
  let pR := HyperplaneBudgets.rightBudget q h s.tangents s.cones step.insideTangents step.insideCones
  obtain ⟨ha, hc, hoff, hLoff, hRN, hRA, hrect, hparent⟩ :=
    InternalStep.check_ordinary_budget hb checked
  have hq : 1 ≤ q := by dsimp [q]; omega
  have hh : 1 ≤ h := (Nat.zero_le _).trans_lt (InternalStep.check_dimensions checked).2.2
  have hbSum : pL+pR = s.tangents*tangentSize q h+s.cones*(h+1) :=
    HyperplaneBudgets.budget_sum _ _ _ _ _ _ hq hh ha hc
  have hcSum : l+r = capacity q h := by
    unfold l r capacity
    rw [show q+(h-1) = q+h-1 by omega, show q-1+h = q+h-1 by omega]
    exact HyperplaneBudgets.capacity_sum q h hq
  have hRoff := RightSystem.rect_budget hrect
  change (pL : ℤ) = (l : ℤ) + step.leftOffset at hLoff
  change pR = right.nominal at hRN
  change right.ambient = r at hRA
  rw [← hRN, hRA] at hRoff hR
  have hP : (pL : ℤ)+pR-l-r = s.offset := by
    rw [← Int.natCast_add, hbSum]
    change ((s.tangents*tangentSize q h+s.cones*(h+1) : ℕ) : ℤ) =
      (capacity q h : ℤ)+s.offset at hparent
    rw [hparent, ← hcSum, Nat.cast_add]
    ring
  have hbudget : Compatible ((pL : ℤ)+pR-l-r) ((pL : ℤ)-l) ((pR : ℤ)-r) := by
    rwa [hP, show (pL : ℤ)-l = step.leftOffset by omega,
      show (pR : ℤ)-r = right.offset by omega]
  have havail (i : OrdinaryIndices s step) :
      (ordinaryTag s step i).length k ≤ Fintype.card ι := by
    have hi : (ordinaryTag s step i).length k ≤ k+2 := by
      cases ordinaryTag s step i <;> simp [OrdinaryBlock.length]
    dsimp [h] at hh
    omega
  obtain ⟨f, hf, rank⟩ := ordinary_split_signed b k (ordinaryTag s step)
    havail hbudget hL hR
  exact ⟨f, hf, by rwa [hcSum, hbSum] at rank⟩

end

end BDD.GeneralDegree
