module

public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Checks
import Mathlib.Tactic

/-! # The restricted structural fragment used by the degree-five bridge -/

namespace BDD.GeneralDegree

@[expose] public section

def unitOnlyB : List BlockMultiplicity → Bool
  | [] => true
  | [⟨.unit,m⟩] => decide (0 < m)
  | _ => false

theorem unitOnlyB_sound {bs : List BlockMultiplicity} (h : unitOnlyB bs = true) :
    ∃ m, bs = UnitTransfer.unitBlocks m := by
  cases bs with
  | nil => exact ⟨0,rfl⟩
  | cons b bs =>
    cases bs with
    | cons c cs => simp [unitOnlyB] at h
    | nil =>
      obtain ⟨bl,m⟩ := b
      cases bl <;> simp [unitOnlyB] at h
      exact ⟨m,by simp [UnitTransfer.unitBlocks,show m ≠ 0 by omega]⟩

def DegreeFiveSplitSupported (s : MixedState) : Prop :=
  (s.degree = 5 ∧ s.dual = false ∧
    (s.tag = .enhanced ∧ 4 ≤ s.height ∨ s.tag = .cone ∧ 3 ≤ s.height)) ∨
  (6 ≤ s.degree ∧ (4 ≤ s.height ∨ s.tag = .cone ∧ 3 ≤ s.height))

instance (s : MixedState) : Decidable (DegreeFiveSplitSupported s) :=
  inferInstanceAs (Decidable (_ ∨ _))

def MixedPath.degreeFiveSupported : MixedPath → Bool
  | .terminal s .cone | .terminal s .square | .terminal s (.paired ..) => s.blocks.isEmpty
  | .split s _ next => unitOnlyB s.blocks && decide (DegreeFiveSplitSupported s) && next.degreeFiveSupported
  | _ => false

def RootRecord.degreeFiveSupported (z : RootRecord) : Bool :=
  decide (z.key.degree = 5 ∧ 5 ≤ z.key.height ∧ z.split.swap = false) &&
    unitOnlyB z.split.blocks && z.left.degreeFiveSupported && z.right.degreeFiveSupported

def RootRecord.degreeFiveChecked (z : RootRecord) : Bool :=
  z.degreeFiveSupported && z.check z.key []

end
end BDD.GeneralDegree
