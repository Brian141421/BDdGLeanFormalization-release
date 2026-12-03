module

public import BDdGLeanFormalization.GeneralDegree.Multiway.InternalSoundness
public import BDdGLeanFormalization.GeneralDegree.FixedRectangular.Soundness
import Mathlib.Tactic

/-! Semantic replay from the existing ordinary or fixed grouped terminals. -/

namespace BDD.GeneralDegree

open FixedRectangular Multiway

@[expose] public section

/-- All internal labels are supported. Leaves are either ordinary or
covered by the existing fixed grouped terminal theorem. -/
def MixedPath.correlatedRectClosed : MixedPath → Bool
  | .split s _ next => s.correlatedSupported && next.correlatedRectClosed
  | .terminal s (.groupedSquare a) =>
    s.blocks.all (fun x => x.block.fixed) &&
      (.terminal s (.groupedSquare a) : MixedPath).fixedRectClosed
  | .terminal s .cone | .terminal s .square | .terminal s (.paired ..) | .terminal s .funnel4 =>
    s.blocks.isEmpty
  | .rankInput _ => false

private theorem terminal_budget {s : MixedState} {t : Terminal}
    (hb : s.blocks = []) (hp : t.check s = true) : s.validBudget [] = true := by
  have he : s.projections = some [] := by simp [MixedState.projections,hb]
  unfold Terminal.check at hp
  simp only [he,pure,Id.run] at hp
  split at hp
  · contradiction
  · rename_i h
    exact (show s.validBudget [] = true ∧ s.offset = 0 by simpa using h).1

/-- Checked correlated replay to a proved endpoint. The input registry
is used by the existing ordinary terminal rules. -/
theorem MixedPath.sound_correlated_rectangular_closed {K : Type*} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) {path : MixedPath}
    (hs : path.correlatedRectClosed = true) (hv : path.check [] = true) :
    CorrelatedAchieves K path.state := by
  induction path with
  | terminal s t =>
    cases t with
    | groupedSquare a =>
      obtain ⟨hfix, hscope⟩ := Bool.and_eq_true_iff.mp hs
      exact (correlatedAchieves_iff_fixed K hfix).mpr
        (MixedPath.sound_fixed_rectangular_closed hc hscope hv)
    | cone | square | paired | funnel4 =>
      have hb := List.isEmpty_iff.mp hs
      have hfix : s.blocks.all (fun x => x.block.fixed) = true := by rw [hb]; rfl
      apply (correlatedAchieves_iff_fixed K hfix).mpr
      apply (fixedAchieves_iff_ordinary K hb (terminal_budget hb hv)).mpr
      exact MixedPath.sound_ordinary_funnel_closed hc (by exact hs) hv
  | rankInput s => simp [MixedPath.correlatedRectClosed] at hs
  | split s step next ih =>
    obtain ⟨hparent,hnext⟩ := Bool.and_eq_true_iff.mp hs
    cases he : step.check s with
    | none => simp [MixedPath.check,he] at hv
    | some pair =>
      obtain ⟨left,right⟩ := pair
      simp only [MixedPath.check,he,Bool.and_eq_true,decide_eq_true_eq] at hv
      exact InternalStep.sound_correlated_rectangular hparent he (hv.1 ▸ ih hnext hv.2)

end
end BDD.GeneralDegree
