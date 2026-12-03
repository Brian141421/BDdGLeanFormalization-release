module

public import BDdGLeanFormalization.GeneralDegree.FixedRectangular.InternalSoundness
public import BDdGLeanFormalization.GeneralDegree.FixedRectangular.GroupedTerminal
public import BDdGLeanFormalization.GeneralDegree.FixedRectangular.RootSoundness
public import BDdGLeanFormalization.GeneralDegree.FunnelReplay
import Mathlib.Tactic

/-! Actual fixed rectangular replay with terminal witnesses. -/

namespace BDD.GeneralDegree

open FixedRectangular

@[expose] public section

private theorem Terminal.valid_empty {s : MixedState} {t : Terminal}
    (hb : s.blocks = []) (hp : t.check s = true) : s.validBudget [] = true := by
  have he : s.projections = some [] := by simp [MixedState.projections,hb]
  unfold Terminal.check at hp
  simp only [he, pure, Id.run] at hp
  split at hp
  · contradiction
  · rename_i h
    have hh : s.validBudget [] = true ∧ s.offset = 0 := by simpa using h
    exact hh.1

/-- Semantic replay of every accepted path in the original fixed scope. -/
theorem MixedPath.sound_fixed_rectangular_closed {K : Type*} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) {path : MixedPath}
    (hs : path.fixedRectClosed = true) (hv : path.check [] = true) :
    FixedAchieves K path.state := by
  induction path with
  | terminal s t =>
    cases t with
    | groupedSquare a =>
      simp only [MixedPath.fixedRectClosed,Bool.and_eq_true] at hs
      exact Terminal.groupedSquare_fixed_achieves hs.1.1.1 hs.2 hv
    | cone | square | paired | funnel4 =>
      have hb := List.isEmpty_iff.mp hs
      exact (fixedAchieves_iff_ordinary K hb (Terminal.valid_empty hb hv)).mpr
        (MixedPath.sound_ordinary_funnel_closed hc (by exact hs) hv)
  | rankInput s => simp [MixedPath.fixedRectClosed] at hs
  | split s step next ih =>
    simp only [MixedPath.fixedRectClosed,Bool.and_eq_true] at hs
    cases he : step.check s with
    | none => simp [MixedPath.check,he] at hv
    | some pair =>
      obtain ⟨left,right⟩ := pair
      simp only [MixedPath.check,he,Bool.and_eq_true,decide_eq_true_eq] at hv
      exact InternalStep.sound_fixed_rectangular hs.1 he (hv.1 ▸ ih hs.2 hv.2)

/-- An original accepted fixed rectangular root record certifies its actual generic rank. -/
theorem RootRecord.sound_fixed_rectangular (K : Type*) [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) {z : RootRecord} {key : RootKey}
    (hz : z.fixedRectClosedCheck key = true) : AchievesRoot K key := by
  simp only [RootRecord.fixedRectClosedCheck,Bool.and_eq_true] at hz
  obtain ⟨⟨⟨hb,hl⟩,hr⟩,hv⟩ := hz
  cases he : z.split.check z.key with
  | none => simp [RootRecord.check,he] at hv
  | some pair =>
    obtain ⟨left,right⟩ := pair
    simp only [RootRecord.check,he,Bool.and_eq_true,decide_eq_true_eq] at hv
    obtain ⟨hk,⟨⟨hstates,hleft⟩,hright⟩⟩ := hv
    subst key
    exact RootStep.sound_fixed_rectangular hb he
      (hstates.1 ▸ MixedPath.sound_fixed_rectangular_closed hc hl hleft)
      (hstates.2 ▸ MixedPath.sound_fixed_rectangular_closed hc hr hright)

end
end BDD.GeneralDegree
