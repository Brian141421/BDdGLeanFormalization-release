module

public import BDdGLeanFormalization.GeneralDegree.DegreeFive.ConeSoundness
public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Support
public import BDdGLeanFormalization.GeneralDegree.OrdinaryClosedReplay
public import BDdGLeanFormalization.GeneralDegree.UnitRootSoundness
import Mathlib.Tactic

/-! # Semantic replay for the degree-five bridge -/

namespace BDD.GeneralDegree
open UnitTransfer

@[expose] public section

private theorem terminal_valid_of_empty {s : MixedState} {t : Terminal}
    (hb : s.blocks = []) (hv : t.check s = true) : s.validBudget [] = true := by
  have hp : s.projections = some [] := by simp [MixedState.projections,hb]
  cases hg : s.validBudget [] <;> cases t <;>
    simp_all [Terminal.check,pure,Id.run]

theorem MixedPath.sound_degreeFive_supported {K : Type*} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) {p : MixedPath}
    (hs : p.degreeFiveSupported = true) (hv : p.check [] = true) :
    UnitAchieves K p.state := by
  induction p with
  | terminal s t =>
    have hs' : (MixedPath.terminal s t).ordinaryClosed = true := by
      cases t <;> exact hs
    have hb : s.blocks = [] := by
      cases t <;> simp_all [MixedPath.ordinaryClosed,List.isEmpty_iff]
    have hv' : Terminal.check s t = true := hv
    exact (unitAchieves_iff_ordinary K hb (terminal_valid_of_empty hb hv')).mpr
      (MixedPath.sound_ordinary_closed hc hs' hv)
  | rankInput s => simp [MixedPath.degreeFiveSupported] at hs
  | split s step next ih =>
    simp only [MixedPath.degreeFiveSupported,Bool.and_eq_true,decide_eq_true_eq] at hs
    obtain ⟨⟨hu,hr⟩,hn⟩ := hs
    have hu' : UnitOnly s := unitOnlyB_sound hu
    cases he : step.check s with
    | none => simp [MixedPath.check,he] at hv
    | some pair =>
      obtain ⟨left,right⟩ := pair
      simp only [MixedPath.check,he,Bool.and_eq_true,decide_eq_true_eq] at hv
      have w : UnitAchieves K left := hv.1 ▸ ih hn hv.2
      change UnitAchieves K s
      rcases hr with ⟨hq,hd,⟨ht,hh⟩ | ⟨ht,hh⟩⟩ | ⟨hq,hh | ⟨ht,hh⟩⟩
      · exact InternalStep.sound_unit_five_enhanced hq hh ht hd hu' he w
      · exact InternalStep.sound_unit_five_cone hq hh ht hd hu' he w
      · exact InternalStep.sound_unit hq hh hu' he w
      · exact InternalStep.sound_unit_cone hq hh ht hu' he w

theorem RootRecord.sound_degreeFive_supported {K : Type*} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) {z : RootRecord} (hz : z.degreeFiveChecked = true) :
    AchievesRoot K z.key := by
  simp only [RootRecord.degreeFiveChecked,RootRecord.degreeFiveSupported,
    Bool.and_eq_true,decide_eq_true_eq] at hz
  obtain ⟨⟨⟨⟨⟨hd,hh,hs⟩,hb⟩,hl⟩,hr⟩,hv⟩ := hz
  cases he : z.split.check z.key with
  | none => simp [RootRecord.check,he] at hv
  | some pair =>
    obtain ⟨left,right⟩ := pair
    simp only [RootRecord.check,he,Bool.and_eq_true,decide_eq_true_eq] at hv
    obtain ⟨_,⟨⟨hstates,hleft⟩,hright⟩⟩ := hv
    obtain ⟨m,hm⟩ := unitOnlyB_sound hb
    exact RootStep.sound_unit (by simp [RootStep.orientedDegree,hs,hd])
      (by simpa [RootStep.orientedHeight,hs] using hh) hm he
      (hstates.1 ▸ MixedPath.sound_degreeFive_supported hc hl hleft)
      (hstates.2 ▸ MixedPath.sound_degreeFive_supported hc hr hright)

end
end BDD.GeneralDegree
