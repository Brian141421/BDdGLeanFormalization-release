module

public import BDdGLeanFormalization.GeneralDegree.ReplayBatch
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.GroupedReplay
public import BDdGLeanFormalization.GeneralDegree.Multiway.RootSoundness

/-! # Exact rank chunks from strict historical replay -/

namespace BDD.GeneralDegree

open Multiway CubicAlternative

@[expose] public section

/-- Arithmetic and geometry-scope guard for the existing strict replay. -/
def RootRecord.checkCorrelatedClosed (z : RootRecord) : Bool :=
  z.check z.key [] && (z.left.correlatedFullRectClosed && z.right.correlatedFullRectClosed)

/-- The original root and path checks produce the exact child states; the
existing correlated theorems realize both children and glue the root. -/
theorem RootRecord.sound_correlated_closed {K : Type*} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) {z : RootRecord}
    (checked : z.checkCorrelatedClosed = true) : AchievesRoot K z.key := by
  obtain ⟨hroot,hscope⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hscope
  cases hs : z.split.check z.key with
  | none => simp [RootRecord.check,hs] at hroot
  | some children =>
    obtain ⟨l,r⟩ := children
    simp only [RootRecord.check,hs,Bool.and_eq_true,eq_self,true_and,
      decide_eq_true_eq] at hroot
    exact RootStep.sound_correlated (hroot.1.1.1 ▸ hroot.1.1.2 ▸ hs)
      (MixedPath.sound_correlated_full_rectangular_closed hc hl hroot.1.2)
      (MixedPath.sound_correlated_full_rectangular_closed hc hr hroot.2)

/-- The only keys in the resulting chunk are those on its checked records. -/
def strictRankChunk (K : Type*) [Field K] [CharZero K] (hc : BDD.Computations.ComputeOK)
    (records : List RootRecord) (checked : records.all RootRecord.checkCorrelatedClosed = true) :
    RankChunk (AchievesRoot K) where
  keys := records.map RootRecord.key
  sound := fun _ h => by
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
    exact RootRecord.sound_correlated_closed hc (List.all_eq_true.mp checked _ hz)

end
end BDD.GeneralDegree
