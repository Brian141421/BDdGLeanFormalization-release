module

public import BDdGLeanFormalization.GeneralDegree.FunnelReplay
public import BDdGLeanFormalization.GeneralDegree.HistoricalSquare14
public import BDdGLeanFormalization.GeneralDegree.HistoricalPilot
import Mathlib.Tactic

/-! # Historical funnel trees and the Gr(4,380) rank profile -/

namespace BDD.GeneralDegree

@[expose] public section

/-- Record 135 of the main archive's `certificates/k4_260_4999.jsonl.gz`. -/
def pilot376Ceil : RootRecord :=
  ⟨⟨4,376,568210⟩, ⟨false,562228,5982,[],334,961⟩,
    .split ⟨4,375,562228,5982,[],.enhanced,false,334⟩ ⟨556375,5692,0⟩
      (.terminal ⟨4,374,556375,11545,[],.cone,false,0⟩ .funnel4),
    .split ⟨376,3,5982,562228,[],.tangent,true,961⟩ ⟨0,17769,0⟩
      (.terminal ⟨376,2,0,23751,[],.cone,true,0⟩ .cone)⟩

set_option maxHeartbeats 800000 in
set_option maxRecDepth 20000 in
theorem checked_pilot376Ceil : pilot376Ceil.check ⟨4,376,568210⟩ [] = true := by
  norm_num [pilot376Ceil, RootRecord.check, MixedPath.check, RootStep.check,
    RootKey.wellFormed, RootKey.nominal, InternalStep.check, MixedState.projections,
    MixedState.validBudget, blocksValid, Compatible, HyperplaneBudgets.leftBudget,
    RightSystem.rect, RightSystem.nominal, prefixMargins, Terminal.check,
    replayCapacity, tangentSize, Nat.fast_choose, Nat.descFactorial, Nat.factorial, min_def]; decide +kernel

theorem funnel_checked_pilot376 : pilot376.ordinaryFunnelClosedCheck ⟨4,376,568209⟩ = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel,checked_pilot376⟩

theorem funnel_checked_pilot376Ceil : pilot376Ceil.ordinaryFunnelClosedCheck ⟨4,376,568210⟩ = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel,checked_pilot376Ceil⟩

theorem funnel_checked_record378 :
    HistoricalSquare.record378.ordinaryFunnelClosedCheck ⟨4,378,577247⟩ = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel,HistoricalSquare.record378_checked⟩

variable (K : Type*) [Field K] [CharZero K]

theorem achieves_pilot376 (hc : BDD.Computations.ComputeOK) : AchievesRoot K ⟨4,376,568209⟩ :=
  RootRecord.sound_ordinary_funnel_closed K hc funnel_checked_pilot376

theorem achieves_pilot376Ceil (hc : BDD.Computations.ComputeOK) : AchievesRoot K ⟨4,376,568210⟩ :=
  RootRecord.sound_ordinary_funnel_closed K hc funnel_checked_pilot376Ceil

theorem achieves_record378 (hc : BDD.Computations.ComputeOK) : AchievesRoot K ⟨4,378,577247⟩ :=
  RootRecord.sound_ordinary_funnel_closed K hc funnel_checked_record378

theorem gr4_380_rank_profile (hc : BDD.Computations.ComputeOK) (r : ℕ) :
    fullGenericRank K 3 380 r = min (1505*r) 855154755 := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hcap : capacity 4 376 = 855154755 := by rw [← replayCapacity_eq]; decide +kernel
  have hlo : floorOrder 4 376 = 568209 := by rw [floorOrder,hcap]; decide
  have hhi : ceilOrder 4 376 = 568210 := by rw [ceilOrder,hcap]; decide
  have hr := ordinary_profile_of_checkpoints (K := K) (k := 4) (d := 376) (by decide)
    (hlo.symm ▸ achieves_pilot376 K hc) (hhi.symm ▸ achieves_pilot376Ceil K hc) r
  rw [hcap,Nat.mul_comm r] at hr
  exact hr

end
end BDD.GeneralDegree
