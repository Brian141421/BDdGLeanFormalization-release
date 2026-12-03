module

public import BDdGLeanFormalization.GeneralDegree.OrdinaryClosedReplay
public import BDdGLeanFormalization.GeneralDegree.HistoricalPilots12
import Mathlib.Tactic

/-! # Three ordinary specialization trees and their all-order profiles -/

namespace BDD.GeneralDegree

@[expose] public section

/-- Record 1477 of `certificates/cert_4_11_259_0.jsonl.gz` in the reduced finite remainder. -/
def pilot_9_12_2697 : RootRecord :=
  ⟨⟨9,12,2697⟩, ⟨false,1541,1156,[],12,31⟩,
    .split ⟨9,11,1541,1156,[],.enhanced,false,12⟩ ⟨792,1097,0⟩
      (.split ⟨9,10,792,1846,[],.cone,false,0⟩ ⟨335,1658,0⟩
        (.split ⟨9,9,335,2115,[],.cone,false,0⟩ ⟨82,1783,0⟩
          (.terminal ⟨9,8,82,2036,[],.cone,false,0⟩ (.paired 1348 0 688)))),
    .split ⟨12,8,1156,1541,[],.tangent,true,31⟩ ⟨396,1331,0⟩
      (.split ⟨12,7,396,2091,[],.cone,true,0⟩ ⟨70,1596,0⟩
        (.terminal ⟨12,6,70,1922,[],.cone,true,0⟩ (.paired 961 2 957)))⟩

set_option maxRecDepth 16000 in
theorem checked_pilot_9_12_2697 : pilot_9_12_2697.check pilot_9_12_2697.key [] = true := by
  norm_num [pilot_9_12_2697, RootRecord.check, MixedPath.check, RootStep.check,
    RootKey.wellFormed, RootKey.nominal, InternalStep.check, MixedState.projections,
    MixedState.validBudget, blocksValid, Compatible, HyperplaneBudgets.leftBudget,
    RightSystem.rect, RightSystem.nominal, prefixMargins, Terminal.check,
    replayCapacity, tangentSize, Nat.fast_choose, Nat.descFactorial, Nat.factorial, min_def]; decide +kernel

theorem ordinary_checked_pilot_9_12_2696 :
    pilot_9_12_2696.ordinaryClosedCheck ⟨9,12,2696⟩ = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, checked_pilot_9_12_2696⟩

theorem ordinary_checked_pilot_9_12_2697 :
    pilot_9_12_2697.ordinaryClosedCheck ⟨9,12,2697⟩ = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, checked_pilot_9_12_2697⟩

theorem ordinary_checked_pilot_11_12_10166 :
    pilot_11_12_10166.ordinaryClosedCheck ⟨11,12,10166⟩ = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, checked_pilot_11_12_10166⟩

variable (K : Type*) [Field K] [CharZero K]

theorem achieves_pilot_9_12_2696 (hc : BDD.Computations.ComputeOK) : AchievesRoot K ⟨9,12,2696⟩ :=
  RootRecord.sound_ordinary_closed K hc ordinary_checked_pilot_9_12_2696

theorem achieves_pilot_9_12_2697 (hc : BDD.Computations.ComputeOK) : AchievesRoot K ⟨9,12,2697⟩ :=
  RootRecord.sound_ordinary_closed K hc ordinary_checked_pilot_9_12_2697

theorem achieves_pilot_11_12_10166 (hc : BDD.Computations.ComputeOK) : AchievesRoot K ⟨11,12,10166⟩ :=
  RootRecord.sound_ordinary_closed K hc ordinary_checked_pilot_11_12_10166

theorem gr9_21_rank_profile (hc : BDD.Computations.ComputeOK) (r : ℕ) :
    fullGenericRank K 8 21 r = min (109*r) 293930 := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hcap : capacity 9 12 = 293930 := by
    rw [← replayCapacity_eq]
    decide +kernel
  have hlo : floorOrder 9 12 = 2696 := by rw [floorOrder,hcap]; decide
  have hhi : ceilOrder 9 12 = 2697 := by rw [ceilOrder,hcap]; decide
  have he := ordinary_profile_of_checkpoints (K := K) (k := 9) (d := 12) (by decide)
    (hlo.symm ▸ achieves_pilot_9_12_2696 K hc) (hhi.symm ▸ achieves_pilot_9_12_2697 K hc) r
  rw [hcap,Nat.mul_comm r] at he
  exact he

theorem gr11_23_rank_profile (hc : BDD.Computations.ComputeOK) (r : ℕ) :
    fullGenericRank K 10 23 r = min (133*r) 1352078 := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hcap : capacity 11 12 = 1352078 := by
    rw [← replayCapacity_eq]
    decide +kernel
  have hlo : floorOrder 11 12 = 10166 := by rw [floorOrder,hcap]; decide
  have hhi : ceilOrder 11 12 = 10166 := by rw [ceilOrder,hcap]; decide
  have he := ordinary_profile_of_checkpoints (K := K) (k := 11) (d := 12) (by decide)
    (hlo.symm ▸ achieves_pilot_11_12_10166 K hc) (hhi.symm ▸ achieves_pilot_11_12_10166 K hc) r
  rw [hcap,Nat.mul_comm r] at he
  exact he

end
end BDD.GeneralDegree
