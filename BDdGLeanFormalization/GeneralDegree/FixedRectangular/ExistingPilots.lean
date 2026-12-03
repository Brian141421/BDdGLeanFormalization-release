module

public import BDdGLeanFormalization.GeneralDegree.FixedRectangular.PilotData
public import BDdGLeanFormalization.GeneralDegree.FunnelReplay
public import BDdGLeanFormalization.GeneralDegree.UnitRootSoundness
public import BDdGLeanFormalization.GeneralDegree.UnitInternalSoundness
import all Mathlib.Data.List.Sort
import Mathlib.Tactic

/-! Historical roots reached through the existing ordinary or UNIT geometry. -/

namespace BDD.GeneralDegree.FixedRectangular.Pilots

@[expose] public section

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
private theorem exactRank {k d r : ℕ} (hk : 1 ≤ k) (hr : AchievesRoot K ⟨k,d,r⟩) :
    fullGenericRank K (k-1) (k+d) r = min (r*tangentSize k d) (capacity k d) := by
  have he : k-1+1 = k := Nat.sub_add_cancel hk
  have hh : k+d-(k-1+1) = d := by omega
  have hn : k-1+1 ≤ k+d := by omega
  apply le_antisymm
  · simpa [he, hh, capacity] using rank_profile_upper (K := K) hn r
  · change min (capacity k d) (r*tangentSize k d) ≤ _ at hr
    simpa only [min_comm] using hr

theorem root_4_412_745865_achieves (hc : BDD.Computations.ComputeOK) :
    AchievesRoot K ⟨4,412,745865⟩ :=
  RootRecord.sound_ordinary_funnel_closed K hc (z := root_4_412_745865) (by decide +kernel)

theorem root_4_412_745865_rank (hc : BDD.Computations.ComputeOK) :
    fullGenericRank K 3 416 745865 = 1229930520 := by
  rw [exactRank (by decide) (root_4_412_745865_achieves hc), ← replayCapacity_eq]
  decide +kernel

theorem root_4_433_864842_achieves (hc : BDD.Computations.ComputeOK) :
    AchievesRoot K ⟨4,433,864842⟩ :=
  RootRecord.sound_ordinary_funnel_closed K hc (z := root_4_433_864842) (by decide +kernel)

theorem root_4_433_864842_rank (hc : BDD.Computations.ComputeOK) :
    fullGenericRank K 3 437 864842 = 1498771186 := by
  rw [exactRank (by decide) (root_4_433_864842_achieves hc), ← replayCapacity_eq]
  decide +kernel

theorem root_4_651_2917165_achieves (hc : BDD.Computations.ComputeOK) :
    AchievesRoot K ⟨4,651,2917165⟩ :=
  RootRecord.sound_ordinary_funnel_closed K hc (z := root_4_651_2917165) (by decide +kernel)

theorem root_4_651_2917165_rank (hc : BDD.Computations.ComputeOK) :
    fullGenericRank K 3 655 2917165 = 7599212405 := by
  rw [exactRank (by decide) (root_4_651_2917165_achieves hc), ← replayCapacity_eq]
  decide +kernel

theorem root_10_16_32993_achieves (hc : BDD.Computations.ComputeOK) :
    AchievesRoot K ⟨10,16,32993⟩ :=
  RootRecord.sound_ordinary_funnel_closed K hc (z := root_10_16_32993) (by decide +kernel)

theorem root_10_16_32993_rank (hc : BDD.Computations.ComputeOK) :
    fullGenericRank K 9 26 32993 = 5311735 := by
  rw [exactRank (by decide) (root_10_16_32993_achieves hc), ← replayCapacity_eq]
  decide +kernel

theorem root_11_11_5782_achieves (hc : BDD.Computations.ComputeOK) :
    AchievesRoot K ⟨11,11,5782⟩ :=
  RootRecord.sound_ordinary_funnel_closed K hc (z := root_11_11_5782) (by decide +kernel)

theorem root_11_11_5782_rank (hc : BDD.Computations.ComputeOK) :
    fullGenericRank K 10 22 5782 = 705404 := by
  rw [exactRank (by decide) (root_11_11_5782_achieves hc), ← replayCapacity_eq]
  decide +kernel

theorem root_12_12_18650_achieves (hc : BDD.Computations.ComputeOK) :
    AchievesRoot K ⟨12,12,18650⟩ :=
  RootRecord.sound_ordinary_funnel_closed K hc (z := root_12_12_18650) (by decide +kernel)

theorem root_12_12_18650_rank (hc : BDD.Computations.ComputeOK) :
    fullGenericRank K 11 24 18650 = 2704156 := by
  rw [exactRank (by decide) (root_12_12_18650_achieves hc), ← replayCapacity_eq]
  decide +kernel

theorem root_13_14_109609_achieves (hc : BDD.Computations.ComputeOK) :
    AchievesRoot K ⟨13,14,109609⟩ :=
  RootRecord.sound_ordinary_funnel_closed K hc (z := root_13_14_109609) (by decide +kernel)

theorem root_13_14_109609_rank (hc : BDD.Computations.ComputeOK) :
    fullGenericRank K 12 27 109609 = 20058300 := by
  rw [exactRank (by decide) (root_13_14_109609_achieves hc), ← replayCapacity_eq]
  decide +kernel

theorem root_29_39_12147518832856376_achieves (hc : BDD.Computations.ComputeOK) :
    AchievesRoot K ⟨29,39,12147518832856376⟩ :=
  RootRecord.sound_ordinary_funnel_closed K hc (z := root_29_39_12147518832856376) (by decide +kernel)

theorem root_29_39_12147518832856376_rank (hc : BDD.Computations.ComputeOK) :
    fullGenericRank K 28 68 12147518832856376 = 13750991318793417632 := by
  rw [exactRank (by decide) (root_29_39_12147518832856376_achieves hc), ← replayCapacity_eq]
  decide +kernel

theorem root_32_68_65692467317029975911909_achieves (hc : BDD.Computations.ComputeOK) :
    AchievesRoot K ⟨32,68,65692467317029975911909⟩ :=
  RootRecord.sound_ordinary_funnel_closed K hc (z := root_32_68_65692467317029975911909) (by decide +kernel)

theorem root_32_68_65692467317029975911909_rank (hc : BDD.Computations.ComputeOK) :
    fullGenericRank K 31 100 65692467317029975911909 = 143012501349174257560225893 := by
  rw [exactRank (by decide) (root_32_68_65692467317029975911909_achieves hc), ← replayCapacity_eq]
  decide +kernel

open UnitTransfer

theorem root_29_39_12147518832856377_achieves (hc : BDD.Computations.ComputeOK) :
    AchievesRoot K ⟨29,39,12147518832856377⟩ := by
  let leftTail : MixedPath :=
        .split (⟨29, 37, 3871998208047841, 8275520624808237, [], .cone, false, (0)⟩) (⟨2041796022728039, 8275520624808223, (0)⟩) $
        .split (⟨29, 36, 2041796022728039, 10105722810128025, [], .cone, false, (0)⟩) (⟨970926139548450, 10105722810127983, (0)⟩) $
        .split (⟨29, 35, 970926139548450, 11176592693307572, [], .cone, false, (0)⟩) (⟨351204669943425, 11176592693307543, (0)⟩) $
        .terminal (⟨29, 34, 351204669943425, 11796314162912568, [], .cone, false, (0)⟩) (.paired 11704509694121660 0 91804468790908)
  have leftBase : UnitAchieves K leftTail.state :=
    (unitAchieves_iff_ordinary K rfl (by decide +kernel)).mpr
      (MixedPath.sound_ordinary_funnel_closed hc (by decide +kernel) (by decide +kernel))
  have left0 : UnitAchieves K (unitState 29 38 6966959330608804 5180559502247570 1 .enhanced false (0)) :=
    InternalStep.sound_unit (step := ⟨3871998208047841, 5180559502247274, (0)⟩)
      (right := removalRight 29 38 6966959330608804 5180559502247570 1 3871998208047841 5180559502247274 .enhanced (0)) (by decide) (by decide)
      ⟨1, rfl⟩ (by decide +kernel) leftBase
  let rightTail : MixedPath :=
        .split (⟨39, 26, 682807098574449, 11464711734281435, [], .cone, true, (0)⟩) (⟨89687451681286, 11464711734281093, (0)⟩) $
        .terminal (⟨39, 25, 89687451681286, 12057831381174256, [], .cone, true, (0)⟩) (.paired 6176540185060367 0 5881291196113889)
  have rightBase : UnitAchieves K rightTail.state :=
    (unitAchieves_iff_ordinary K rfl (by decide +kernel)).mpr
      (MixedPath.sound_ordinary_funnel_closed hc (by decide +kernel) (by decide +kernel))
  have right1 : UnitAchieves K (unitState 39 27 2057174197038212 10090344635818011 1 .cone true (0)) :=
    InternalStep.sound_unit (step := ⟨682807098574449, 10090344635817672, (0)⟩)
      (right := removalRight 39 27 2057174197038212 10090344635818011 1 682807098574449 10090344635817672 .cone (0)) (by decide) (by decide)
      ⟨1, rfl⟩ (by decide +kernel) rightBase
  have right0 : UnitAchieves K (unitState 39 28 5180559502247570 6966959330608804 1 .tangent true (844)) :=
    InternalStep.sound_unit (step := ⟨2057174197038212, 6966959330608653, (0)⟩)
      (right := removalRight 39 28 5180559502247570 6966959330608804 1 2057174197038212 6966959330608653 .tangent (844)) (by decide) (by decide)
      ⟨1, rfl⟩ (by decide +kernel) right1
  exact RootStep.sound_unit (m := 1) (step := root_29_39_12147518832856377.split)
    (by decide) (by decide) rfl (by decide +kernel) left0 right0

theorem root_29_39_12147518832856377_rank (hc : BDD.Computations.ComputeOK) :
    fullGenericRank K 28 68 12147518832856377 = 13750991318793417920 := by
  rw [exactRank (by decide) (root_29_39_12147518832856377_achieves hc), ← replayCapacity_eq]
  decide +kernel

theorem root_32_68_65692467317029975911910_achieves (hc : BDD.Computations.ComputeOK) :
    AchievesRoot K ⟨32,68,65692467317029975911910⟩ := by
  let leftTail : MixedPath :=
        .split (⟨68, 30, 6116256250001726915548, 59576211067028248996004, [], .cone, false, (0)⟩) (⟨1243440044155754731410, 59576211067028248995535, (0)⟩) $
        .terminal (⟨68, 29, 1243440044155754731410, 64449027272874221179673, [], .cone, false, (0)⟩) (.paired 43981075680643531046550 0 20467951592230690133123)
  have leftBase : UnitAchieves K leftTail.state :=
    (unitAchieves_iff_ordinary K rfl (by decide +kernel)).mpr
      (MixedPath.sound_ordinary_funnel_closed hc (by decide +kernel) (by decide +kernel))
  have left0 : UnitAchieves K (unitState 68 31 21021589541449592291811 44670877775580383620096 1 .enhanced false (0)) :=
    InternalStep.sound_unit (step := ⟨6116256250001726915548, 44670877775580383619741, (0)⟩)
      (right := removalRight 68 31 21021589541449592291811 44670877775580383620096 1 6116256250001726915548 44670877775580383619741 .enhanced (0)) (by decide) (by decide)
      ⟨1, rfl⟩ (by decide +kernel) leftBase
  let rightTail : MixedPath :=
        .split (⟨32, 65, 19845381555201817485123, 45847085761828158423254, [], .cone, true, (0)⟩) (⟨12818416026920220753985, 45847085761828158422572, (0)⟩) $
        .split (⟨32, 64, 12818416026920220753985, 52874051290109755153710, [], .cone, true, (0)⟩) (⟨7986096914347768807946, 52874051290109755152563, (0)⟩) $
        .split (⟨32, 63, 7986096914347768807946, 57706370402682207098602, [], .cone, true, (0)⟩) (⟨4678810392542174179452, 57706370402682207096804, (0)⟩) $
        .split (⟨32, 62, 4678810392542174179452, 61013656924487801725298, [], .cone, true, (0)⟩) (⟨2426301739671478730332, 61013656924487801725273, (0)⟩) $
        .split (⟨32, 61, 2426301739671478730332, 63266165577358497174393, [], .cone, true, (0)⟩) (⟨899825854297265918551, 63266165577358497173642, (0)⟩) $
        .terminal (⟨32, 60, 899825854297265918551, 64792641462732709985423, [], .cone, true, (0)⟩) (.paired 60849267573221681240658 30 3943373889511028744705)
  have rightBase : UnitAchieves K rightTail.state :=
    (unitAchieves_iff_ordinary K rfl (by decide +kernel)).mpr
      (MixedPath.sound_ordinary_funnel_closed hc (by decide +kernel) (by decide +kernel))
  have right1 : UnitAchieves K (unitState 32 66 30016249621111009134511 35676217695918966775661 1 .cone true (0)) :=
    InternalStep.sound_unit (step := ⟨19845381555201817485123, 35676217695918966773866, (0)⟩)
      (right := removalRight 32 66 30016249621111009134511 35676217695918966775661 1 19845381555201817485123 35676217695918966773866 .cone (0)) (by decide) (by decide)
      ⟨1, rfl⟩ (by decide +kernel) rightBase
  have right0 : UnitAchieves K (unitState 32 67 44670877775580383620096 21021589541449592291811 1 .tangent true (1295)) :=
    InternalStep.sound_unit (step := ⟨30016249621111009134511, 21021589541449592290076, (0)⟩)
      (right := removalRight 32 67 44670877775580383620096 21021589541449592291811 1 30016249621111009134511 21021589541449592290076 .tangent (1295)) (by decide) (by decide)
      ⟨1, rfl⟩ (by decide +kernel) right1
  exact RootStep.sound_unit (m := 1) (step := root_32_68_65692467317029975911910.split)
    (by decide) (by decide) rfl (by decide +kernel) left0 right0

theorem root_32_68_65692467317029975911910_rank (hc : BDD.Computations.ComputeOK) :
    fullGenericRank K 31 100 65692467317029975911910 = 143012501349174257560226775 := by
  rw [exactRank (by decide) (root_32_68_65692467317029975911910_achieves hc), ← replayCapacity_eq]
  decide +kernel

theorem gr29_68_profile (hc : BDD.Computations.ComputeOK) (r : ℕ) :
    fullGenericRank K 28 68 r = min (r*tangentSize 29 39) (capacity 29 39) := by
  have hlo : floorOrder 29 39 = 12147518832856376 := by rw [floorOrder, ← replayCapacity_eq]; decide +kernel
  have hhi : ceilOrder 29 39 = 12147518832856377 := by rw [ceilOrder, ← replayCapacity_eq]; decide +kernel
  apply ordinary_profile_of_checkpoints K (k := 29) (d := 39) (by decide)
  · simpa only [hlo] using root_29_39_12147518832856376_achieves (K := K) hc
  · simpa only [hhi] using root_29_39_12147518832856377_achieves (K := K) hc

theorem gr32_100_profile (hc : BDD.Computations.ComputeOK) (r : ℕ) :
    fullGenericRank K 31 100 r = min (r*tangentSize 32 68) (capacity 32 68) := by
  have hlo : floorOrder 32 68 = 65692467317029975911909 := by rw [floorOrder, ← replayCapacity_eq]; decide +kernel
  have hhi : ceilOrder 32 68 = 65692467317029975911910 := by rw [ceilOrder, ← replayCapacity_eq]; decide +kernel
  apply ordinary_profile_of_checkpoints K (k := 32) (d := 68) (by decide)
  · simpa only [hlo] using root_32_68_65692467317029975911909_achieves (K := K) hc
  · simpa only [hhi] using root_32_68_65692467317029975911910_achieves (K := K) hc

end
end BDD.GeneralDegree.FixedRectangular.Pilots
