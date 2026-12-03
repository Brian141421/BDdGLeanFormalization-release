module

public import BDdGLeanFormalization.GeneralDegree.FixedRectangular.Soundness
public import BDdGLeanFormalization.GeneralDegree.FixedRectangular.ExistingPilots
import all Mathlib.Data.List.Sort
import Mathlib.Tactic

/-! The twenty historical fixed replay roots, nine new ranks and seven new profiles. -/
namespace BDD.GeneralDegree.FixedRectangular.Pilots

@[expose] public section

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
private theorem fixedExactRank {k d r : ℕ} (hk : 1 ≤ k) (hr : AchievesRoot K ⟨k,d,r⟩) :
    fullGenericRank K (k-1) (k+d) r = min (r*tangentSize k d) (capacity k d) := by
  have he : k-1+1 = k := Nat.sub_add_cancel hk
  have hh : k+d-(k-1+1) = d := by omega
  have hn : k-1+1 ≤ k+d := by omega
  apply le_antisymm
  · simpa [he, hh, capacity] using rank_profile_upper (K := K) hn r
  · change min (capacity k d) (r*tangentSize k d) ≤ _ at hr
    simpa only [min_comm] using hr

theorem root_4_412_745864_fixed_achieves (hc : BDD.Computations.ComputeOK) :
    AchievesRoot K ⟨4,412,745864⟩ :=
  RootRecord.sound_fixed_rectangular K hc (z := root_4_412_745864) (by decide +kernel)

theorem root_4_412_745864_rank (hc : BDD.Computations.ComputeOK) :
    fullGenericRank K 3 416 745864 = 1229929736 := by
  rw [fixedExactRank (by decide) (root_4_412_745864_fixed_achieves hc), ← replayCapacity_eq]
  decide +kernel

theorem root_4_412_745865_fixed_achieves (hc : BDD.Computations.ComputeOK) :
    AchievesRoot K ⟨4,412,745865⟩ :=
  RootRecord.sound_fixed_rectangular K hc (z := root_4_412_745865) (by decide +kernel)

theorem root_4_433_864842_fixed_achieves (hc : BDD.Computations.ComputeOK) :
    AchievesRoot K ⟨4,433,864842⟩ :=
  RootRecord.sound_fixed_rectangular K hc (z := root_4_433_864842) (by decide +kernel)

theorem root_4_433_864843_fixed_achieves (hc : BDD.Computations.ComputeOK) :
    AchievesRoot K ⟨4,433,864843⟩ :=
  RootRecord.sound_fixed_rectangular K hc (z := root_4_433_864843) (by decide +kernel)

theorem root_4_433_864843_rank (hc : BDD.Computations.ComputeOK) :
    fullGenericRank K 3 437 864843 = 1498772345 := by
  rw [fixedExactRank (by decide) (root_4_433_864843_fixed_achieves hc), ← replayCapacity_eq]
  decide +kernel

theorem root_4_651_2917164_fixed_achieves (hc : BDD.Computations.ComputeOK) :
    AchievesRoot K ⟨4,651,2917164⟩ :=
  RootRecord.sound_fixed_rectangular K hc (z := root_4_651_2917164) (by decide +kernel)

theorem root_4_651_2917164_rank (hc : BDD.Computations.ComputeOK) :
    fullGenericRank K 3 655 2917164 = 7599212220 := by
  rw [fixedExactRank (by decide) (root_4_651_2917164_fixed_achieves hc), ← replayCapacity_eq]
  decide +kernel

theorem root_4_651_2917165_fixed_achieves (hc : BDD.Computations.ComputeOK) :
    AchievesRoot K ⟨4,651,2917165⟩ :=
  RootRecord.sound_fixed_rectangular K hc (z := root_4_651_2917165) (by decide +kernel)

theorem root_10_16_32992_fixed_achieves (hc : BDD.Computations.ComputeOK) :
    AchievesRoot K ⟨10,16,32992⟩ :=
  RootRecord.sound_fixed_rectangular K hc (z := root_10_16_32992) (by decide +kernel)

theorem root_10_16_32992_rank (hc : BDD.Computations.ComputeOK) :
    fullGenericRank K 9 26 32992 = 5311712 := by
  rw [fixedExactRank (by decide) (root_10_16_32992_fixed_achieves hc), ← replayCapacity_eq]
  decide +kernel

theorem root_10_16_32993_fixed_achieves (hc : BDD.Computations.ComputeOK) :
    AchievesRoot K ⟨10,16,32993⟩ :=
  RootRecord.sound_fixed_rectangular K hc (z := root_10_16_32993) (by decide +kernel)

theorem root_11_11_5782_fixed_achieves (hc : BDD.Computations.ComputeOK) :
    AchievesRoot K ⟨11,11,5782⟩ :=
  RootRecord.sound_fixed_rectangular K hc (z := root_11_11_5782) (by decide +kernel)

theorem root_11_11_5783_fixed_achieves (hc : BDD.Computations.ComputeOK) :
    AchievesRoot K ⟨11,11,5783⟩ :=
  RootRecord.sound_fixed_rectangular K hc (z := root_11_11_5783) (by decide +kernel)

theorem root_11_11_5783_rank (hc : BDD.Computations.ComputeOK) :
    fullGenericRank K 10 22 5783 = 705432 := by
  rw [fixedExactRank (by decide) (root_11_11_5783_fixed_achieves hc), ← replayCapacity_eq]
  decide +kernel

theorem root_12_12_18649_fixed_achieves (hc : BDD.Computations.ComputeOK) :
    AchievesRoot K ⟨12,12,18649⟩ :=
  RootRecord.sound_fixed_rectangular K hc (z := root_12_12_18649) (by decide +kernel)

theorem root_12_12_18649_rank (hc : BDD.Computations.ComputeOK) :
    fullGenericRank K 11 24 18649 = 2704105 := by
  rw [fixedExactRank (by decide) (root_12_12_18649_fixed_achieves hc), ← replayCapacity_eq]
  decide +kernel

theorem root_12_12_18650_fixed_achieves (hc : BDD.Computations.ComputeOK) :
    AchievesRoot K ⟨12,12,18650⟩ :=
  RootRecord.sound_fixed_rectangular K hc (z := root_12_12_18650) (by decide +kernel)

theorem root_13_14_109608_fixed_achieves (hc : BDD.Computations.ComputeOK) :
    AchievesRoot K ⟨13,14,109608⟩ :=
  RootRecord.sound_fixed_rectangular K hc (z := root_13_14_109608) (by decide +kernel)

theorem root_13_14_109608_rank (hc : BDD.Computations.ComputeOK) :
    fullGenericRank K 12 27 109608 = 20058264 := by
  rw [fixedExactRank (by decide) (root_13_14_109608_fixed_achieves hc), ← replayCapacity_eq]
  decide +kernel

theorem root_13_14_109609_fixed_achieves (hc : BDD.Computations.ComputeOK) :
    AchievesRoot K ⟨13,14,109609⟩ :=
  RootRecord.sound_fixed_rectangular K hc (z := root_13_14_109609) (by decide +kernel)

theorem root_14_16_646323_fixed_achieves (hc : BDD.Computations.ComputeOK) :
    AchievesRoot K ⟨14,16,646323⟩ :=
  RootRecord.sound_fixed_rectangular K hc (z := root_14_16_646323) (by decide +kernel)

theorem root_14_16_646323_rank (hc : BDD.Computations.ComputeOK) :
    fullGenericRank K 13 30 646323 = 145422675 := by
  rw [fixedExactRank (by decide) (root_14_16_646323_fixed_achieves hc), ← replayCapacity_eq]
  decide +kernel

theorem root_19_21_328206021_fixed_achieves (hc : BDD.Computations.ComputeOK) :
    AchievesRoot K ⟨19,21,328206021⟩ :=
  RootRecord.sound_fixed_rectangular K hc (z := root_19_21_328206021) (by decide +kernel)

theorem root_19_21_328206021_rank (hc : BDD.Computations.ComputeOK) :
    fullGenericRank K 18 40 328206021 = 131282408400 := by
  rw [fixedExactRank (by decide) (root_19_21_328206021_fixed_achieves hc), ← replayCapacity_eq]
  decide +kernel

theorem root_29_39_12147518832856376_fixed_achieves (hc : BDD.Computations.ComputeOK) :
    AchievesRoot K ⟨29,39,12147518832856376⟩ :=
  RootRecord.sound_fixed_rectangular K hc (z := root_29_39_12147518832856376) (by decide +kernel)

theorem root_29_39_12147518832856377_fixed_achieves (hc : BDD.Computations.ComputeOK) :
    AchievesRoot K ⟨29,39,12147518832856377⟩ :=
  RootRecord.sound_fixed_rectangular K hc (z := root_29_39_12147518832856377) (by decide +kernel)

theorem root_32_68_65692467317029975911909_fixed_achieves (hc : BDD.Computations.ComputeOK) :
    AchievesRoot K ⟨32,68,65692467317029975911909⟩ :=
  RootRecord.sound_fixed_rectangular K hc (z := root_32_68_65692467317029975911909) (by decide +kernel)

theorem root_32_68_65692467317029975911910_fixed_achieves (hc : BDD.Computations.ComputeOK) :
    AchievesRoot K ⟨32,68,65692467317029975911910⟩ :=
  RootRecord.sound_fixed_rectangular K hc (z := root_32_68_65692467317029975911910) (by decide +kernel)

theorem gr4_416_profile (hc : BDD.Computations.ComputeOK) (r : ℕ) :
    fullGenericRank K 3 416 r = min (r*tangentSize 4 412) (capacity 4 412) := by
  have hlo : floorOrder 4 412 = 745864 := by rw [floorOrder, ← replayCapacity_eq]; decide +kernel
  have hhi : ceilOrder 4 412 = 745865 := by rw [ceilOrder, ← replayCapacity_eq]; decide +kernel
  apply ordinary_profile_of_checkpoints K (k := 4) (d := 412) (by decide)
  · rw [show (⟨4,412,floorOrder 4 412⟩ : RootKey) = ⟨4,412,745864⟩ by rw [hlo]]
    exact root_4_412_745864_fixed_achieves hc
  · rw [show (⟨4,412,ceilOrder 4 412⟩ : RootKey) = ⟨4,412,745865⟩ by rw [hhi]]
    exact root_4_412_745865_fixed_achieves hc

theorem gr4_437_profile (hc : BDD.Computations.ComputeOK) (r : ℕ) :
    fullGenericRank K 3 437 r = min (r*tangentSize 4 433) (capacity 4 433) := by
  have hlo : floorOrder 4 433 = 864842 := by rw [floorOrder, ← replayCapacity_eq]; decide +kernel
  have hhi : ceilOrder 4 433 = 864843 := by rw [ceilOrder, ← replayCapacity_eq]; decide +kernel
  apply ordinary_profile_of_checkpoints K (k := 4) (d := 433) (by decide)
  · rw [show (⟨4,433,floorOrder 4 433⟩ : RootKey) = ⟨4,433,864842⟩ by rw [hlo]]
    exact root_4_433_864842_fixed_achieves hc
  · rw [show (⟨4,433,ceilOrder 4 433⟩ : RootKey) = ⟨4,433,864843⟩ by rw [hhi]]
    exact root_4_433_864843_fixed_achieves hc

theorem gr4_655_profile (hc : BDD.Computations.ComputeOK) (r : ℕ) :
    fullGenericRank K 3 655 r = min (r*tangentSize 4 651) (capacity 4 651) := by
  have hlo : floorOrder 4 651 = 2917164 := by rw [floorOrder, ← replayCapacity_eq]; decide +kernel
  have hhi : ceilOrder 4 651 = 2917165 := by rw [ceilOrder, ← replayCapacity_eq]; decide +kernel
  apply ordinary_profile_of_checkpoints K (k := 4) (d := 651) (by decide)
  · rw [show (⟨4,651,floorOrder 4 651⟩ : RootKey) = ⟨4,651,2917164⟩ by rw [hlo]]
    exact root_4_651_2917164_fixed_achieves hc
  · rw [show (⟨4,651,ceilOrder 4 651⟩ : RootKey) = ⟨4,651,2917165⟩ by rw [hhi]]
    exact root_4_651_2917165_fixed_achieves hc

theorem gr10_26_profile (hc : BDD.Computations.ComputeOK) (r : ℕ) :
    fullGenericRank K 9 26 r = min (r*tangentSize 10 16) (capacity 10 16) := by
  have hlo : floorOrder 10 16 = 32992 := by rw [floorOrder, ← replayCapacity_eq]; decide +kernel
  have hhi : ceilOrder 10 16 = 32993 := by rw [ceilOrder, ← replayCapacity_eq]; decide +kernel
  apply ordinary_profile_of_checkpoints K (k := 10) (d := 16) (by decide)
  · rw [show (⟨10,16,floorOrder 10 16⟩ : RootKey) = ⟨10,16,32992⟩ by rw [hlo]]
    exact root_10_16_32992_fixed_achieves hc
  · rw [show (⟨10,16,ceilOrder 10 16⟩ : RootKey) = ⟨10,16,32993⟩ by rw [hhi]]
    exact root_10_16_32993_fixed_achieves hc

theorem gr11_22_profile (hc : BDD.Computations.ComputeOK) (r : ℕ) :
    fullGenericRank K 10 22 r = min (r*tangentSize 11 11) (capacity 11 11) := by
  have hlo : floorOrder 11 11 = 5782 := by rw [floorOrder, ← replayCapacity_eq]; decide +kernel
  have hhi : ceilOrder 11 11 = 5783 := by rw [ceilOrder, ← replayCapacity_eq]; decide +kernel
  apply ordinary_profile_of_checkpoints K (k := 11) (d := 11) (by decide)
  · rw [show (⟨11,11,floorOrder 11 11⟩ : RootKey) = ⟨11,11,5782⟩ by rw [hlo]]
    exact root_11_11_5782_fixed_achieves hc
  · rw [show (⟨11,11,ceilOrder 11 11⟩ : RootKey) = ⟨11,11,5783⟩ by rw [hhi]]
    exact root_11_11_5783_fixed_achieves hc

theorem gr12_24_profile (hc : BDD.Computations.ComputeOK) (r : ℕ) :
    fullGenericRank K 11 24 r = min (r*tangentSize 12 12) (capacity 12 12) := by
  have hlo : floorOrder 12 12 = 18649 := by rw [floorOrder, ← replayCapacity_eq]; decide +kernel
  have hhi : ceilOrder 12 12 = 18650 := by rw [ceilOrder, ← replayCapacity_eq]; decide +kernel
  apply ordinary_profile_of_checkpoints K (k := 12) (d := 12) (by decide)
  · rw [show (⟨12,12,floorOrder 12 12⟩ : RootKey) = ⟨12,12,18649⟩ by rw [hlo]]
    exact root_12_12_18649_fixed_achieves hc
  · rw [show (⟨12,12,ceilOrder 12 12⟩ : RootKey) = ⟨12,12,18650⟩ by rw [hhi]]
    exact root_12_12_18650_fixed_achieves hc

theorem gr13_27_profile (hc : BDD.Computations.ComputeOK) (r : ℕ) :
    fullGenericRank K 12 27 r = min (r*tangentSize 13 14) (capacity 13 14) := by
  have hlo : floorOrder 13 14 = 109608 := by rw [floorOrder, ← replayCapacity_eq]; decide +kernel
  have hhi : ceilOrder 13 14 = 109609 := by rw [ceilOrder, ← replayCapacity_eq]; decide +kernel
  apply ordinary_profile_of_checkpoints K (k := 13) (d := 14) (by decide)
  · rw [show (⟨13,14,floorOrder 13 14⟩ : RootKey) = ⟨13,14,109608⟩ by rw [hlo]]
    exact root_13_14_109608_fixed_achieves hc
  · rw [show (⟨13,14,ceilOrder 13 14⟩ : RootKey) = ⟨13,14,109609⟩ by rw [hhi]]
    exact root_13_14_109609_fixed_achieves hc

/-- A new literal grouped endpoint uses every fixed square label in both layers. -/
def grouped36 : MixedState := ⟨36,2,1,192,[⟨.four,2⟩,⟨.five,2⟩,⟨.two,2⟩],.cone,true,0⟩

theorem grouped36_checked : Terminal.check grouped36 (.groupedSquare [1,1,1]) = true := by
  decide +kernel

theorem grouped36_achieves : FixedAchieves K grouped36 :=
  Terminal.groupedSquare_fixed_achieves (by decide +kernel) (by decide +kernel) grouped36_checked

def grouped36_permuted : MixedState := ⟨36,2,1,192,[⟨.two,2⟩,⟨.four,2⟩,⟨.five,2⟩],.cone,true,0⟩

end
end BDD.GeneralDegree.FixedRectangular.Pilots
