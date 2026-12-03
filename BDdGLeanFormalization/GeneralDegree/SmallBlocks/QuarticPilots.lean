module

public import BDdGLeanFormalization.GeneralDegree.SmallBlocks.QuarticReplay
import Mathlib.Tactic

/-! # Exact critical ranks and all-order profiles for the eight quartic pilots -/

namespace BDD.GeneralDegree.SmallBlocks.Pilots

@[expose] public section

variable {K : Type*} [Field K] [CharZero K]

theorem root_5000_1304624092_achieves (hc : BDD.Computations.ComputeOK) :
    AchievesRoot K ⟨4,5000,1304624092⟩ :=
  replay_root (z := root_5000_1304624092) (u := 54) (v := 1)
    rfl (by decide) rfl rfl
    (by decide +kernel) (by decide +kernel) root_5000_1304624092_checked
    (root_5000_1304624092_left_leaf hc) root_5000_1304624092_right_leaf

theorem root_5000_1304624093_achieves (hc : BDD.Computations.ComputeOK) :
    AchievesRoot K ⟨4,5000,1304624093⟩ :=
  replay_root (z := root_5000_1304624093) (u := 54) (v := 3)
    rfl (by decide) rfl rfl
    (by decide +kernel) (by decide +kernel) root_5000_1304624093_checked
    (root_5000_1304624093_left_leaf hc) root_5000_1304624093_right_leaf

theorem root_5001_1305406514_achieves (hc : BDD.Computations.ComputeOK) :
    AchievesRoot K ⟨4,5001,1305406514⟩ :=
  replay_root (z := root_5001_1305406514) (u := 210) (v := 1)
    rfl (by decide) rfl rfl
    (by decide +kernel) (by decide +kernel) root_5001_1305406514_checked
    (root_5001_1305406514_left_leaf hc) root_5001_1305406514_right_leaf

theorem root_5001_1305406515_achieves (hc : BDD.Computations.ComputeOK) :
    AchievesRoot K ⟨4,5001,1305406515⟩ :=
  replay_root (z := root_5001_1305406515) (u := 210) (v := 3)
    rfl (by decide) rfl rfl
    (by decide +kernel) (by decide +kernel) root_5001_1305406515_checked
    (root_5001_1305406515_left_leaf hc) root_5001_1305406515_right_leaf

theorem root_5002_1306189249_achieves (hc : BDD.Computations.ComputeOK) :
    AchievesRoot K ⟨4,5002,1306189249⟩ :=
  replay_root (z := root_5002_1306189249) (u := 115) (v := 4)
    rfl (by decide) rfl rfl
    (by decide +kernel) (by decide +kernel) root_5002_1306189249_checked
    (root_5002_1306189249_left_leaf hc) root_5002_1306189249_right_leaf

theorem root_5002_1306189250_achieves (hc : BDD.Computations.ComputeOK) :
    AchievesRoot K ⟨4,5002,1306189250⟩ :=
  replay_root (z := root_5002_1306189250) (u := 117) (v := 1)
    rfl (by decide) rfl rfl
    (by decide +kernel) (by decide +kernel) root_5002_1306189250_checked
    (root_5002_1306189250_left_leaf hc) root_5002_1306189250_right_leaf

theorem root_5004_1307755658_achieves (hc : BDD.Computations.ComputeOK) :
    AchievesRoot K ⟨4,5004,1307755658⟩ :=
  replay_root (z := root_5004_1307755658) (u := 2179) (v := 4)
    rfl (by decide) rfl rfl
    (by decide +kernel) (by decide +kernel) root_5004_1307755658_checked
    (root_5004_1307755658_left_leaf hc) root_5004_1307755658_right_leaf

theorem root_5004_1307755659_achieves (hc : BDD.Computations.ComputeOK) :
    AchievesRoot K ⟨4,5004,1307755659⟩ :=
  replay_root (z := root_5004_1307755659) (u := 2181) (v := 1)
    rfl (by decide) rfl rfl
    (by decide +kernel) (by decide +kernel) root_5004_1307755659_checked
    (root_5004_1307755659_left_leaf hc) root_5004_1307755659_right_leaf

theorem gr4_5004_profile (hc : BDD.Computations.ComputeOK) (r : ℕ) :
    fullGenericRank K 3 5004 r = min (r*tangentSize 4 5000) (capacity 4 5000) := by
  have hlo : floorOrder 4 5000 = 1304624092 := by rw [floorOrder, ← replayCapacity_eq]; decide +kernel
  have hhi : ceilOrder 4 5000 = 1304624093 := by rw [ceilOrder, ← replayCapacity_eq]; decide +kernel
  apply ordinary_profile_of_checkpoints K (k := 4) (d := 5000) (by decide)
  · rw [show (⟨4,5000,floorOrder 4 5000⟩ : RootKey) = ⟨4,5000,1304624092⟩ by rw [hlo]]
    exact root_5000_1304624092_achieves hc
  · rw [show (⟨4,5000,ceilOrder 4 5000⟩ : RootKey) = ⟨4,5000,1304624093⟩ by rw [hhi]]
    exact root_5000_1304624093_achieves hc

theorem gr4_5005_profile (hc : BDD.Computations.ComputeOK) (r : ℕ) :
    fullGenericRank K 3 5005 r = min (r*tangentSize 4 5001) (capacity 4 5001) := by
  have hlo : floorOrder 4 5001 = 1305406514 := by rw [floorOrder, ← replayCapacity_eq]; decide +kernel
  have hhi : ceilOrder 4 5001 = 1305406515 := by rw [ceilOrder, ← replayCapacity_eq]; decide +kernel
  apply ordinary_profile_of_checkpoints K (k := 4) (d := 5001) (by decide)
  · rw [show (⟨4,5001,floorOrder 4 5001⟩ : RootKey) = ⟨4,5001,1305406514⟩ by rw [hlo]]
    exact root_5001_1305406514_achieves hc
  · rw [show (⟨4,5001,ceilOrder 4 5001⟩ : RootKey) = ⟨4,5001,1305406515⟩ by rw [hhi]]
    exact root_5001_1305406515_achieves hc

theorem gr4_5006_profile (hc : BDD.Computations.ComputeOK) (r : ℕ) :
    fullGenericRank K 3 5006 r = min (r*tangentSize 4 5002) (capacity 4 5002) := by
  have hlo : floorOrder 4 5002 = 1306189249 := by rw [floorOrder, ← replayCapacity_eq]; decide +kernel
  have hhi : ceilOrder 4 5002 = 1306189250 := by rw [ceilOrder, ← replayCapacity_eq]; decide +kernel
  apply ordinary_profile_of_checkpoints K (k := 4) (d := 5002) (by decide)
  · rw [show (⟨4,5002,floorOrder 4 5002⟩ : RootKey) = ⟨4,5002,1306189249⟩ by rw [hlo]]
    exact root_5002_1306189249_achieves hc
  · rw [show (⟨4,5002,ceilOrder 4 5002⟩ : RootKey) = ⟨4,5002,1306189250⟩ by rw [hhi]]
    exact root_5002_1306189250_achieves hc

theorem gr4_5008_profile (hc : BDD.Computations.ComputeOK) (r : ℕ) :
    fullGenericRank K 3 5008 r = min (r*tangentSize 4 5004) (capacity 4 5004) := by
  have hlo : floorOrder 4 5004 = 1307755658 := by rw [floorOrder, ← replayCapacity_eq]; decide +kernel
  have hhi : ceilOrder 4 5004 = 1307755659 := by rw [ceilOrder, ← replayCapacity_eq]; decide +kernel
  apply ordinary_profile_of_checkpoints K (k := 4) (d := 5004) (by decide)
  · rw [show (⟨4,5004,floorOrder 4 5004⟩ : RootKey) = ⟨4,5004,1307755658⟩ by rw [hlo]]
    exact root_5004_1307755658_achieves hc
  · rw [show (⟨4,5004,ceilOrder 4 5004⟩ : RootKey) = ⟨4,5004,1307755659⟩ by rw [hhi]]
    exact root_5004_1307755659_achieves hc

theorem root_5000_1304624092_rank (hc : BDD.Computations.ComputeOK) :
    fullGenericRank K 3 5004 1304624092 = 26093786464092 := by
  rw [gr4_5004_profile hc, ← replayCapacity_eq]
  decide +kernel

theorem root_5000_1304624093_rank (hc : BDD.Computations.ComputeOK) :
    fullGenericRank K 3 5004 1304624093 = 26093786468751 := by
  rw [gr4_5004_profile hc, ← replayCapacity_eq]
  decide +kernel

theorem root_5001_1305406514_rank (hc : BDD.Computations.ComputeOK) :
    fullGenericRank K 3 5005 1305406514 = 26114657312570 := by
  rw [gr4_5005_profile hc, ← replayCapacity_eq]
  decide +kernel

theorem root_5001_1305406515_rank (hc : BDD.Computations.ComputeOK) :
    fullGenericRank K 3 5005 1305406515 = 26114657323755 := by
  rw [gr4_5005_profile hc, ← replayCapacity_eq]
  decide +kernel

theorem root_5002_1306189249_rank (hc : BDD.Computations.ComputeOK) :
    fullGenericRank K 3 5006 1306189249 = 26135540683241 := by
  rw [gr4_5006_profile hc, ← replayCapacity_eq]
  decide +kernel

theorem root_5002_1306189250_rank (hc : BDD.Computations.ComputeOK) :
    fullGenericRank K 3 5006 1306189250 = 26135540696265 := by
  rw [gr4_5006_profile hc, ← replayCapacity_eq]
  decide +kernel

theorem root_5004_1307755658_rank (hc : BDD.Computations.ComputeOK) :
    fullGenericRank K 3 5008 1307755658 = 26177345006186 := by
  rw [gr4_5008_profile hc, ← replayCapacity_eq]
  decide +kernel

theorem root_5004_1307755659_rank (hc : BDD.Computations.ComputeOK) :
    fullGenericRank K 3 5008 1307755659 = 26177345013820 := by
  rw [gr4_5008_profile hc, ← replayCapacity_eq]
  decide +kernel

end
end BDD.GeneralDegree.SmallBlocks.Pilots
