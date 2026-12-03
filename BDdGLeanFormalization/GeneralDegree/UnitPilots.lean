module

public import BDdGLeanFormalization.GeneralDegree.UnitRootSoundness
public import BDdGLeanFormalization.GeneralDegree.UnitInternalSoundness
public import BDdGLeanFormalization.GeneralDegree.UniformMixed
import Mathlib.Tactic

/-! # Four checked ordinary roots reached by unit-only descent -/

namespace BDD.GeneralDegree

open UnitTransfer UniformMixed
@[expose] public section

variable {K : Type*} [Field K] [CharZero K]

private theorem end6left (hc : BDD.Computations.ComputeOK) : UnitAchieves K (state 6 258 284471873 13179589 .cone false) := by
  apply (unitAchieves_iff_ordinary K rfl (by decide +kernel)).mpr
  exact achieves_of_computations hc (Or.inr (Or.inr (Or.inl (by decide))))
    (by rw [UniformMixed.Balanced, ← replayCapacity_eq]; decide +kernel)
    (by rw [Reserve, ← replayCapacity_eq]; decide +kernel)

private theorem end6right (hc : BDD.Computations.ComputeOK) : UnitAchieves K (state 260 3 1923 373887 .cone true) := by
  apply (unitAchieves_iff_ordinary K rfl (by decide +kernel)).mpr
  exact achieves_of_computations hc (Or.inr (Or.inr (Or.inr (by decide))))
    (by rw [UniformMixed.Balanced, ← replayCapacity_eq]; decide +kernel)
    (by rw [Reserve, ← replayCapacity_eq]; decide +kernel)

private theorem end8left (hc : BDD.Computations.ComputeOK) : UnitAchieves K (state 8 258 268602155196 16593183195 .cone false) := by
  apply (unitAchieves_iff_ordinary K rfl (by decide +kernel)).mpr
  exact achieves_of_computations hc (Or.inr (Or.inr (Or.inl (by decide))))
    (by rw [UniformMixed.Balanced, ← replayCapacity_eq]; decide +kernel)
    (by rw [Reserve, ← replayCapacity_eq]; decide +kernel)

private theorem end8right (hc : BDD.Computations.ComputeOK) : UnitAchieves K (state 260 5 5038416 654994077 .cone true) := by
  apply (unitAchieves_iff_ordinary K rfl (by decide +kernel)).mpr
  exact achieves_of_computations hc (Or.inr (Or.inr (Or.inr (by decide))))
    (by rw [UniformMixed.Balanced, ← replayCapacity_eq]; decide +kernel)
    (by rw [Reserve, ← replayCapacity_eq]; decide +kernel)

theorem gr6_266_floor (hc : BDD.Computations.ComputeOK) :
    AchievesRoot K ⟨6,260,297778669⟩ := by
  have left : UnitAchieves K (unitState 6 259 291061856 6713300 1171 .enhanced false (-749)) :=
    InternalStep.sound_unit (step := ⟨284471873,6589606,0⟩)
      (right := removalRight 6 259 291061856 6713300 1171 284471873 6589606 .enhanced (-749))
      (by decide) (by decide) ⟨1171,rfl⟩
      (check_removal (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
        (by rw [← replayCapacity_eq]; decide +kernel)
        (by rw [← replayCapacity_eq]; decide +kernel) (by cbv; norm_num [prefixMargins])) (end6left hc)
  have middle : UnitAchieves K (unitState 260 4 126671 13189410 1171 .cone true 0) :=
    InternalStep.sound_unit (step := ⟨1923,249139,0⟩)
      (right := removalRight 260 4 126671 13189410 1171 1923 249139 .cone 0)
      (by decide) (by decide) ⟨1171,rfl⟩
      (check_removal (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
        (by rw [← replayCapacity_eq]; decide +kernel)
        (by rw [← replayCapacity_eq]; decide +kernel) (by cbv; norm_num [prefixMargins])) (end6right hc)
  have right : UnitAchieves K (unitState 260 5 6713300 291061856 1171 .tangent true 0) :=
    InternalStep.sound_unit (step := ⟨126671,6602781,0⟩)
      (right := removalRight 260 5 6713300 291061856 1171 126671 6602781 .tangent 0)
      (by decide) (by decide) ⟨1171,rfl⟩
      (check_removal (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
        (by rw [← replayCapacity_eq]; decide +kernel)
        (by rw [← replayCapacity_eq]; decide +kernel) (by cbv; norm_num [prefixMargins])) middle
  exact RootStep.sound_unit (m := 1171) (step := ⟨false,291061856,6716813,unitBlocks 1171,-749,0⟩)
    (by decide) (by decide) rfl (by decide +kernel) left right

theorem gr6_266_ceil (hc : BDD.Computations.ComputeOK) :
    AchievesRoot K ⟨6,260,297778670⟩ := by
  have left : UnitAchieves K (unitState 6 259 291061857 6713282 1177 .enhanced false 812) :=
    InternalStep.sound_unit (step := ⟨284471873,6589605,0⟩)
      (right := removalRight 6 259 291061857 6713282 1177 284471873 6589605 .enhanced 812)
      (by decide) (by decide) ⟨1177,rfl⟩
      (check_removal (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
        (by rw [← replayCapacity_eq]; decide +kernel)
        (by rw [← replayCapacity_eq]; decide +kernel) (by cbv; norm_num [prefixMargins])) (end6left hc)
  have middle : UnitAchieves K (unitState 260 4 126666 13190433 1177 .cone true 0) :=
    InternalStep.sound_unit (step := ⟨1923,249144,0⟩)
      (right := removalRight 260 4 126666 13190433 1177 1923 249144 .cone 0)
      (by decide) (by decide) ⟨1177,rfl⟩
      (check_removal (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
        (by rw [← replayCapacity_eq]; decide +kernel)
        (by rw [← replayCapacity_eq]; decide +kernel) (by cbv; norm_num [prefixMargins])) (end6right hc)
  have right : UnitAchieves K (unitState 260 5 6713282 291061857 1177 .tangent true 0) :=
    InternalStep.sound_unit (step := ⟨126666,6603817,0⟩)
      (right := removalRight 260 5 6713282 291061857 1177 126666 6603817 .tangent 0)
      (by decide) (by decide) ⟨1177,rfl⟩
      (check_removal (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
        (by rw [← replayCapacity_eq]; decide +kernel)
        (by rw [← replayCapacity_eq]; decide +kernel) (by cbv; norm_num [prefixMargins])) middle
  exact RootStep.sound_unit (m := 1177) (step := ⟨false,291061857,6716813,unitBlocks 1177,812,0⟩)
    (by decide) (by decide) rfl (by decide +kernel) left right

theorem gr8_268_floor (hc : BDD.Computations.ComputeOK) :
    AchievesRoot K ⟨8,260,285418708286⟩ := by
  have left : UnitAchieves K (unitState 8 259 276898746844 8519958034 1136 .enhanced false (-17)) :=
    InternalStep.sound_unit (step := ⟨268602155196,8296591547,0⟩)
      (right := removalRight 8 259 276898746844 8519958034 1136 268602155196 8296591547 .enhanced (-17))
      (by decide) (by decide) ⟨1136,rfl⟩
      (check_removal (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
        (by rw [← replayCapacity_eq]; decide +kernel)
        (by rw [← replayCapacity_eq]; decide +kernel) (by cbv; norm_num [prefixMargins])) (end8left hc)
  have middle : UnitAchieves K (unitState 260 6 223369687 16593199685 1136 .cone true 0) :=
    InternalStep.sound_unit (step := ⟨5038416,436662806,0⟩)
      (right := removalRight 260 6 223369687 16593199685 1136 5038416 436662806 .cone 0)
      (by decide) (by decide) ⟨1136,rfl⟩
      (check_removal (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
        (by rw [← replayCapacity_eq]; decide +kernel)
        (by rw [← replayCapacity_eq]; decide +kernel) (by cbv; norm_num [prefixMargins])) (end8right hc)
  have right : UnitAchieves K (unitState 260 7 8519958034 276898746844 1136 .tangent true 0) :=
    InternalStep.sound_unit (step := ⟨223369687,8296611338,0⟩)
      (right := removalRight 260 7 8519958034 276898746844 1136 223369687 8296611338 .tangent 0)
      (by decide) (by decide) ⟨1136,rfl⟩
      (check_removal (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
        (by rw [← replayCapacity_eq]; decide +kernel)
        (by rw [← replayCapacity_eq]; decide +kernel) (by cbv; norm_num [prefixMargins])) middle
  exact RootStep.sound_unit (m := 1136) (step := ⟨false,276898746844,8519961442,unitBlocks 1136,-17,0⟩)
    (by decide) (by decide) rfl (by decide +kernel) left right

theorem gr8_268_ceil (hc : BDD.Computations.ComputeOK) :
    AchievesRoot K ⟨8,260,285418708287⟩ := by
  have left : UnitAchieves K (unitState 8 259 276898746845 8519958010 1144 .enhanced false 2064) :=
    InternalStep.sound_unit (step := ⟨268602155196,8296591546,0⟩)
      (right := removalRight 8 259 276898746845 8519958010 1144 268602155196 8296591546 .enhanced 2064)
      (by decide) (by decide) ⟨1144,rfl⟩
      (check_removal (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
        (by rw [← replayCapacity_eq]; decide +kernel)
        (by rw [← replayCapacity_eq]; decide +kernel) (by cbv; norm_num [prefixMargins])) (end8left hc)
  have middle : UnitAchieves K (unitState 260 6 223369686 16593199884 1144 .cone true 0) :=
    InternalStep.sound_unit (step := ⟨5038416,436662807,0⟩)
      (right := removalRight 260 6 223369686 16593199884 1144 5038416 436662807 .cone 0)
      (by decide) (by decide) ⟨1144,rfl⟩
      (check_removal (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
        (by rw [← replayCapacity_eq]; decide +kernel)
        (by rw [← replayCapacity_eq]; decide +kernel) (by cbv; norm_num [prefixMargins])) (end8right hc)
  have right : UnitAchieves K (unitState 260 7 8519958010 276898746845 1144 .tangent true 0) :=
    InternalStep.sound_unit (step := ⟨223369686,8296611560,0⟩)
      (right := removalRight 260 7 8519958010 276898746845 1144 223369686 8296611560 .tangent 0)
      (by decide) (by decide) ⟨1144,rfl⟩
      (check_removal (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
        (by rw [← replayCapacity_eq]; decide +kernel)
        (by rw [← replayCapacity_eq]; decide +kernel) (by cbv; norm_num [prefixMargins])) middle
  exact RootStep.sound_unit (m := 1144) (step := ⟨false,276898746845,8519961442,unitBlocks 1144,2064,0⟩)
    (by decide) (by decide) rfl (by decide +kernel) left right

theorem gr6_266_profile (hc : BDD.Computations.ComputeOK) (r : ℕ) :
    fullGenericRank K 5 266 r = min (1561*r) ((266 : ℕ).choose 6) := by
  have hlo : floorOrder 6 260 = 297778669 := by
    rw [floorOrder, ← replayCapacity_eq]
    decide +kernel
  have hhi : ceilOrder 6 260 = 297778670 := by
    rw [ceilOrder, ← replayCapacity_eq]
    decide +kernel
  have h := ordinary_profile_of_checkpoints K (k := 6) (d := 260) (by decide)
    (hlo.symm ▸ gr6_266_floor hc) (hhi.symm ▸ gr6_266_ceil hc) r
  simpa only [tangentSize,capacity,Nat.mul_comm r] using h

theorem gr8_268_profile (hc : BDD.Computations.ComputeOK) (r : ℕ) :
    fullGenericRank K 7 268 r = min (2081*r) ((268 : ℕ).choose 8) := by
  have hlo : floorOrder 8 260 = 285418708286 := by
    rw [floorOrder, ← replayCapacity_eq]
    decide +kernel
  have hhi : ceilOrder 8 260 = 285418708287 := by
    rw [ceilOrder, ← replayCapacity_eq]
    decide +kernel
  have h := ordinary_profile_of_checkpoints K (k := 8) (d := 260) (by decide)
    (hlo.symm ▸ gr8_268_floor hc) (hhi.symm ▸ gr8_268_ceil hc) r
  simpa only [tangentSize,capacity,Nat.mul_comm r] using h

end
end BDD.GeneralDegree
