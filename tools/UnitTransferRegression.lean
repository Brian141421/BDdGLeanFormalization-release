import BDdGLeanFormalization.GeneralDegree.UnitMixedRank
import BDdGLeanFormalization.GeneralDegree.UniformMixed

open Module
open BDD.GeneralDegree BDD.GeneralDegree.UnitTransfer BDD.GeneralDegree.UniformMixed

namespace UnitTransferRegression

private def root6Floor : RootStep := ⟨false,291061856,6716813,unitBlocks 1171,-749,0⟩
private def root6Ceil : RootStep := ⟨false,291061857,6716813,unitBlocks 1177,812,0⟩

example : floorOrder 6 260 = 297778669 := by
  rw [floorOrder, ← replayCapacity_eq]
  decide +kernel
example : ceilOrder 6 260 = 297778670 := by
  rw [ceilOrder, ← replayCapacity_eq]
  decide +kernel

example : root6Floor.check ⟨6,260,297778669⟩ = some
    (unitState 6 259 291061856 6713300 1171 .enhanced false (-749),
     unitState 260 5 6713300 291061856 1171 .tangent true 0) := by decide +kernel
example : root6Ceil.check ⟨6,260,297778670⟩ = some
    (unitState 6 259 291061857 6713282 1177 .enhanced false 812,
     unitState 260 5 6713282 291061857 1177 .tangent true 0) := by decide +kernel

example : (InternalStep.mk 284471873 6589606 0).check
    (unitState 6 259 291061856 6713300 1171 .enhanced false (-749)) = some
    (state 6 258 284471873 13179589 .cone false,
     removalRight 6 259 291061856 6713300 1171 284471873 6589606 .enhanced (-749)) := by
  decide +kernel
example : (InternalStep.mk 126671 6602781 0).check
    (unitState 260 5 6713300 291061856 1171 .tangent true 0) = some
    (unitState 260 4 126671 13189410 1171 .cone true 0,
     removalRight 260 5 6713300 291061856 1171 126671 6602781 .tangent 0) := by
  decide +kernel
example : (InternalStep.mk 1923 249139 0).check
    (unitState 260 4 126671 13189410 1171 .cone true 0) = some
    (state 260 3 1923 373887 .cone true,
     removalRight 260 4 126671 13189410 1171 1923 249139 .cone 0) := by
  decide +kernel

example : (InternalStep.mk 284471873 6589605 0).check
    (unitState 6 259 291061857 6713282 1177 .enhanced false 812) = some
    (state 6 258 284471873 13179589 .cone false,
     removalRight 6 259 291061857 6713282 1177 284471873 6589605 .enhanced 812) := by
  decide +kernel
example : (InternalStep.mk 126666 6603817 0).check
    (unitState 260 5 6713282 291061857 1177 .tangent true 0) = some
    (unitState 260 4 126666 13190433 1177 .cone true 0,
     removalRight 260 5 6713282 291061857 1177 126666 6603817 .tangent 0) := by
  decide +kernel
example : (InternalStep.mk 1923 249144 0).check
    (unitState 260 4 126666 13190433 1177 .cone true 0) = some
    (state 260 3 1923 373887 .cone true,
     removalRight 260 4 126666 13190433 1177 1923 249144 .cone 0) := by
  decide +kernel

example : ({root6Floor with blocks := unitBlocks 1172} : RootStep).check
    ⟨6,260,297778669⟩ = none := by decide +kernel
example : (InternalStep.mk 284471873 6589607 0).check
    (unitState 6 259 291061856 6713300 1171 .enhanced false (-749)) = none := by decide +kernel

example : unitBlocks 0 = [] := rfl
example : blocksValid [⟨.unit,0⟩] = false := rfl
example : ({root6Floor with blocks := [⟨.unit,0⟩]} : RootStep).check
    ⟨6,260,297778669⟩ = none := by decide +kernel
example : localProjection 6 259 .enhanced false .unit = some ⟨781,0,781,false⟩ := rfl

private def root8Floor : RootStep := ⟨false,276898746844,8519961442,unitBlocks 1136,-17,0⟩
private def root8Ceil : RootStep := ⟨false,276898746845,8519961442,unitBlocks 1144,2064,0⟩

example : floorOrder 8 260 = 285418708286 := by
  rw [floorOrder, ← replayCapacity_eq]
  decide +kernel
example : ceilOrder 8 260 = 285418708287 := by
  rw [ceilOrder, ← replayCapacity_eq]
  decide +kernel

example : root8Floor.check ⟨8,260,285418708286⟩ = some
    (unitState 8 259 276898746844 8519958034 1136 .enhanced false (-17),
     unitState 260 7 8519958034 276898746844 1136 .tangent true 0) := by decide +kernel
example : root8Ceil.check ⟨8,260,285418708287⟩ = some
    (unitState 8 259 276898746845 8519958010 1144 .enhanced false 2064,
     unitState 260 7 8519958010 276898746845 1144 .tangent true 0) := by decide +kernel

example : (InternalStep.mk 268602155196 8296591547 0).check
    (unitState 8 259 276898746844 8519958034 1136 .enhanced false (-17)) = some
    (state 8 258 268602155196 16593183195 .cone false,
     removalRight 8 259 276898746844 8519958034 1136 268602155196 8296591547 .enhanced (-17)) := by
  decide +kernel
example : (InternalStep.mk 223369687 8296611338 0).check
    (unitState 260 7 8519958034 276898746844 1136 .tangent true 0) = some
    (unitState 260 6 223369687 16593199685 1136 .cone true 0,
     removalRight 260 7 8519958034 276898746844 1136 223369687 8296611338 .tangent 0) := by
  decide +kernel
example : (InternalStep.mk 5038416 436662806 0).check
    (unitState 260 6 223369687 16593199685 1136 .cone true 0) = some
    (state 260 5 5038416 654994077 .cone true,
     removalRight 260 6 223369687 16593199685 1136 5038416 436662806 .cone 0) := by
  decide +kernel
example : (InternalStep.mk 268602155196 8296591546 0).check
    (unitState 8 259 276898746845 8519958010 1144 .enhanced false 2064) = some
    (state 8 258 268602155196 16593183195 .cone false,
     removalRight 8 259 276898746845 8519958010 1144 268602155196 8296591546 .enhanced 2064) := by
  decide +kernel
example : (InternalStep.mk 223369686 8296611560 0).check
    (unitState 260 7 8519958010 276898746845 1144 .tangent true 0) = some
    (unitState 260 6 223369686 16593199884 1144 .cone true 0,
     removalRight 260 7 8519958010 276898746845 1144 223369686 8296611560 .tangent 0) := by
  decide +kernel
example : (InternalStep.mk 5038416 436662807 0).check
    (unitState 260 6 223369686 16593199884 1144 .cone true 0) = some
    (state 260 5 5038416 654994077 .cone true,
     removalRight 260 6 223369686 16593199884 1144 5038416 436662807 .cone 0) := by
  decide +kernel

section
variable (K : Type*) [Field K] [CharZero K] (hc : BDD.Computations.ComputeOK)

example : OrdinaryAchieves K (state 6 258 284471873 13179589 .cone false) :=
  achieves_of_computations hc (Or.inr (Or.inr (Or.inl (by decide))))
    (by rw [UniformMixed.Balanced, ← replayCapacity_eq]; decide +kernel)
    (by rw [Reserve, ← replayCapacity_eq]; decide +kernel)

example : OrdinaryAchieves K (state 260 3 1923 373887 .cone true) :=
  achieves_of_computations hc (Or.inr (Or.inr (Or.inr (by decide))))
    (by rw [UniformMixed.Balanced, ← replayCapacity_eq]; decide +kernel)
    (by rw [Reserve, ← replayCapacity_eq]; decide +kernel)

example : UnitAchieves K (state 6 258 284471873 13179589 .cone false) := by
  apply (unitAchieves_iff_ordinary K rfl (by decide +kernel)).mpr
  exact achieves_of_computations hc (Or.inr (Or.inr (Or.inl (by decide))))
    (by rw [UniformMixed.Balanced, ← replayCapacity_eq]; decide +kernel)
    (by rw [Reserve, ← replayCapacity_eq]; decide +kernel)

example : UnitAchieves K (state 260 3 1923 373887 .cone true) := by
  apply (unitAchieves_iff_ordinary K rfl (by decide +kernel)).mpr
  exact achieves_of_computations hc (Or.inr (Or.inr (Or.inr (by decide))))
    (by rw [UniformMixed.Balanced, ← replayCapacity_eq]; decide +kernel)
    (by rw [Reserve, ← replayCapacity_eq]; decide +kernel)


example : UnitAchieves K (state 8 258 268602155196 16593183195 .cone false) := by
  apply (unitAchieves_iff_ordinary K rfl (by decide +kernel)).mpr
  exact achieves_of_computations hc (Or.inr (Or.inr (Or.inl (by decide))))
    (by rw [UniformMixed.Balanced, ← replayCapacity_eq]; decide +kernel)
    (by rw [Reserve, ← replayCapacity_eq]; decide +kernel)

example : UnitAchieves K (state 260 5 5038416 654994077 .cone true) := by
  apply (unitAchieves_iff_ordinary K rfl (by decide +kernel)).mpr
  exact achieves_of_computations hc (Or.inr (Or.inr (Or.inr (by decide))))
    (by rw [UniformMixed.Balanced, ← replayCapacity_eq]; decide +kernel)
    (by rw [Reserve, ← replayCapacity_eq]; decide +kernel)

example : finrank K (templateAt K 5 259 .enhanced) = 781 :=
  templateAt_finrank K (by decide)

example : finrank K (extendedConfiguration K 0 0).enhanced = 16 :=
  (extendedConfiguration K 0 0).enhanced_finrank

example : finrank K (extendedConfiguration K 1 0).enhanced = 16 :=
  (extendedConfiguration K 1 0).enhanced_finrank
end
end UnitTransferRegression
