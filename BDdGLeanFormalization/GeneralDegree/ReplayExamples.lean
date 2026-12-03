module

import BDdGLeanFormalization.GeneralDegree.Replay

/-! # Kernel controls for the typed arithmetic checker -/

namespace BDD.GeneralDegree

private def key : RootKey := ⟨4,6,8⟩
private def root : RootStep := ⟨false,5,3,[],-3,-7⟩
private def left : MixedState := ⟨4,5,5,3,[],.enhanced,false,-3⟩
private def right : MixedState := ⟨6,3,3,5,[],.tangent,true,-7⟩
private def record : RootRecord := ⟨key,root,.rankInput left,.rankInput right⟩

example : record.check key [left,right] = true := by decide +kernel
example : record.check ⟨4,6,9⟩ [left,right] = false := by decide +kernel
example : record.check key [left] = false := by decide +kernel
example : RootStep.check key {root with leftOffset := 3} = none := by decide +kernel
example : RootStep.check ⟨4,4,4⟩ ⟨false,2,2,[],-1,-1⟩ = none := by decide +kernel

example : blocksValid [⟨.unit,1⟩,⟨.unit,2⟩] = false := by decide +kernel
example : blocksValid [⟨.multi 2,1⟩] = false := by decide +kernel
example : (localProjection 5 5 .enhanced false (.multi 3)).isNone = true := by decide +kernel
example : (localProjection 5 5 .enhanced false .unit).isSome = true := by decide +kernel
example : (localProjection 6 6 .tangent false .five).isSome = true := by decide +kernel
example : (localProjection 8 6 .cone true .two).isSome = true := by decide +kernel
example : (localProjection 3 4 .tangent false .four).isSome = true := by decide +kernel
example : (localProjection 5 8 .enhanced false (.multi 3)).isSome = true := by decide +kernel
example : Terminal.check ⟨4,2,0,5,[],.cone,false,0⟩ .square = true := by decide +kernel
example : Terminal.check ⟨4,2,0,5,[],.cone,false,0⟩ .cone = true := by decide +kernel

/-- The right-side prefix check can accept a deficit with a negative offset. -/
example : RightSystem.rect ⟨10,[(2,2)],1,-5⟩ = true := by
  simp [RightSystem.rect, RightSystem.nominal, prefixMargins]

example : Terminal.check ⟨10,2,0,20,[⟨.four,1⟩],.cone,true,0⟩
    (.groupedSquare [1]) = true := by decide +kernel

example : Terminal.check ⟨10,2,0,20,[⟨.four,1⟩],.cone,true,0⟩
    (.groupedSquare [2]) = false := by decide +kernel

example : (InternalStep.check ⟨2,4,1,4,[],.cone,false,14⟩ ⟨1,4,13⟩).isSome = true :=
  by
    simp [InternalStep.check, MixedState.projections, MixedState.validBudget, blocksValid,
      Compatible, HyperplaneBudgets.leftBudget, RightSystem.rect, RightSystem.nominal,
      prefixMargins, replayCapacity, tangentSize, Nat.fast_choose,
      Nat.descFactorial]

end BDD.GeneralDegree
