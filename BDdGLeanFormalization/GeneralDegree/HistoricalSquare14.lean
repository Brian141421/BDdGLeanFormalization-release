module

public import BDdGLeanFormalization.GeneralDegree.SquareReplay
import Mathlib.Tactic

/-! # Square terminal from the actual Gr(4,382) specialization
Source: reduced finite remainder, `certificates/k4_260_4999.jsonl.gz`, line 138.
SHA-256 of archived line: `88cab8833a25c46f0f86412f7aea39e90eb7d49d030a83af00015d226b72fc37`.
-/

namespace BDD.GeneralDegree.HistoricalSquare

@[expose] public section

def record378 : RootRecord :=
  { key := { degree := 4, height := 378, order := 577247 },
    split := { swap := false, inside := 571202, outside := 6045, blocks := [], leftOffset := 813, rightOffset := 613 },
    left := BDD.GeneralDegree.MixedPath.split
              { degree := 4,
                height := 377,
                tangents := 571202,
                cones := 6045,
                blocks := [],
                tag := BDD.GeneralDegree.GroupTag.enhanced,
                dual := false,
                offset := 813 }
              { insideTangents := 565500, insideCones := 5113, leftOffset := 0 }
              (BDD.GeneralDegree.MixedPath.terminal
                { degree := 4,
                  height := 376,
                  tangents := 565500,
                  cones := 10815,
                  blocks := [],
                  tag := BDD.GeneralDegree.GroupTag.cone,
                  dual := false,
                  offset := 0 }
                (BDD.GeneralDegree.Terminal.funnel4)),
    right := BDD.GeneralDegree.MixedPath.split
               { degree := 378,
                 height := 3,
                 tangents := 6045,
                 cones := 571202,
                 blocks := [],
                 tag := BDD.GeneralDegree.GroupTag.tangent,
                 dual := true,
                 offset := 613 }
               { insideTangents := 1, insideCones := 17707, leftOffset := 0 }
               (BDD.GeneralDegree.MixedPath.terminal
                 { degree := 378,
                   height := 2,
                   tangents := 1,
                   cones := 23751,
                   blocks := [],
                   tag := BDD.GeneralDegree.GroupTag.cone,
                   dual := true,
                   offset := 0 }
                 (BDD.GeneralDegree.Terminal.square)) }

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem record378_checked : record378.check ⟨4,378,577247⟩ [] = true := by
  norm_num [record378, RootRecord.check, MixedPath.check, RootStep.check,
    RootKey.wellFormed, RootKey.nominal, InternalStep.check, MixedState.projections,
    MixedState.validBudget, blocksValid, Compatible, HyperplaneBudgets.leftBudget,
    RightSystem.rect, RightSystem.nominal, prefixMargins, Terminal.check,
    replayCapacity, tangentSize, Nat.fast_choose, Nat.descFactorial, Nat.factorial,
    min_def, LocalBlock.shape, LocalBlock.valid, localProjection,
    checkSquarePacking, LocalBlock.squareSlots, LocalBlock.groupedSquareSupported] ; decide +kernel

def square378 : MixedState := ⟨378,2,1,23751,[],.cone,true,0⟩

theorem square378_checked : Terminal.check square378 .square = true :=
  MixedPath.lastTerminal_check (RootRecord.check_branches record378_checked).2
    (show record378.right.lastTerminal = some (square378,.square) from rfl)

theorem wrong_count_rejected : Terminal.check { square378 with cones := 23752 } .square = false := by
  decide +kernel

theorem wrong_tag_rejected : Terminal.check square378 .cone = false := by
  decide +kernel

/-- The actual archived terminal fills in its original exterior degree over
every field. The filling uses one tangent and 23,751 cones. -/
theorem square378_fills (K : Type*) [Field K] :
    OrdinaryMixedFills K (ExteriorSquare.Coord K 380) 378 1 23751 :=
  Terminal.square_fills square378 square378_checked

end

end BDD.GeneralDegree.HistoricalSquare
