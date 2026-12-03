module

public import BDdGLeanFormalization.GeneralDegree.ReplayBatch
import Mathlib.Tactic

/-! # Remaining accepted representative archive pilots -/

namespace BDD.GeneralDegree

@[expose] public section

def pilot_4_450_969938 : RootRecord :=
  { key := { degree := 4, height := 450, order := 969938 },
    split := { swap := false,
               inside := 961392,
               outside := 8546,
               blocks := [{ block := BDD.GeneralDegree.LocalBlock.four, count := 97 }],
               leftOffset := -413,
               rightOffset := 0 },
    left := BDD.GeneralDegree.MixedPath.split
              { degree := 4,
                height := 449,
                tangents := 961392,
                cones := 8352,
                blocks := [{ block := BDD.GeneralDegree.LocalBlock.four, count := 97 }],
                tag := BDD.GeneralDegree.GroupTag.enhanced,
                dual := false,
                offset := -413 }
              { insideTangents := 953227, insideCones := 7521, leftOffset := 0 }
              (BDD.GeneralDegree.MixedPath.terminal
                { degree := 4,
                  height := 448,
                  tangents := 953227,
                  cones := 15686,
                  blocks := [],
                  tag := BDD.GeneralDegree.GroupTag.cone,
                  dual := false,
                  offset := 0 }
                (BDD.GeneralDegree.Terminal.funnel4)),
    right := BDD.GeneralDegree.MixedPath.split
               { degree := 450,
                 height := 3,
                 tangents := 8352,
                 cones := 961392,
                 blocks := [{ block := BDD.GeneralDegree.LocalBlock.four, count := 97 }],
                 tag := BDD.GeneralDegree.GroupTag.tangent,
                 dual := true,
                 offset := 0 }
               { insideTangents := 1, insideCones := 25130, leftOffset := 0 }
               (BDD.GeneralDegree.MixedPath.terminal
                 { degree := 450,
                   height := 2,
                   tangents := 1,
                   cones := 33481,
                   blocks := [{ block := BDD.GeneralDegree.LocalBlock.four, count := 97 }],
                   tag := BDD.GeneralDegree.GroupTag.cone,
                   dual := true,
                   offset := 0 }
                 (BDD.GeneralDegree.Terminal.groupedSquare [0])) }

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem checked_pilot_4_450_969938 : pilot_4_450_969938.check pilot_4_450_969938.key [] = true := by
  norm_num [pilot_4_450_969938, RootRecord.check, MixedPath.check, RootStep.check,
    RootKey.wellFormed, RootKey.nominal, InternalStep.check, MixedState.projections,
    MixedState.validBudget, blocksValid, Compatible, HyperplaneBudgets.leftBudget,
    RightSystem.rect, RightSystem.nominal, prefixMargins, Terminal.check,
    replayCapacity, tangentSize, Nat.fast_choose, Nat.descFactorial, Nat.factorial,
    min_def, LocalBlock.shape, LocalBlock.valid, localProjection, checkSquarePacking,
    LocalBlock.squareSlots, LocalBlock.groupedSquareSupported] ; decide +kernel

def pilot_4_453_989326 : RootRecord :=
  { key := { degree := 4, height := 453, order := 989326 },
    split := { swap := false,
               inside := 980666,
               outside := 8660,
               blocks := [{ block := BDD.GeneralDegree.LocalBlock.four, count := 54 }],
               leftOffset := 0,
               rightOffset := 728 },
    left := BDD.GeneralDegree.MixedPath.split
              { degree := 4,
                height := 452,
                tangents := 980666,
                cones := 8552,
                blocks := [{ block := BDD.GeneralDegree.LocalBlock.four, count := 54 }],
                tag := BDD.GeneralDegree.GroupTag.enhanced,
                dual := false,
                offset := 0 }
              { insideTangents := 972139, insideCones := 8378, leftOffset := 0 }
              (BDD.GeneralDegree.MixedPath.terminal
                { degree := 4,
                  height := 451,
                  tangents := 972139,
                  cones := 16905,
                  blocks := [],
                  tag := BDD.GeneralDegree.GroupTag.cone,
                  dual := false,
                  offset := 0 }
                (BDD.GeneralDegree.Terminal.funnel4)),
    right := BDD.GeneralDegree.MixedPath.split
               { degree := 453,
                 height := 3,
                 tangents := 8552,
                 cones := 980666,
                 blocks := [{ block := BDD.GeneralDegree.LocalBlock.four, count := 54 }],
                 tag := BDD.GeneralDegree.GroupTag.tangent,
                 dual := true,
                 offset := 728 }
               { insideTangents := 1, insideCones := 25467, leftOffset := 0 }
               (BDD.GeneralDegree.MixedPath.terminal
                 { degree := 453,
                   height := 2,
                   tangents := 1,
                   cones := 34018,
                   blocks := [{ block := BDD.GeneralDegree.LocalBlock.four, count := 54 }],
                   tag := BDD.GeneralDegree.GroupTag.cone,
                   dual := true,
                   offset := 0 }
                 (BDD.GeneralDegree.Terminal.groupedSquare [0])) }

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem checked_pilot_4_453_989326 : pilot_4_453_989326.check pilot_4_453_989326.key [] = true := by
  norm_num [pilot_4_453_989326, RootRecord.check, MixedPath.check, RootStep.check,
    RootKey.wellFormed, RootKey.nominal, InternalStep.check, MixedState.projections,
    MixedState.validBudget, blocksValid, Compatible, HyperplaneBudgets.leftBudget,
    RightSystem.rect, RightSystem.nominal, prefixMargins, Terminal.check,
    replayCapacity, tangentSize, Nat.fast_choose, Nat.descFactorial, Nat.factorial,
    min_def, LocalBlock.shape, LocalBlock.valid, localProjection, checkSquarePacking,
    LocalBlock.squareSlots, LocalBlock.groupedSquareSupported] ; decide +kernel

def pilot_4_608_2378956 : RootRecord :=
  { key := { degree := 4, height := 608, order := 2378956 },
    split := { swap := false,
               inside := 2363407,
               outside := 15549,
               blocks := [{ block := BDD.GeneralDegree.LocalBlock.four, count := 122 }],
               leftOffset := 3,
               rightOffset := 0 },
    left := BDD.GeneralDegree.MixedPath.split
              { degree := 4,
                height := 607,
                tangents := 2363407,
                cones := 15305,
                blocks := [{ block := BDD.GeneralDegree.LocalBlock.four, count := 122 }],
                tag := BDD.GeneralDegree.GroupTag.enhanced,
                dual := false,
                offset := 3 }
              { insideTangents := 2348483, insideCones := 13831, leftOffset := 0 }
              (BDD.GeneralDegree.MixedPath.terminal
                { degree := 4,
                  height := 606,
                  tangents := 2348483,
                  cones := 28755,
                  blocks := [],
                  tag := BDD.GeneralDegree.GroupTag.cone,
                  dual := false,
                  offset := 0 }
                (BDD.GeneralDegree.Terminal.funnel4)),
    right := BDD.GeneralDegree.MixedPath.split
               { degree := 608,
                 height := 3,
                 tangents := 15305,
                 cones := 2363407,
                 blocks := [{ block := BDD.GeneralDegree.LocalBlock.four, count := 122 }],
                 tag := BDD.GeneralDegree.GroupTag.tangent,
                 dual := true,
                 offset := 0 }
               { insideTangents := 0, insideCones := 46366, leftOffset := 0 }
               (BDD.GeneralDegree.MixedPath.terminal
                 { degree := 608,
                   height := 2,
                   tangents := 0,
                   cones := 61671,
                   blocks := [{ block := BDD.GeneralDegree.LocalBlock.four, count := 122 }],
                   tag := BDD.GeneralDegree.GroupTag.cone,
                   dual := true,
                   offset := 0 }
                 (BDD.GeneralDegree.Terminal.groupedSquare [0])) }

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem checked_pilot_4_608_2378956 : pilot_4_608_2378956.check pilot_4_608_2378956.key [] = true := by
  norm_num [pilot_4_608_2378956, RootRecord.check, MixedPath.check, RootStep.check,
    RootKey.wellFormed, RootKey.nominal, InternalStep.check, MixedState.projections,
    MixedState.validBudget, blocksValid, Compatible, HyperplaneBudgets.leftBudget,
    RightSystem.rect, RightSystem.nominal, prefixMargins, Terminal.check,
    replayCapacity, tangentSize, Nat.fast_choose, Nat.descFactorial, Nat.factorial,
    min_def, LocalBlock.shape, LocalBlock.valid, localProjection, checkSquarePacking,
    LocalBlock.squareSlots, LocalBlock.groupedSquareSupported] ; decide +kernel

def pilot_4_398_672940 : RootRecord :=
  { key := { degree := 4, height := 398, order := 672940 },
    split := { swap := false, inside := 666244, outside := 6696, blocks := [], leftOffset := 24, rightOffset := 96 },
    left := BDD.GeneralDegree.MixedPath.split
              { degree := 4,
                height := 397,
                tangents := 666244,
                cones := 6696,
                blocks := [],
                tag := BDD.GeneralDegree.GroupTag.enhanced,
                dual := false,
                offset := 24 }
              { insideTangents := 659814, insideCones := 6000, leftOffset := 0 }
              (BDD.GeneralDegree.MixedPath.terminal
                { degree := 4,
                  height := 396,
                  tangents := 659814,
                  cones := 12430,
                  blocks := [],
                  tag := BDD.GeneralDegree.GroupTag.cone,
                  dual := false,
                  offset := 0 }
                (BDD.GeneralDegree.Terminal.funnel4)),
    right := BDD.GeneralDegree.MixedPath.split
               { degree := 398,
                 height := 3,
                 tangents := 6696,
                 cones := 666244,
                 blocks := [],
                 tag := BDD.GeneralDegree.GroupTag.tangent,
                 dual := true,
                 offset := 96 }
               { insideTangents := 0, insideCones := 19904, leftOffset := 0 }
               (BDD.GeneralDegree.MixedPath.terminal
                 { degree := 398,
                   height := 2,
                   tangents := 0,
                   cones := 26600,
                   blocks := [],
                   tag := BDD.GeneralDegree.GroupTag.cone,
                   dual := true,
                   offset := 0 }
                 (BDD.GeneralDegree.Terminal.cone)) }

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem checked_pilot_4_398_672940 : pilot_4_398_672940.check pilot_4_398_672940.key [] = true := by
  norm_num [pilot_4_398_672940, RootRecord.check, MixedPath.check, RootStep.check,
    RootKey.wellFormed, RootKey.nominal, InternalStep.check, MixedState.projections,
    MixedState.validBudget, blocksValid, Compatible, HyperplaneBudgets.leftBudget,
    RightSystem.rect, RightSystem.nominal, prefixMargins, Terminal.check,
    replayCapacity, tangentSize, Nat.fast_choose, Nat.descFactorial, Nat.factorial,
    min_def, LocalBlock.shape, LocalBlock.valid, localProjection, checkSquarePacking,
    LocalBlock.squareSlots, LocalBlock.groupedSquareSupported] ; decide +kernel

def pilotBatch13 : List RootRecord := [pilot_4_450_969938, pilot_4_453_989326, pilot_4_608_2378956, pilot_4_398_672940]

theorem checked_pilotBatch13 : checkBatch pilotBatch13 [] = true := by
  simp [pilotBatch13, checkBatch, checked_pilot_4_450_969938, checked_pilot_4_453_989326, checked_pilot_4_608_2378956, checked_pilot_4_398_672940]

theorem replay_pilotBatch13 {mixed root right}
    (rules : RuleSoundness mixed root right) {z : RootRecord} (hz : z ∈ pilotBatch13) :
    root z.key :=
  checkBatch_sound rules (fun _ hm => (List.not_mem_nil hm).elim) checked_pilotBatch13
    (List.mem_map.mpr ⟨z,hz,rfl⟩)

end

end BDD.GeneralDegree
