module

public import BDdGLeanFormalization.GeneralDegree.ReplayBatch
import Mathlib.Tactic

/-! # Reflected pilot batch from the original compressed archive records -/

namespace BDD.GeneralDegree

@[expose] public section

def pilot_4_446_944485 : RootRecord :=
  { key := { degree := 4, height := 446, order := 944485 },
    split := { swap := false,
               inside := 936089,
               outside := 8396,
               blocks := [{ block := BDD.GeneralDegree.LocalBlock.four, count := 63 }],
               leftOffset := 1,
               rightOffset := 524 },
    left := BDD.GeneralDegree.MixedPath.split
              { degree := 4,
                height := 445,
                tangents := 936089,
                cones := 8270,
                blocks := [{ block := BDD.GeneralDegree.LocalBlock.four, count := 63 }],
                tag := BDD.GeneralDegree.GroupTag.enhanced,
                dual := false,
                offset := 1 }
              { insideTangents := 927825, insideCones := 8115, leftOffset := 0 }
              (BDD.GeneralDegree.MixedPath.terminal
                { degree := 4,
                  height := 444,
                  tangents := 927825,
                  cones := 16379,
                  blocks := [],
                  tag := BDD.GeneralDegree.GroupTag.cone,
                  dual := false,
                  offset := 0 }
                (BDD.GeneralDegree.Terminal.funnel4)),
    right := BDD.GeneralDegree.MixedPath.split
               { degree := 446,
                 height := 3,
                 tangents := 8270,
                 cones := 936089,
                 blocks := [{ block := BDD.GeneralDegree.LocalBlock.four, count := 63 }],
                 tag := BDD.GeneralDegree.GroupTag.tangent,
                 dual := true,
                 offset := 524 }
               { insideTangents := 0, insideCones := 24980, leftOffset := 0 }
               (BDD.GeneralDegree.MixedPath.terminal
                 { degree := 446,
                   height := 2,
                   tangents := 0,
                   cones := 33250,
                   blocks := [{ block := BDD.GeneralDegree.LocalBlock.four, count := 63 }],
                   tag := BDD.GeneralDegree.GroupTag.cone,
                   dual := true,
                   offset := 0 }
                 (BDD.GeneralDegree.Terminal.groupedSquare [0])) }

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem checked_pilot_4_446_944485 : pilot_4_446_944485.check pilot_4_446_944485.key [] = true := by
  norm_num [pilot_4_446_944485, RootRecord.check, MixedPath.check, RootStep.check,
    RootKey.wellFormed, RootKey.nominal, InternalStep.check, MixedState.projections,
    MixedState.validBudget, blocksValid, Compatible, HyperplaneBudgets.leftBudget,
    RightSystem.rect, RightSystem.nominal, prefixMargins, Terminal.check,
    replayCapacity, tangentSize, Nat.fast_choose, Nat.descFactorial, Nat.factorial, min_def, LocalBlock.shape, LocalBlock.valid, localProjection,
    checkSquarePacking, LocalBlock.squareSlots, LocalBlock.groupedSquareSupported] ; decide +kernel

def pilot_9_12_2696 : RootRecord :=
  { key := { degree := 9, height := 12, order := 2696 },
    split := { swap := false, inside := 1541, outside := 1155, blocks := [], leftOffset := 0, rightOffset := -66 },
    left := BDD.GeneralDegree.MixedPath.split
              { degree := 9,
                height := 11,
                tangents := 1541,
                cones := 1155,
                blocks := [],
                tag := BDD.GeneralDegree.GroupTag.enhanced,
                dual := false,
                offset := 0 }
              { insideTangents := 792, insideCones := 1097, leftOffset := 0 }
              (BDD.GeneralDegree.MixedPath.split
                { degree := 9,
                  height := 10,
                  tangents := 792,
                  cones := 1846,
                  blocks := [],
                  tag := BDD.GeneralDegree.GroupTag.cone,
                  dual := false,
                  offset := 0 }
                { insideTangents := 335, insideCones := 1658, leftOffset := 0 }
                (BDD.GeneralDegree.MixedPath.split
                  { degree := 9,
                    height := 9,
                    tangents := 335,
                    cones := 2115,
                    blocks := [],
                    tag := BDD.GeneralDegree.GroupTag.cone,
                    dual := false,
                    offset := 0 }
                  { insideTangents := 82, insideCones := 1783, leftOffset := 0 }
                  (BDD.GeneralDegree.MixedPath.terminal
                    { degree := 9,
                      height := 8,
                      tangents := 82,
                      cones := 2036,
                      blocks := [],
                      tag := BDD.GeneralDegree.GroupTag.cone,
                      dual := false,
                      offset := 0 }
                    (BDD.GeneralDegree.Terminal.paired 1348 0 688)))),
    right := BDD.GeneralDegree.MixedPath.split
               { degree := 12,
                 height := 8,
                 tangents := 1155,
                 cones := 1541,
                 blocks := [],
                 tag := BDD.GeneralDegree.GroupTag.tangent,
                 dual := true,
                 offset := -66 }
               { insideTangents := 396, insideCones := 1332, leftOffset := 0 }
               (BDD.GeneralDegree.MixedPath.split
                 { degree := 12,
                   height := 7,
                   tangents := 396,
                   cones := 2091,
                   blocks := [],
                   tag := BDD.GeneralDegree.GroupTag.cone,
                   dual := true,
                   offset := 0 }
                 { insideTangents := 70, insideCones := 1596, leftOffset := 0 }
                 (BDD.GeneralDegree.MixedPath.terminal
                   { degree := 12,
                     height := 6,
                     tangents := 70,
                     cones := 1922,
                     blocks := [],
                     tag := BDD.GeneralDegree.GroupTag.cone,
                     dual := true,
                     offset := 0 }
                   (BDD.GeneralDegree.Terminal.paired 961 2 957))) }

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem checked_pilot_9_12_2696 : pilot_9_12_2696.check pilot_9_12_2696.key [] = true := by
  norm_num [pilot_9_12_2696, RootRecord.check, MixedPath.check, RootStep.check,
    RootKey.wellFormed, RootKey.nominal, InternalStep.check, MixedState.projections,
    MixedState.validBudget, blocksValid, Compatible, HyperplaneBudgets.leftBudget,
    RightSystem.rect, RightSystem.nominal, prefixMargins, Terminal.check,
    replayCapacity, tangentSize, Nat.fast_choose, Nat.descFactorial, Nat.factorial, min_def] ; decide +kernel

def pilot_11_12_10166 : RootRecord :=
  { key := { degree := 11, height := 12, order := 10166 },
    split := { swap := false, inside := 5304, outside := 4862, blocks := [], leftOffset := 0, rightOffset := 0 },
    left := BDD.GeneralDegree.MixedPath.split
              { degree := 11,
                height := 11,
                tangents := 5304,
                cones := 4862,
                blocks := [],
                tag := BDD.GeneralDegree.GroupTag.enhanced,
                dual := false,
                offset := 0 }
              { insideTangents := 2410, insideCones := 4852, leftOffset := 0 }
              (BDD.GeneralDegree.MixedPath.split
                { degree := 11,
                  height := 10,
                  tangents := 2410,
                  cones := 7746,
                  blocks := [],
                  tag := BDD.GeneralDegree.GroupTag.cone,
                  dual := false,
                  offset := 0 }
                { insideTangents := 738, insideCones := 7744, leftOffset := 0 }
                (BDD.GeneralDegree.MixedPath.terminal
                  { degree := 11,
                    height := 9,
                    tangents := 738,
                    cones := 9416,
                    blocks := [],
                    tag := BDD.GeneralDegree.GroupTag.cone,
                    dual := false,
                    offset := 0 }
                  (BDD.GeneralDegree.Terminal.paired 7660 0 1756))),
    right := BDD.GeneralDegree.MixedPath.split
               { degree := 12,
                 height := 10,
                 tangents := 4862,
                 cones := 5304,
                 blocks := [],
                 tag := BDD.GeneralDegree.GroupTag.tangent,
                 dual := true,
                 offset := 0 }
               { insideTangents := 1950, insideCones := 5226, leftOffset := 0 }
               (BDD.GeneralDegree.MixedPath.split
                 { degree := 12,
                   height := 9,
                   tangents := 1950,
                   cones := 8138,
                   blocks := [],
                   tag := BDD.GeneralDegree.GroupTag.cone,
                   dual := true,
                   offset := 0 }
                 { insideTangents := 402, insideCones := 8116, leftOffset := 0 }
                 (BDD.GeneralDegree.MixedPath.terminal
                   { degree := 12,
                     height := 8,
                     tangents := 402,
                     cones := 9664,
                     blocks := [],
                     tag := BDD.GeneralDegree.GroupTag.cone,
                     dual := true,
                     offset := 0 }
                   (BDD.GeneralDegree.Terminal.paired 5896 4 3760))) }

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem checked_pilot_11_12_10166 : pilot_11_12_10166.check pilot_11_12_10166.key [] = true := by
  norm_num [pilot_11_12_10166, RootRecord.check, MixedPath.check, RootStep.check,
    RootKey.wellFormed, RootKey.nominal, InternalStep.check, MixedState.projections,
    MixedState.validBudget, blocksValid, Compatible, HyperplaneBudgets.leftBudget,
    RightSystem.rect, RightSystem.nominal, prefixMargins, Terminal.check,
    replayCapacity, tangentSize, Nat.fast_choose, Nat.descFactorial, Nat.factorial, min_def] ; decide +kernel

def pilot_4_393_648096 : RootRecord :=
  { key := { degree := 4, height := 393, order := 648096 },
    split := { swap := false, inside := 641566, outside := 6530, blocks := [], leftOffset := 609, rightOffset := 84 },
    left := BDD.GeneralDegree.MixedPath.split
              { degree := 4,
                height := 392,
                tangents := 641566,
                cones := 6530,
                blocks := [],
                tag := BDD.GeneralDegree.GroupTag.enhanced,
                dual := false,
                offset := 609 }
              { insideTangents := 635138, insideCones := 6322, leftOffset := 0 }
              (BDD.GeneralDegree.MixedPath.terminal
                { degree := 4,
                  height := 391,
                  tangents := 635138,
                  cones := 12750,
                  blocks := [],
                  tag := BDD.GeneralDegree.GroupTag.cone,
                  dual := false,
                  offset := 0 }
                (BDD.GeneralDegree.Terminal.funnel4)),
    right := BDD.GeneralDegree.MixedPath.split
               { degree := 393,
                 height := 3,
                 tangents := 6530,
                 cones := 641566,
                 blocks := [],
                 tag := BDD.GeneralDegree.GroupTag.tangent,
                 dual := true,
                 offset := 84 }
               { insideTangents := 1, insideCones := 19147, leftOffset := 0 }
               (BDD.GeneralDegree.MixedPath.terminal
                 { degree := 393,
                   height := 2,
                   tangents := 1,
                   cones := 25676,
                   blocks := [],
                   tag := BDD.GeneralDegree.GroupTag.cone,
                   dual := true,
                   offset := 0 }
                 (BDD.GeneralDegree.Terminal.square)) }

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem checked_pilot_4_393_648096 : pilot_4_393_648096.check pilot_4_393_648096.key [] = true := by
  norm_num [pilot_4_393_648096, RootRecord.check, MixedPath.check, RootStep.check,
    RootKey.wellFormed, RootKey.nominal, InternalStep.check, MixedState.projections,
    MixedState.validBudget, blocksValid, Compatible, HyperplaneBudgets.leftBudget,
    RightSystem.rect, RightSystem.nominal, prefixMargins, Terminal.check,
    replayCapacity, tangentSize, Nat.fast_choose, Nat.descFactorial, Nat.factorial, min_def] ; decide +kernel

def pilotBatch12 : List RootRecord := [pilot_4_446_944485, pilot_9_12_2696, pilot_11_12_10166, pilot_4_393_648096]

theorem checked_pilotBatch12 : checkBatch pilotBatch12 [] = true := by
  simp [checkBatch, pilotBatch12, checked_pilot_4_446_944485, checked_pilot_9_12_2696, checked_pilot_11_12_10166, checked_pilot_4_393_648096]

theorem replay_pilotBatch12 {K : Type*} [Field K]
    {mixed : MixedState → Prop} {right : MixedState → InternalStep → RightSystem → Prop}
    (rules : RuleSoundness mixed (AchievesRoot K) right) :
    ∀ key ∈ pilotBatch12.map RootRecord.key, AchievesRoot K key :=
  (RankChunk.ofBatch rules (fun _ h => (List.not_mem_nil h).elim) checked_pilotBatch12).sound

end

end BDD.GeneralDegree
