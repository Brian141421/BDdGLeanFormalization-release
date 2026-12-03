module

public import BDdGLeanFormalization.GeneralDegree.FiniteReplay
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.DirectQuarticPilots
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.FourQuarticReplay
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.Gr57RightReplay
import all BDdGLeanFormalization.GeneralDegree.Replay
import all Mathlib.Data.List.Sort

/-! The historical pilot and its independent quartic predecessor. -/

namespace BDD.GeneralDegree.CubicAlternative

open Multiway PacketData PacketData.Floor57 ExteriorSquare

@[expose] public section

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

/-- Literal plans from the route for `(4,43,1031)` in
`packet21r/Final38TangentChainsWitnesses.jsonl.gz`. -/
private def quarticPredecessorPlans : Array PlanLiteral := #[
  { sourceId := 0, spec := ⟨43, 76, 38, 0, []⟩, rule := .seed, seed := some 26 },
  { sourceId := 0, spec := ⟨43, 68, 38, 426, [⟨.radials, 86, 2, 2, [2, 4, 2, 2]⟩, ⟨.radials, 188, 1, 4, [4, 24, 2, 6]⟩]⟩, rule := .frozenPrefix, H := 43, t := 76, used := 10146, child := some 0 },
  { sourceId := 0, spec := ⟨44, 68, 38, 643, [⟨.radials, 88, 2, 2, [2, 4, 2, 2]⟩, ⟨.radials, 192, 1, 4, [4, 24, 2, 6]⟩]⟩, rule := .peel, x := 217, child := some 1, leftRank := 12067, rightRank := 901 },
  { sourceId := 0, spec := ⟨45, 68, 38, 875, [⟨.radials, 90, 2, 2, [2, 4, 2, 2]⟩, ⟨.radials, 196, 1, 4, [4, 24, 2, 6]⟩]⟩, rule := .peel, x := 232, child := some 2, leftRank := 13200, rightRank := 946 },
  { sourceId := 0, spec := ⟨42, 55, 74, 392, []⟩, rule := .prefix, base := .seed, H := 42, t := 55, used := 9450, extension := [[4, 392, 11018, 118, 108]], seed := some 24 },
  { sourceId := 0, spec := ⟨43, 55, 74, 599, []⟩, rule := .peel, x := 207, child := some 4, quotient := 42 },
  { sourceId := 0, spec := ⟨44, 55, 74, 820, []⟩, rule := .peel, x := 221, child := some 5, quotient := 43 },
  { sourceId := 0, spec := ⟨41, 50, 78, 362, []⟩, rule := .prefix, base := .seed, H := 41, t := 50, used := 8792, extension := [[4, 362, 10240, 115, 75]], seed := some 24 },
  { sourceId := 0, spec := ⟨42, 50, 78, 559, []⟩, rule := .peel, x := 197, child := some 7, quotient := 41 },
  { sourceId := 0, spec := ⟨43, 50, 78, 770, []⟩, rule := .peel, x := 211, child := some 8, quotient := 42 },
  { sourceId := 0, spec := ⟨40, 68, 15, 315, []⟩, rule := .prefix, base := .absorb, H := 40, t := 68, used := 8186 },
  { sourceId := 0, spec := ⟨41, 68, 15, 502, []⟩, rule := .peel, x := 187, child := some 10 },
  { sourceId := 0, spec := ⟨42, 68, 15, 702, []⟩, rule := .peel, x := 200, child := some 11 },
  { sourceId := 0, spec := ⟨39, 56, 40, 279, []⟩, rule := .prefix, base := .seed, H := 39, t := 56, used := 7584, extension := [[4, 279, 8700, 109, 112]], seed := some 22 },
  { sourceId := 0, spec := ⟨40, 56, 40, 456, []⟩, rule := .peel, x := 177, child := some 13, quotient := 39 },
  { sourceId := 0, spec := ⟨41, 56, 40, 646, []⟩, rule := .peel, x := 190, child := some 14, quotient := 40 },
  { sourceId := 0, spec := ⟨38, 54, 36, 243, []⟩, rule := .prefix, base := .seed, H := 38, t := 54, used := 7020, extension := [[4, 243, 7992, 106, 126]], seed := some 20 },
  { sourceId := 0, spec := ⟨39, 54, 36, 411, []⟩, rule := .peel, x := 168, child := some 16, quotient := 38 },
  { sourceId := 0, spec := ⟨40, 54, 36, 592, []⟩, rule := .peel, x := 181, child := some 17, quotient := 39 },
  { sourceId := 0, spec := ⟨37, 61, 6, 201, []⟩, rule := .prefix, base := .absorb, H := 37, t := 61, used := 6493 },
  { sourceId := 0, spec := ⟨38, 61, 6, 360, []⟩, rule := .peel, x := 159, child := some 19 },
  { sourceId := 0, spec := ⟨39, 61, 6, 531, []⟩, rule := .peel, x := 171, child := some 20 },
  { sourceId := 0, spec := ⟨37, 41, 55, 328, []⟩, rule := .prefix, base := .seed, H := 37, t := 41, used := 6148, extension := [[4, 328, 7460, 103, 1]], seed := some 20 },
  { sourceId := 0, spec := ⟨38, 41, 55, 490, []⟩, rule := .peel, x := 162, child := some 22, quotient := 37 },
  { sourceId := 0, spec := ⟨35, 31, 75, 163, []⟩, rule := .prefix, base := .seed, H := 35, t := 31, used := 5482, extension := [[4, 163, 6134, 97, 120]], seed := some 18 },
  { sourceId := 0, spec := ⟨36, 31, 75, 305, []⟩, rule := .peel, x := 142, child := some 24, quotient := 35 },
  { sourceId := 0, spec := ⟨37, 31, 75, 459, []⟩, rule := .peel, x := 154, child := some 25, quotient := 36 },
  { sourceId := 0, spec := ⟨34, 52, 5, 130, []⟩, rule := .prefix, base := .absorb, H := 34, t := 52, used := 5048 },
  { sourceId := 0, spec := ⟨35, 52, 5, 263, []⟩, rule := .peel, x := 133, child := some 27 },
  { sourceId := 0, spec := ⟨36, 52, 5, 407, []⟩, rule := .peel, x := 144, child := some 28 },
  { sourceId := 0, spec := ⟨34, 47, 11, 224, []⟩, rule := .prefix, base := .absorb, H := 34, t := 47, used := 4770 },
  { sourceId := 0, spec := ⟨35, 47, 11, 360, []⟩, rule := .peel, x := 136, child := some 30 },
  { sourceId := 0, spec := ⟨33, 19, 84, 212, []⟩, rule := .prefix, base := .seed, H := 33, t := 19, used := 4333, extension := [[4, 212, 5181, 91, 2]], seed := some 16 },
  { sourceId := 0, spec := ⟨34, 19, 84, 341, []⟩, rule := .peel, x := 129, child := some 32, quotient := 33 },
  { sourceId := 0, spec := ⟨32, 41, 12, 180, []⟩, rule := .prefix, base := .absorb, H := 32, t := 41, used := 3968 },
  { sourceId := 0, spec := ⟨33, 41, 12, 300, []⟩, rule := .peel, x := 120, child := some 34 },
  { sourceId := 0, spec := ⟨31, 39, 10, 149, []⟩, rule := .prefix, base := .absorb, H := 31, t := 39, used := 3605 },
  { sourceId := 0, spec := ⟨32, 39, 10, 261, []⟩, rule := .peel, x := 112, child := some 36 },
  { sourceId := 0, spec := ⟨30, 16, 69, 139, []⟩, rule := .prefix, base := .seed, H := 30, t := 16, used := 3244, extension := [[4, 139, 3800, 82, 14]], seed := some 16 },
  { sourceId := 0, spec := ⟨31, 16, 69, 245, []⟩, rule := .peel, x := 106, child := some 38, quotient := 30 },
  { sourceId := 0, spec := ⟨29, 29, 24, 118, []⟩, rule := .prefix, base := .seed, H := 29, t := 29, used := 2939, extension := [[4, 118, 3411, 79, 6]], seed := some 15 },
  { sourceId := 0, spec := ⟨30, 29, 24, 216, []⟩, rule := .peel, x := 98, child := some 40, quotient := 29 },
  { sourceId := 0, spec := ⟨27, 21, 40, 22, []⟩, rule := .prefix, base := .seed, H := 27, t := 21, used := 2533, extension := [[4, 22, 2621, 73, 85]], seed := some 14 },
  { sourceId := 0, spec := ⟨28, 21, 40, 104, []⟩, rule := .peel, x := 82, child := some 42, quotient := 27 },
  { sourceId := 0, spec := ⟨29, 21, 40, 195, []⟩, rule := .peel, x := 91, child := some 43, quotient := 28 },
  { sourceId := 0, spec := ⟨26, 20, 36, 14, []⟩, rule := .prefix, base := .seed, H := 26, t := 20, used := 2264, extension := [[4, 14, 2320, 70, 70]], seed := some 12 },
  { sourceId := 0, spec := ⟨27, 20, 36, 90, []⟩, rule := .peel, x := 76, child := some 45, quotient := 26 },
  { sourceId := 0, spec := ⟨28, 20, 36, 175, []⟩, rule := .peel, x := 85, child := some 46, quotient := 27 },
  { sourceId := 0, spec := ⟨25, 25, 15, 2, []⟩, rule := .prefix, base := .seed, H := 25, t := 25, used := 2020, extension := [[4, 2, 2028, 67, 71]], seed := some 11 },
  { sourceId := 0, spec := ⟨26, 25, 15, 72, []⟩, rule := .peel, x := 70, child := some 48, quotient := 25 },
  { sourceId := 0, spec := ⟨27, 25, 15, 150, []⟩, rule := .peel, x := 78, child := some 49, quotient := 26 },
  { sourceId := 0, spec := ⟨24, 12, 46, 2, []⟩, rule := .prefix, base := .seed, H := 24, t := 12, used := 1780, extension := [[4, 2, 1788, 64, 44]], seed := some 10 },
  { sourceId := 0, spec := ⟨25, 12, 46, 66, []⟩, rule := .peel, x := 64, child := some 51, quotient := 24 },
  { sourceId := 0, spec := ⟨26, 12, 46, 138, []⟩, rule := .peel, x := 72, child := some 52, quotient := 25 },
  { sourceId := 0, spec := ⟨23, 6, 57, 6, []⟩, rule := .prefix, base := .seed, H := 23, t := 6, used := 1563, extension := [[4, 6, 1587, 61, 1]], seed := some 9 },
  { sourceId := 0, spec := ⟨24, 6, 57, 65, []⟩, rule := .peel, x := 59, child := some 54, quotient := 23 },
  { sourceId := 0, spec := ⟨25, 6, 57, 132, []⟩, rule := .peel, x := 67, child := some 55, quotient := 24 },
  { sourceId := 0, spec := ⟨22, 20, 11, 0, []⟩, rule := .prefix, base := .seed, H := 22, t := 20, used := 1380, seed := some 8 },
  { sourceId := 0, spec := ⟨23, 20, 11, 52, []⟩, rule := .peel, x := 52, child := some 57, quotient := 22 },
  { sourceId := 0, spec := ⟨24, 20, 11, 112, []⟩, rule := .peel, x := 60, child := some 58, quotient := 23 },
  { sourceId := 0, spec := ⟨21, 17, 14, 0, []⟩, rule := .prefix, base := .seed, H := 21, t := 17, used := 1201, seed := some 7 },
  { sourceId := 0, spec := ⟨22, 17, 14, 40, []⟩, rule := .peel, x := 40, child := some 60, quotient := 21 },
  { sourceId := 0, spec := ⟨23, 17, 14, 95, []⟩, rule := .peel, x := 55, child := some 61, quotient := 22 },
  { sourceId := 0, spec := ⟨20, 19, 3, 0, []⟩, rule := .prefix, base := .seed, H := 20, t := 19, used := 1042, seed := some 6 },
  { sourceId := 0, spec := ⟨21, 19, 3, 26, []⟩, rule := .peel, x := 26, child := some 63, quotient := 20 },
  { sourceId := 0, spec := ⟨22, 19, 3, 76, []⟩, rule := .peel, x := 50, child := some 64, quotient := 21 },
  { sourceId := 0, spec := ⟨19, 13, 15, 0, []⟩, rule := .prefix, base := .seed, H := 19, t := 13, used := 892, seed := some 5 },
  { sourceId := 0, spec := ⟨20, 13, 15, 18, []⟩, rule := .peel, x := 18, child := some 66, quotient := 19 },
  { sourceId := 0, spec := ⟨21, 13, 15, 63, []⟩, rule := .peel, x := 45, child := some 67, quotient := 20 },
  { sourceId := 0, spec := ⟨18, 12, 13, 0, []⟩, rule := .prefix, base := .seed, H := 18, t := 12, used := 760, seed := some 3 },
  { sourceId := 0, spec := ⟨19, 12, 13, 11, []⟩, rule := .peel, x := 11, child := some 69, quotient := 18 },
  { sourceId := 0, spec := ⟨20, 12, 13, 51, []⟩, rule := .peel, x := 40, child := some 70, quotient := 19 },
  { sourceId := 0, spec := ⟨18, 15, 0, 0, []⟩, rule := .prefix, base := .absorb, H := 18, t := 15, used := 690 },
  { sourceId := 0, spec := ⟨19, 15, 0, 36, []⟩, rule := .peel, x := 36, child := some 72 },
  { sourceId := 0, spec := ⟨17, 11, 7, 0, []⟩, rule := .prefix, base := .seed, H := 17, t := 11, used := 578, seed := some 2 },
  { sourceId := 0, spec := ⟨18, 11, 7, 25, []⟩, rule := .peel, x := 25, child := some 74, quotient := 17 },
  { sourceId := 0, spec := ⟨16, 11, 3, 0, []⟩, rule := .prefix, base := .absorb, H := 16, t := 11, used := 482 },
  { sourceId := 0, spec := ⟨17, 11, 3, 14, []⟩, rule := .peel, x := 14, child := some 76 },
  { sourceId := 0, spec := ⟨15, 1, 27, 0, []⟩, rule := .prefix, base := .seed, H := 15, t := 1, used := 388, seed := some 0 },
  { sourceId := 0, spec := ⟨16, 1, 27, 13, []⟩, rule := .peel, x := 13, child := some 78, quotient := 15 },
  { sourceId := 0, spec := ⟨14, 8, 4, 0, []⟩, rule := .prefix, base := .seed, H := 14, t := 8, used := 320, seed := some 1 },
  { sourceId := 0, spec := ⟨15, 8, 4, 5, []⟩, rule := .peel, x := 5, child := some 80, quotient := 14 },
  { sourceId := 0, spec := ⟨14, 5, 9, 0, []⟩, rule := .prefix, base := .seed, H := 14, t := 5, used := 278, seed := some 1 },
  { sourceId := 0, spec := ⟨42, 80, 8, 260, []⟩, rule := .prefix, base := .absorb, H := 42, t := 80, used := 9760 },
  { sourceId := 0, spec := ⟨43, 80, 4, 365, [⟨.tangentGroup, 460, 1, 9, [4, 24, 2, 6]⟩]⟩, rule := .commonLine, x := 105, child := some 83, group := some 0, removed := 4, quotient := 34, leftRank := 10905, rightRank := 859 },
  { sourceId := 0, spec := ⟨44, 80, 2, 527, [⟨.tangentGroup, 244, 1, 5, [2, 4, 2, 2]⟩, ⟨.tangentGroup, 472, 1, 9, [4, 24, 2, 6]⟩]⟩, rule := .commonLine, x := 162, allocation := [0, 0, 8, 0], child := some 84, group := some 0, removed := 2, quotient := 39, leftRank := 11926, rightRank := 902 },
  { sourceId := 0, spec := ⟨45, 80, 0, 701, [⟨.tangentGroup, 250, 2, 5, [2, 4, 2, 2]⟩, ⟨.tangentGroup, 484, 1, 9, [4, 24, 2, 6]⟩]⟩, rule := .commonLine, x := 174, allocation := [0, 0, 2, 0, 1, 0, 8, 0], child := some 85, group := some 0, removed := 2, quotient := 40, leftRank := 13002, rightRank := 946 }
]

private def quarticPredecessor : RootLiteral where
  key := ⟨4, 43, 1031⟩
  step := ⟨false, 943, 88, [⟨.four, 2⟩, ⟨.multi 4, 1⟩], -2, 0⟩
  leftPath := .split ⟨4, 42, 943, 80, [⟨.four, 2⟩, ⟨.multi 4, 1⟩], .enhanced, false, -2⟩ ⟨875, 42, 0⟩
    (.split ⟨4, 41, 875, 110, [], .cone, false, 0⟩ ⟨820, 36, 0⟩
    (.split ⟨4, 40, 820, 91, [], .cone, false, 0⟩ ⟨770, 13, 0⟩
    (.split ⟨4, 39, 770, 63, [], .cone, false, 0⟩ ⟨702, 48, 0⟩
    (.split ⟨4, 38, 702, 116, [], .cone, false, 0⟩ ⟨646, 76, 0⟩
    (.split ⟨4, 37, 646, 132, [], .cone, false, 0⟩ ⟨592, 96, 0⟩
    (.split ⟨4, 36, 592, 150, [], .cone, false, 0⟩ ⟨531, 144, 0⟩
    (.split ⟨4, 35, 531, 205, [], .cone, false, 0⟩ ⟨490, 150, 0⟩
    (.split ⟨4, 34, 490, 191, [], .cone, false, 0⟩ ⟨459, 116, 0⟩
    (.split ⟨4, 33, 459, 147, [], .cone, false, 0⟩ ⟨407, 142, 0⟩
    (.split ⟨4, 32, 407, 194, [], .cone, false, 0⟩ ⟨360, 183, 0⟩
    (.split ⟨4, 31, 360, 230, [], .cone, false, 0⟩ ⟨341, 146, 0⟩
    (.split ⟨4, 30, 341, 165, [], .cone, false, 0⟩ ⟨300, 153, 0⟩
    (.split ⟨4, 29, 300, 194, [], .cone, false, 0⟩ ⟨261, 184, 0⟩
    (.split ⟨4, 28, 261, 223, [], .cone, false, 0⟩ ⟨245, 154, 0⟩
    (.split ⟨4, 27, 245, 170, [], .cone, false, 0⟩ ⟨216, 146, 0⟩
    (.split ⟨4, 26, 216, 175, [], .cone, false, 0⟩ ⟨195, 135, 0⟩
    (.split ⟨4, 25, 195, 156, [], .cone, false, 0⟩ ⟨175, 120, 0⟩
    (.split ⟨4, 24, 175, 140, [], .cone, false, 0⟩ ⟨150, 125, 0⟩
    (.split ⟨4, 23, 150, 150, [], .cone, false, 0⟩ ⟨138, 104, 0⟩
    (.split ⟨4, 22, 138, 116, [], .cone, false, 0⟩ ⟨132, 59, 0⟩
    (.split ⟨4, 21, 132, 65, [], .cone, false, 0⟩ ⟨112, 54, 0⟩
    (.split ⟨4, 20, 112, 74, [], .cone, false, 0⟩ ⟨95, 60, 0⟩
    (.split ⟨4, 19, 95, 77, [], .cone, false, 0⟩ ⟨76, 74, 0⟩
    (.split ⟨4, 18, 76, 93, [], .cone, false, 0⟩ ⟨63, 78, 0⟩
    (.split ⟨4, 17, 63, 91, [], .cone, false, 0⟩ ⟨51, 78, 0⟩
    (.split ⟨4, 16, 51, 90, [], .cone, false, 0⟩ ⟨36, 90, 0⟩
    (.split ⟨4, 15, 36, 105, [], .cone, false, 0⟩ ⟨25, 98, 0⟩
    (.split ⟨4, 14, 25, 109, [], .cone, false, 0⟩ ⟨14, 106, 0⟩
    (.split ⟨4, 13, 14, 117, [], .cone, false, 0⟩ ⟨13, 90, 0⟩
    (.split ⟨4, 12, 13, 91, [], .cone, false, 0⟩ ⟨5, 87, 0⟩
    (.terminal ⟨4, 11, 5, 95, [], .cone, false, 0⟩ (.paired 86 0 9))))))))))))))))))))))))))))))))
  rightPath := .split ⟨43, 3, 80, 943, [⟨.four, 2⟩, ⟨.multi 4, 1⟩], .tangent, true, 0⟩ ⟨0, 242, 0⟩
    (.terminal ⟨43, 2, 0, 322, [⟨.four, 2⟩, ⟨.multi 4, 1⟩], .cone, true, 0⟩ (.groupedSquare [2, 0]))
  target := 0
  links := [⟨true, 0, false, 3⟩, ⟨true, 1, false, 6⟩, ⟨true, 2, false, 9⟩, ⟨true, 3, false, 12⟩, ⟨true, 4, false, 15⟩, ⟨true, 5, false, 18⟩, ⟨true, 6, false, 21⟩, ⟨true, 7, false, 23⟩, ⟨true, 8, false, 26⟩, ⟨true, 9, false, 29⟩, ⟨true, 10, false, 31⟩, ⟨true, 11, false, 33⟩, ⟨true, 12, false, 35⟩, ⟨true, 13, false, 37⟩, ⟨true, 14, false, 39⟩, ⟨true, 15, false, 41⟩, ⟨true, 16, false, 44⟩, ⟨true, 17, false, 47⟩, ⟨true, 18, false, 50⟩, ⟨true, 19, false, 53⟩, ⟨true, 20, false, 56⟩, ⟨true, 21, false, 59⟩, ⟨true, 22, false, 62⟩, ⟨true, 23, false, 65⟩, ⟨true, 24, false, 68⟩, ⟨true, 25, false, 71⟩, ⟨true, 26, false, 73⟩, ⟨true, 27, false, 75⟩, ⟨true, 28, false, 77⟩, ⟨true, 29, false, 79⟩, ⟨true, 30, false, 81⟩, ⟨true, 31, true, 82⟩, ⟨false, 0, false, 86⟩]
  quarticNodes := []

private theorem quarticPredecessor_checked :
    (FiniteRoute.ordinary quarticPredecessor).check quarticPredecessorPlans = true := by
  decide +kernel

/-- The remaining sibling and right suffix are checked with the existing
rectangular replay. -/
private def historicalPilotLeft : MixedPath :=
  .split ⟨5, 45, 9172, 994, [⟨.multi 3, 1⟩], .enhanced, false, -14⟩ ⟨8244, 960, 0⟩
    (.split ⟨5, 44, 8244, 1888, [], .cone, false, 0⟩ ⟨7370, 1862, 0⟩
    (.split ⟨5, 43, 7370, 2736, [], .cone, false, 0⟩ ⟨6579, 2599, 0⟩
    (.split ⟨5, 42, 6579, 3390, [], .cone, false, 0⟩ ⟨5817, 3344, 0⟩
    (.split ⟨5, 41, 5817, 4106, [], .cone, false, 0⟩ ⟨5125, 3982, 0⟩
    (.split ⟨5, 40, 5125, 4674, [], .cone, false, 0⟩ ⟨4458, 4639, 0⟩
    (.split ⟨5, 39, 4458, 5306, [], .cone, false, 0⟩ ⟨3861, 5176, 0⟩
    (.split ⟨5, 38, 3861, 5773, [], .cone, false, 0⟩ ⟨3287, 5723, 0⟩
    (.split ⟨5, 37, 3287, 6297, [], .cone, false, 0⟩ ⟨2775, 6167, 0⟩
    (.split ⟨5, 36, 2775, 6679, [], .cone, false, 0⟩ ⟨2295, 6578, 0⟩
    (.split ⟨5, 35, 2295, 7058, [], .cone, false, 0⟩ ⟨1862, 6920, 0⟩
    (.split ⟨5, 34, 1862, 7353, [], .cone, false, 0⟩ ⟨1462, 7225, 0⟩
    (.split ⟨5, 33, 1462, 7625, [], .cone, false, 0⟩ ⟨1122, 7395, 0⟩
    (.split ⟨5, 32, 1122, 7735, [], .cone, false, 0⟩ ⟨800, 7559, 0⟩
    (.split ⟨5, 31, 800, 7881, [], .cone, false, 0⟩ ⟨527, 7632, 0⟩
    (.split ⟨5, 30, 527, 7905, [], .cone, false, 0⟩ ⟨276, 7681, 0⟩
    (.split ⟨5, 29, 276, 7932, [], .cone, false, 0⟩ ⟨58, 7684, 0⟩
    (.terminal ⟨5, 28, 58, 7902, [], .cone, false, 0⟩ (.paired 7134 0 768))))))))))))))))))

private def historicalPilotRightSuffix : MixedPath :=
  .split ⟨46, 3, 0, 4603, [⟨.multi 3, 1⟩], .cone, true, 0⟩ ⟨0,376,0⟩
    (.terminal ⟨46, 2, 0, 376, [], .cone, true, 0⟩ .cone)

/-- The literal historical lower critical order uses only the established
finite computational assertions. All replay checks are evaluated in Lean. -/
theorem historical_quartic_root_5_46_10169 (K : Type*) [Field K] [CharZero K]
    (compute : ExtendedComputeOK) : AchievesRoot K ⟨5,46,10169⟩ := by
  have previous : AchievesRoot K ⟨4,43,1031⟩ :=
    FiniteRoute.sound compute quarticPredecessor_checked
  have left := MixedPath.sound_correlated_full_rectangular_closed (K := K) (p := historicalPilotLeft)
    compute.original (by decide +kernel) (by decide +kernel)
  have tail := MixedPath.sound_correlated_full_rectangular_closed (K := K) (p := historicalPilotRightSuffix)
    compute.original (by decide +kernel) (by decide +kernel)
  have right := quartic_marked_signed_5_46_10169 K previous tail
  exact RootStep.sound_correlated (key := ⟨5,46,10169⟩)
    (step := ⟨false,9172,997,[⟨.multi 3,1⟩],-14,-7⟩) (by decide +kernel) left right

/-- Literal plans from the route for `(4,44,1099)` in
`packet21r/Final141ForwardChainWitnesses.jsonl.gz`. -/
private def quarticPredecessorPlans2 : Array PlanLiteral := #[
  { sourceId := 0, spec := ⟨44, 67, 70, 0, []⟩, rule := .seed, seed := some 24 },
  { sourceId := 0, spec := ⟨44, 61, 70, 474, [⟨.radials, 312, 1, 6, [6, 60, 2, 10]⟩]⟩, rule := .frozenPrefix, H := 44, t := 67, used := 10816, child := some 0 },
  { sourceId := 0, spec := ⟨45, 61, 70, 703, [⟨.radials, 318, 1, 6, [6, 60, 2, 10]⟩]⟩, rule := .peel, x := 229, child := some 1, leftRank := 12941, rightRank := 946 },
  { sourceId := 0, spec := ⟨46, 61, 70, 946, [⟨.radials, 324, 1, 6, [6, 60, 2, 10]⟩]⟩, rule := .peel, x := 243, child := some 2, leftRank := 14130, rightRank := 988 },
  { sourceId := 0, spec := ⟨43, 71, 38, 427, []⟩, rule := .prefix, base := .seed, H := 43, t := 71, used := 10149, extension := [[4, 427, 11857, 121, 121]], seed := some 26 },
  { sourceId := 0, spec := ⟨44, 71, 38, 644, []⟩, rule := .peel, x := 217, child := some 4, quotient := 43 },
  { sourceId := 0, spec := ⟨45, 71, 38, 875, []⟩, rule := .peel, x := 231, child := some 5, quotient := 44 },
  { sourceId := 0, spec := ⟨42, 55, 74, 392, []⟩, rule := .prefix, base := .seed, H := 42, t := 55, used := 9450, extension := [[4, 392, 11018, 118, 108]], seed := some 24 },
  { sourceId := 0, spec := ⟨43, 55, 74, 599, []⟩, rule := .peel, x := 207, child := some 7, quotient := 42 },
  { sourceId := 0, spec := ⟨44, 55, 74, 820, []⟩, rule := .peel, x := 221, child := some 8, quotient := 43 },
  { sourceId := 0, spec := ⟨41, 50, 78, 362, []⟩, rule := .prefix, base := .seed, H := 41, t := 50, used := 8792, extension := [[4, 362, 10240, 115, 75]], seed := some 24 },
  { sourceId := 0, spec := ⟨42, 50, 78, 559, []⟩, rule := .peel, x := 197, child := some 10, quotient := 41 },
  { sourceId := 0, spec := ⟨43, 50, 78, 770, []⟩, rule := .peel, x := 211, child := some 11, quotient := 42 },
  { sourceId := 0, spec := ⟨40, 68, 15, 315, []⟩, rule := .prefix, base := .absorb, H := 40, t := 68, used := 8186 },
  { sourceId := 0, spec := ⟨41, 68, 15, 502, []⟩, rule := .peel, x := 187, child := some 13 },
  { sourceId := 0, spec := ⟨42, 68, 15, 702, []⟩, rule := .peel, x := 200, child := some 14 },
  { sourceId := 0, spec := ⟨39, 56, 40, 279, []⟩, rule := .prefix, base := .seed, H := 39, t := 56, used := 7584, extension := [[4, 279, 8700, 109, 112]], seed := some 22 },
  { sourceId := 0, spec := ⟨40, 56, 40, 456, []⟩, rule := .peel, x := 177, child := some 16, quotient := 39 },
  { sourceId := 0, spec := ⟨41, 56, 40, 646, []⟩, rule := .peel, x := 190, child := some 17, quotient := 40 },
  { sourceId := 0, spec := ⟨38, 54, 36, 243, []⟩, rule := .prefix, base := .seed, H := 38, t := 54, used := 7020, extension := [[4, 243, 7992, 106, 126]], seed := some 20 },
  { sourceId := 0, spec := ⟨39, 54, 36, 411, []⟩, rule := .peel, x := 168, child := some 19, quotient := 38 },
  { sourceId := 0, spec := ⟨40, 54, 36, 592, []⟩, rule := .peel, x := 181, child := some 20, quotient := 39 },
  { sourceId := 0, spec := ⟨37, 61, 6, 201, []⟩, rule := .prefix, base := .absorb, H := 37, t := 61, used := 6493 },
  { sourceId := 0, spec := ⟨38, 61, 6, 360, []⟩, rule := .peel, x := 159, child := some 22 },
  { sourceId := 0, spec := ⟨39, 61, 6, 531, []⟩, rule := .peel, x := 171, child := some 23 },
  { sourceId := 0, spec := ⟨37, 41, 55, 328, []⟩, rule := .prefix, base := .seed, H := 37, t := 41, used := 6148, extension := [[4, 328, 7460, 103, 1]], seed := some 20 },
  { sourceId := 0, spec := ⟨38, 41, 55, 490, []⟩, rule := .peel, x := 162, child := some 25, quotient := 37 },
  { sourceId := 0, spec := ⟨35, 31, 75, 163, []⟩, rule := .prefix, base := .seed, H := 35, t := 31, used := 5482, extension := [[4, 163, 6134, 97, 120]], seed := some 18 },
  { sourceId := 0, spec := ⟨36, 31, 75, 305, []⟩, rule := .peel, x := 142, child := some 27, quotient := 35 },
  { sourceId := 0, spec := ⟨37, 31, 75, 459, []⟩, rule := .peel, x := 154, child := some 28, quotient := 36 },
  { sourceId := 0, spec := ⟨34, 52, 5, 130, []⟩, rule := .prefix, base := .absorb, H := 34, t := 52, used := 5048 },
  { sourceId := 0, spec := ⟨35, 52, 5, 263, []⟩, rule := .peel, x := 133, child := some 30 },
  { sourceId := 0, spec := ⟨36, 52, 5, 407, []⟩, rule := .peel, x := 144, child := some 31 },
  { sourceId := 0, spec := ⟨34, 47, 11, 224, []⟩, rule := .prefix, base := .absorb, H := 34, t := 47, used := 4770 },
  { sourceId := 0, spec := ⟨35, 47, 11, 360, []⟩, rule := .peel, x := 136, child := some 33 },
  { sourceId := 0, spec := ⟨33, 19, 84, 212, []⟩, rule := .prefix, base := .seed, H := 33, t := 19, used := 4333, extension := [[4, 212, 5181, 91, 2]], seed := some 16 },
  { sourceId := 0, spec := ⟨34, 19, 84, 341, []⟩, rule := .peel, x := 129, child := some 35, quotient := 33 },
  { sourceId := 0, spec := ⟨32, 41, 12, 180, []⟩, rule := .prefix, base := .absorb, H := 32, t := 41, used := 3968 },
  { sourceId := 0, spec := ⟨33, 41, 12, 300, []⟩, rule := .peel, x := 120, child := some 37 },
  { sourceId := 0, spec := ⟨31, 39, 10, 149, []⟩, rule := .prefix, base := .absorb, H := 31, t := 39, used := 3605 },
  { sourceId := 0, spec := ⟨32, 39, 10, 261, []⟩, rule := .peel, x := 112, child := some 39 },
  { sourceId := 0, spec := ⟨30, 16, 69, 139, []⟩, rule := .prefix, base := .seed, H := 30, t := 16, used := 3244, extension := [[4, 139, 3800, 82, 14]], seed := some 16 },
  { sourceId := 0, spec := ⟨31, 16, 69, 245, []⟩, rule := .peel, x := 106, child := some 41, quotient := 30 },
  { sourceId := 0, spec := ⟨29, 29, 24, 118, []⟩, rule := .prefix, base := .seed, H := 29, t := 29, used := 2939, extension := [[4, 118, 3411, 79, 6]], seed := some 15 },
  { sourceId := 0, spec := ⟨30, 29, 24, 216, []⟩, rule := .peel, x := 98, child := some 43, quotient := 29 },
  { sourceId := 0, spec := ⟨27, 21, 40, 22, []⟩, rule := .prefix, base := .seed, H := 27, t := 21, used := 2533, extension := [[4, 22, 2621, 73, 85]], seed := some 14 },
  { sourceId := 0, spec := ⟨28, 21, 40, 104, []⟩, rule := .peel, x := 82, child := some 45, quotient := 27 },
  { sourceId := 0, spec := ⟨29, 21, 40, 195, []⟩, rule := .peel, x := 91, child := some 46, quotient := 28 },
  { sourceId := 0, spec := ⟨26, 20, 36, 14, []⟩, rule := .prefix, base := .seed, H := 26, t := 20, used := 2264, extension := [[4, 14, 2320, 70, 70]], seed := some 12 },
  { sourceId := 0, spec := ⟨27, 20, 36, 90, []⟩, rule := .peel, x := 76, child := some 48, quotient := 26 },
  { sourceId := 0, spec := ⟨28, 20, 36, 175, []⟩, rule := .peel, x := 85, child := some 49, quotient := 27 },
  { sourceId := 0, spec := ⟨25, 25, 15, 2, []⟩, rule := .prefix, base := .seed, H := 25, t := 25, used := 2020, extension := [[4, 2, 2028, 67, 71]], seed := some 11 },
  { sourceId := 0, spec := ⟨26, 25, 15, 72, []⟩, rule := .peel, x := 70, child := some 51, quotient := 25 },
  { sourceId := 0, spec := ⟨27, 25, 15, 150, []⟩, rule := .peel, x := 78, child := some 52, quotient := 26 },
  { sourceId := 0, spec := ⟨24, 12, 46, 2, []⟩, rule := .prefix, base := .seed, H := 24, t := 12, used := 1780, extension := [[4, 2, 1788, 64, 44]], seed := some 10 },
  { sourceId := 0, spec := ⟨25, 12, 46, 66, []⟩, rule := .peel, x := 64, child := some 54, quotient := 24 },
  { sourceId := 0, spec := ⟨26, 12, 46, 138, []⟩, rule := .peel, x := 72, child := some 55, quotient := 25 },
  { sourceId := 0, spec := ⟨23, 6, 57, 6, []⟩, rule := .prefix, base := .seed, H := 23, t := 6, used := 1563, extension := [[4, 6, 1587, 61, 1]], seed := some 9 },
  { sourceId := 0, spec := ⟨24, 6, 57, 65, []⟩, rule := .peel, x := 59, child := some 57, quotient := 23 },
  { sourceId := 0, spec := ⟨25, 6, 57, 132, []⟩, rule := .peel, x := 67, child := some 58, quotient := 24 },
  { sourceId := 0, spec := ⟨22, 20, 11, 0, []⟩, rule := .prefix, base := .seed, H := 22, t := 20, used := 1380, seed := some 8 },
  { sourceId := 0, spec := ⟨23, 20, 11, 52, []⟩, rule := .peel, x := 52, child := some 60, quotient := 22 },
  { sourceId := 0, spec := ⟨24, 20, 11, 112, []⟩, rule := .peel, x := 60, child := some 61, quotient := 23 },
  { sourceId := 0, spec := ⟨21, 17, 14, 0, []⟩, rule := .prefix, base := .seed, H := 21, t := 17, used := 1201, seed := some 7 },
  { sourceId := 0, spec := ⟨22, 17, 14, 40, []⟩, rule := .peel, x := 40, child := some 63, quotient := 21 },
  { sourceId := 0, spec := ⟨23, 17, 14, 95, []⟩, rule := .peel, x := 55, child := some 64, quotient := 22 },
  { sourceId := 0, spec := ⟨20, 19, 3, 0, []⟩, rule := .prefix, base := .seed, H := 20, t := 19, used := 1042, seed := some 6 },
  { sourceId := 0, spec := ⟨21, 19, 3, 26, []⟩, rule := .peel, x := 26, child := some 66, quotient := 20 },
  { sourceId := 0, spec := ⟨22, 19, 3, 76, []⟩, rule := .peel, x := 50, child := some 67, quotient := 21 },
  { sourceId := 0, spec := ⟨19, 13, 15, 0, []⟩, rule := .prefix, base := .seed, H := 19, t := 13, used := 892, seed := some 5 },
  { sourceId := 0, spec := ⟨20, 13, 15, 18, []⟩, rule := .peel, x := 18, child := some 69, quotient := 19 },
  { sourceId := 0, spec := ⟨21, 13, 15, 63, []⟩, rule := .peel, x := 45, child := some 70, quotient := 20 },
  { sourceId := 0, spec := ⟨18, 12, 13, 0, []⟩, rule := .prefix, base := .seed, H := 18, t := 12, used := 760, seed := some 3 },
  { sourceId := 0, spec := ⟨19, 12, 13, 11, []⟩, rule := .peel, x := 11, child := some 72, quotient := 18 },
  { sourceId := 0, spec := ⟨20, 12, 13, 51, []⟩, rule := .peel, x := 40, child := some 73, quotient := 19 },
  { sourceId := 0, spec := ⟨18, 15, 0, 0, []⟩, rule := .prefix, base := .absorb, H := 18, t := 15, used := 690 },
  { sourceId := 0, spec := ⟨19, 15, 0, 36, []⟩, rule := .peel, x := 36, child := some 75 },
  { sourceId := 0, spec := ⟨17, 11, 7, 0, []⟩, rule := .prefix, base := .seed, H := 17, t := 11, used := 578, seed := some 2 },
  { sourceId := 0, spec := ⟨18, 11, 7, 25, []⟩, rule := .peel, x := 25, child := some 77, quotient := 17 },
  { sourceId := 0, spec := ⟨16, 11, 3, 0, []⟩, rule := .prefix, base := .absorb, H := 16, t := 11, used := 482 },
  { sourceId := 0, spec := ⟨17, 11, 3, 14, []⟩, rule := .peel, x := 14, child := some 79 },
  { sourceId := 0, spec := ⟨15, 1, 27, 0, []⟩, rule := .prefix, base := .seed, H := 15, t := 1, used := 388, seed := some 0 },
  { sourceId := 0, spec := ⟨16, 1, 27, 13, []⟩, rule := .peel, x := 13, child := some 81, quotient := 15 },
  { sourceId := 0, spec := ⟨14, 8, 4, 0, []⟩, rule := .prefix, base := .seed, H := 14, t := 8, used := 320, seed := some 1 },
  { sourceId := 0, spec := ⟨15, 8, 4, 5, []⟩, rule := .peel, x := 5, child := some 83, quotient := 14 },
  { sourceId := 0, spec := ⟨14, 5, 9, 0, []⟩, rule := .prefix, base := .seed, H := 14, t := 5, used := 278, seed := some 1 },
  { sourceId := 0, spec := ⟨44, 86, 6, 437, []⟩, rule := .prefix, base := .absorb, H := 44, t := 86, used := 10916 },
  { sourceId := 0, spec := ⟨45, 86, 6, 664, []⟩, rule := .peel, x := 227, child := some 86 },
  { sourceId := 0, spec := ⟨46, 86, 0, 754, [⟨.tangentGroup, 720, 1, 13, [6, 60, 2, 10]⟩]⟩, rule := .commonLine, x := 90, child := some 87, group := some 0, removed := 6, quotient := 33, leftRank := 13926, rightRank := 990 }
]

private def quarticPredecessor2 : RootLiteral where
  key := ⟨4, 44, 1099⟩
  step := ⟨false, 1007, 92, [⟨.multi 6, 1⟩], -46, -11⟩
  leftPath := .split ⟨4, 43, 1007, 86, [⟨.multi 6, 1⟩], .enhanced, false, -46⟩ ⟨946, 16, 0⟩
    (.split ⟨4, 42, 946, 77, [], .cone, false, 0⟩ ⟨875, 39, 0⟩
    (.split ⟨4, 41, 875, 110, [], .cone, false, 0⟩ ⟨820, 36, 0⟩
    (.split ⟨4, 40, 820, 91, [], .cone, false, 0⟩ ⟨770, 13, 0⟩
    (.split ⟨4, 39, 770, 63, [], .cone, false, 0⟩ ⟨702, 48, 0⟩
    (.split ⟨4, 38, 702, 116, [], .cone, false, 0⟩ ⟨646, 76, 0⟩
    (.split ⟨4, 37, 646, 132, [], .cone, false, 0⟩ ⟨592, 96, 0⟩
    (.split ⟨4, 36, 592, 150, [], .cone, false, 0⟩ ⟨531, 144, 0⟩
    (.split ⟨4, 35, 531, 205, [], .cone, false, 0⟩ ⟨490, 150, 0⟩
    (.split ⟨4, 34, 490, 191, [], .cone, false, 0⟩ ⟨459, 116, 0⟩
    (.split ⟨4, 33, 459, 147, [], .cone, false, 0⟩ ⟨407, 142, 0⟩
    (.split ⟨4, 32, 407, 194, [], .cone, false, 0⟩ ⟨360, 183, 0⟩
    (.split ⟨4, 31, 360, 230, [], .cone, false, 0⟩ ⟨341, 146, 0⟩
    (.split ⟨4, 30, 341, 165, [], .cone, false, 0⟩ ⟨300, 153, 0⟩
    (.split ⟨4, 29, 300, 194, [], .cone, false, 0⟩ ⟨261, 184, 0⟩
    (.split ⟨4, 28, 261, 223, [], .cone, false, 0⟩ ⟨245, 154, 0⟩
    (.split ⟨4, 27, 245, 170, [], .cone, false, 0⟩ ⟨216, 146, 0⟩
    (.split ⟨4, 26, 216, 175, [], .cone, false, 0⟩ ⟨195, 135, 0⟩
    (.split ⟨4, 25, 195, 156, [], .cone, false, 0⟩ ⟨175, 120, 0⟩
    (.split ⟨4, 24, 175, 140, [], .cone, false, 0⟩ ⟨150, 125, 0⟩
    (.split ⟨4, 23, 150, 150, [], .cone, false, 0⟩ ⟨138, 104, 0⟩
    (.split ⟨4, 22, 138, 116, [], .cone, false, 0⟩ ⟨132, 59, 0⟩
    (.split ⟨4, 21, 132, 65, [], .cone, false, 0⟩ ⟨112, 54, 0⟩
    (.split ⟨4, 20, 112, 74, [], .cone, false, 0⟩ ⟨95, 60, 0⟩
    (.split ⟨4, 19, 95, 77, [], .cone, false, 0⟩ ⟨76, 74, 0⟩
    (.split ⟨4, 18, 76, 93, [], .cone, false, 0⟩ ⟨63, 78, 0⟩
    (.split ⟨4, 17, 63, 91, [], .cone, false, 0⟩ ⟨51, 78, 0⟩
    (.split ⟨4, 16, 51, 90, [], .cone, false, 0⟩ ⟨36, 90, 0⟩
    (.split ⟨4, 15, 36, 105, [], .cone, false, 0⟩ ⟨25, 98, 0⟩
    (.split ⟨4, 14, 25, 109, [], .cone, false, 0⟩ ⟨14, 106, 0⟩
    (.split ⟨4, 13, 14, 117, [], .cone, false, 0⟩ ⟨13, 90, 0⟩
    (.split ⟨4, 12, 13, 91, [], .cone, false, 0⟩ ⟨5, 87, 0⟩
    (.terminal ⟨4, 11, 5, 95, [], .cone, false, 0⟩ (.paired 86 0 9)))))))))))))))))))))))))))))))))
  rightPath := .split ⟨44, 3, 86, 1007, [⟨.multi 6, 1⟩], .tangent, true, -11⟩ ⟨0, 253, 0⟩
    (.terminal ⟨44, 2, 0, 339, [⟨.multi 6, 1⟩], .cone, true, 0⟩ (.groupedSquare [0]))
  target := 0
  links := [⟨true, 0, false, 3⟩, ⟨true, 1, false, 6⟩, ⟨true, 2, false, 9⟩, ⟨true, 3, false, 12⟩, ⟨true, 4, false, 15⟩, ⟨true, 5, false, 18⟩, ⟨true, 6, false, 21⟩, ⟨true, 7, false, 24⟩, ⟨true, 8, false, 26⟩, ⟨true, 9, false, 29⟩, ⟨true, 10, false, 32⟩, ⟨true, 11, false, 34⟩, ⟨true, 12, false, 36⟩, ⟨true, 13, false, 38⟩, ⟨true, 14, false, 40⟩, ⟨true, 15, false, 42⟩, ⟨true, 16, false, 44⟩, ⟨true, 17, false, 47⟩, ⟨true, 18, false, 50⟩, ⟨true, 19, false, 53⟩, ⟨true, 20, false, 56⟩, ⟨true, 21, false, 59⟩, ⟨true, 22, false, 62⟩, ⟨true, 23, false, 65⟩, ⟨true, 24, false, 68⟩, ⟨true, 25, false, 71⟩, ⟨true, 26, false, 74⟩, ⟨true, 27, false, 76⟩, ⟨true, 28, false, 78⟩, ⟨true, 29, false, 80⟩, ⟨true, 30, false, 82⟩, ⟨true, 31, false, 84⟩, ⟨true, 32, true, 85⟩, ⟨false, 0, false, 88⟩]
  quarticNodes := []

private theorem quarticPredecessor_checked2 :
    (FiniteRoute.ordinary quarticPredecessor2).check quarticPredecessorPlans2 = true := by
  decide +kernel

/-- The remaining sibling and right suffix are checked with the existing
rectangular replay. -/
private def historicalPilotLeft2 : MixedPath :=
  .split ⟨5, 46, 9953, 1055, [⟨.multi 4, 1⟩], .enhanced, false, -120⟩ ⟨8970, 1007, 0⟩
    (.split ⟨5, 45, 8970, 1990, [], .cone, false, 0⟩ ⟨8064, 1866, 0⟩
    (.split ⟨5, 44, 8064, 2772, [], .cone, false, 0⟩ ⟨7194, 2730, 0⟩
    (.split ⟨5, 43, 7194, 3600, [], .cone, false, 0⟩ ⟨6407, 3447, 0⟩
    (.split ⟨5, 42, 6407, 4234, [], .cone, false, 0⟩ ⟨5649, 4172, 0⟩
    (.split ⟨5, 41, 5649, 4930, [], .cone, false, 0⟩ ⟨4961, 4790, 0⟩
    (.split ⟨5, 40, 4961, 5478, [], .cone, false, 0⟩ ⟨4288, 5466, 0⟩
    (.split ⟨5, 39, 4288, 6139, [], .cone, false, 0⟩ ⟨3666, 6106, 0⟩
    (.split ⟨5, 38, 3666, 6728, [], .cone, false, 0⟩ ⟨3097, 6658, 0⟩
    (.split ⟨5, 37, 3097, 7227, [], .cone, false, 0⟩ ⟨2590, 7077, 0⟩
    (.split ⟨5, 36, 2590, 7584, [], .cone, false, 0⟩ ⟨2106, 7498, 0⟩
    (.split ⟨5, 35, 2106, 7982, [], .cone, false, 0⟩ ⟨1687, 7789, 0⟩
    (.split ⟨5, 34, 1687, 8208, [], .cone, false, 0⟩ ⟨1292, 8060, 0⟩
    (.split ⟨5, 33, 1292, 8455, [], .cone, false, 0⟩ ⟨957, 8205, 0⟩
    (.split ⟨5, 32, 957, 8540, [], .cone, false, 0⟩ ⟨632, 8375, 0⟩
    (.split ⟨5, 31, 632, 8700, [], .cone, false, 0⟩ ⟨341, 8520, 0⟩
    (.split ⟨5, 30, 341, 8811, [], .cone, false, 0⟩ ⟨81, 8621, 0⟩
    (.terminal ⟨5, 29, 81, 8881, [], .cone, false, 0⟩ (.paired 8103 0 778))))))))))))))))))


private def historicalPilotRightSuffix2 : MixedPath :=
  .split ⟨47, 3, 0, 4896, [⟨.multi 4, 1⟩], .cone, true, 0⟩ ⟨0,392,0⟩
    (.terminal ⟨47, 2, 0, 392, [], .cone, true, 0⟩ .cone)

/-- The next historical lower critical order uses the same marked rule
with a four-plane group and a separate checked quartic predecessor. -/
theorem historical_quartic_root_5_47_11012 (K : Type*) [Field K] [CharZero K]
    (compute : ExtendedComputeOK) : AchievesRoot K ⟨5,47,11012⟩ := by
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have previous : AchievesRoot K ⟨4,44,1099⟩ :=
    FiniteRoute.sound compute quarticPredecessor_checked2
  have left := MixedPath.sound_correlated_full_rectangular_closed (K := K) (p := historicalPilotLeft2)
    compute.original (by decide +kernel) (by decide +kernel)
  have tail := MixedPath.sound_correlated_full_rectangular_closed (K := K) (p := historicalPilotRightSuffix2)
    compute.original (by decide +kernel) (by decide +kernel)
  have witness := quartic_marked_nonradial (K := K) (s := 4) (m := 40) (t := 1055) (b := 6112)
    (r := 186735) (R := 195891) (P := 185)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (quartic_product_prefix_of_achieves (by decide) (by decide) (by decide) previous)
    (by decide) (by decide) (by decide) (by decide)
  have right := quartic_marked_signed_single (K := K) (s := 4) (m := 40) (a := 1055)
    (b := 9953) (α := 0) (β := 3841) (r := 226451) (by decide) (-8) 0
    historicalPilotRightSuffix2.state
    ⟨230300, [(1055,185),(0,47),(6112,5),(1,716)],3841,-8⟩
    (by decide) rfl (by decide +kernel) (by decide) witness tail
  exact RootStep.sound_correlated (key := ⟨5,47,11012⟩)
    (step := ⟨false,9953,1059,[⟨.multi 4,1⟩],-120,-8⟩) (by decide +kernel) left right

private def historicalPilotLeft3 : MixedPath :=
  .split ⟨5, 56, 20801, 1819, [⟨.multi 6, 1⟩], .enhanced, false, 19⟩ ⟨19068, 1816, 0⟩
    (.split ⟨5, 55, 19068, 3549, [], .cone, false, 0⟩ ⟨17446, 3442, 0⟩
    (.split ⟨5, 54, 17446, 5064, [], .cone, false, 0⟩ ⟨15903, 4974, 0⟩
    (.split ⟨5, 53, 15903, 6517, [], .cone, false, 0⟩ ⟨14469, 6315, 0⟩
    (.split ⟨5, 52, 14469, 7749, [], .cone, false, 0⟩ ⟨13065, 7734, 0⟩
    (.split ⟨5, 51, 13065, 9138, [], .cone, false, 0⟩ ⟨11781, 8946, 0⟩
    (.split ⟨5, 50, 11781, 10230, [], .cone, false, 0⟩ ⟨10535, 10172, 0⟩
    (.split ⟨5, 49, 10535, 11418, [], .cone, false, 0⟩ ⟨9359, 11358, 0⟩
    (.split ⟨5, 48, 9359, 12534, [], .cone, false, 0⟩ ⟨8244, 12497, 0⟩
    (.split ⟨5, 47, 8244, 13612, [], .cone, false, 0⟩ ⟨7191, 13584, 0⟩
    (.split ⟨5, 46, 7191, 14637, [], .cone, false, 0⟩ ⟨6210, 14569, 0⟩
    (.split ⟨5, 45, 6210, 15550, [], .cone, false, 0⟩ ⟨5274, 15538, 0⟩
    (.split ⟨5, 44, 5274, 16474, [], .cone, false, 0⟩ ⟨4400, 16442, 0⟩
    (.split ⟨5, 43, 4400, 17316, [], .cone, false, 0⟩ ⟨3612, 17161, 0⟩
    (.split ⟨5, 42, 3612, 17949, [], .cone, false, 0⟩ ⟨2856, 17873, 0⟩
    (.split ⟨5, 41, 2856, 18629, [], .cone, false, 0⟩ ⟨2132, 18623, 0⟩
    (.split ⟨5, 40, 2132, 19347, [], .cone, false, 0⟩ ⟨1458, 19332, 0⟩
    (.split ⟨5, 39, 1458, 20006, [], .cone, false, 0⟩ ⟨858, 19880, 0⟩
    (.split ⟨5, 38, 858, 20480, [], .cone, false, 0⟩ ⟨285, 20418, 0⟩
    (.terminal ⟨5, 37, 285, 20991, [], .cone, false, 0⟩ (.paired 19969 0 1022))))))))))))))))))))

private def historicalPilotRightSuffix3 : MixedPath :=
  .split ⟨57, 3, 1, 8506, [⟨.multi 6, 1⟩], .cone, true, 0⟩ ⟨1,532,0⟩
    (.terminal ⟨57, 2, 1, 532, [], .cone, true, 0⟩ .square)

/-- Upper critical order of Gr(5,62), with one of the shared quartic
proxies specialized to an actual cone. -/
theorem historical_quartic_root_5_57_22626 (K : Type*) [Field K] [CharZero K]
    (compute : ExtendedComputeOK) : AchievesRoot K ⟨5,57,22626⟩ := by
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have previous : AchievesRoot K ⟨4,53,1854⟩ :=
    FiniteRoute.sound compute (plans := floorPlans) (route := .ordinary root_4_53_1854)
      (by decide +kernel)
  have left := MixedPath.sound_correlated_full_rectangular_closed (K := K) (p := historicalPilotLeft3)
    compute.original (by decide +kernel) (by decide +kernel)
  have tail := MixedPath.sound_correlated_full_rectangular_closed (K := K) (p := historicalPilotRightSuffix3)
    compute.original (by decide +kernel) (by decide +kernel)
  have witness := quartic_marked_nonradial (K := K) (s := 6) (m := 46) (t := 1819) (b := 14113)
    (r := 394723) (R := 410565) (P := 225)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (quartic_product_prefix_of_achieves (by decide) (by decide) (by decide) previous)
    (by decide) (by decide) (by decide) (by decide)
  have right := quartic_marked_signed_single (K := K) (s := 6) (m := 46) (a := 1819)
    (b := 20801) (α := 1) (β := 6688) (r := 480962) (by decide) 15 0
    historicalPilotRightSuffix3.state
    ⟨487635, [(1818,225),(1,57),(14113,5),(1,1290)],6688,15⟩
    (by decide) rfl (by decide +kernel) (by decide) witness tail
  exact RootStep.sound_correlated (key := ⟨5,57,22626⟩)
    (step := ⟨false,20801,1825,[⟨.multi 6,1⟩],19,15⟩) (by decide +kernel) left right

/-- Literal plans from the route for `(4,49,1486)` from the historical
`QuarticSourceRecords.json` and `CubicPlans.json`. -/
private def quarticPredecessorPlans4 : Array PlanLiteral := #[
  { sourceId := 0, spec := ⟨50, 98, 28, 975, []⟩, rule := .prefix, base := .absorb, H := 50, t := 98, used := 15260, extension := [[4, 975, 19160, 142, 14]] },
  { sourceId := 0, spec := ⟨51, 98, 28, 1276, []⟩, rule := .peel, x := 301, child := some 0, quotient := 50, leftRank := 19461, rightRank := 1225 },
  { sourceId := 0, spec := ⟨49, 101, 8, 887, []⟩, rule := .prefix, base := .absorb, H := 49, t := 101, used := 14415, extension := [[4, 887, 17963, 139, 44]] },
  { sourceId := 0, spec := ⟨50, 101, 8, 1175, []⟩, rule := .peel, x := 288, child := some 2, quotient := 49, leftRank := 18251, rightRank := 1175 },
  { sourceId := 0, spec := ⟨48, 71, 84, 827, []⟩, rule := .prefix, base := .seed, H := 48, t := 71, used := 13520, extension := [[4, 827, 16828, 136, 60]], seed := some 29 },
  { sourceId := 0, spec := ⟨49, 71, 84, 1104, []⟩, rule := .peel, x := 277, child := some 4, quotient := 48, leftRank := 17105, rightRank := 1128 },
  { sourceId := 0, spec := ⟨47, 84, 34, 755, []⟩, rule := .prefix, base := .absorb, H := 47, t := 84, used := 12702, extension := [[4, 755, 15722, 133, 94]] },
  { sourceId := 0, spec := ⟨48, 84, 34, 1020, []⟩, rule := .peel, x := 265, child := some 6, quotient := 47, leftRank := 15987, rightRank := 1081 },
  { sourceId := 0, spec := ⟨46, 63, 84, 703, []⟩, rule := .prefix, base := .seed, H := 46, t := 63, used := 11886, extension := [[4, 703, 14698, 130, 92]], seed := some 28 },
  { sourceId := 0, spec := ⟨47, 63, 84, 957, []⟩, rule := .peel, x := 254, child := some 8, quotient := 46, leftRank := 14952, rightRank := 1035 },
  { sourceId := 0, spec := ⟨45, 54, 99, 660, []⟩, rule := .prefix, base := .seed, H := 45, t := 54, used := 11115, extension := [[4, 660, 13755, 127, 54]], seed := some 28 },
  { sourceId := 0, spec := ⟨46, 54, 99, 903, []⟩, rule := .peel, x := 243, child := some 10, quotient := 45, leftRank := 13998, rightRank := 990 },
  { sourceId := 0, spec := ⟨44, 84, 0, 588, []⟩, rule := .prefix, base := .absorb, H := 44, t := 84, used := 10416, extension := [[4, 588, 12768, 124, 104]] },
  { sourceId := 0, spec := ⟨45, 84, 0, 819, []⟩, rule := .peel, x := 231, child := some 12, quotient := 44, leftRank := 12999, rightRank := 945 },
  { sourceId := 0, spec := ⟨43, 40, 118, 558, []⟩, rule := .prefix, base := .seed, H := 43, t := 40, used := 9678, extension := [[4, 558, 11910, 121, 68]], seed := some 27 },
  { sourceId := 0, spec := ⟨44, 40, 118, 779, []⟩, rule := .peel, x := 221, child := some 14, quotient := 43, leftRank := 12131, rightRank := 901 },
  { sourceId := 0, spec := ⟨42, 49, 81, 519, []⟩, rule := .prefix, base := .seed, H := 42, t := 49, used := 9022, extension := [[4, 519, 11098, 118, 28]], seed := some 24 },
  { sourceId := 0, spec := ⟨43, 49, 81, 730, []⟩, rule := .peel, x := 211, child := some 16, quotient := 42, leftRank := 11309, rightRank := 861 },
  { sourceId := 0, spec := ⟨41, 67, 18, 463, []⟩, rule := .prefix, base := .absorb, H := 41, t := 67, used := 8407, extension := [[4, 463, 10259, 115, 56]] },
  { sourceId := 0, spec := ⟨42, 67, 18, 663, []⟩, rule := .peel, x := 200, child := some 18, quotient := 41, leftRank := 10459, rightRank := 819 },
  { sourceId := 0, spec := ⟨40, 55, 43, 418, []⟩, rule := .prefix, base := .seed, H := 40, t := 55, used := 7794, extension := [[4, 418, 9466, 112, 78]], seed := some 20 },
  { sourceId := 0, spec := ⟨41, 55, 43, 608, []⟩, rule := .peel, x := 190, child := some 20, quotient := 40, leftRank := 9656, rightRank := 778 },
  { sourceId := 0, spec := ⟨39, 53, 39, 374, []⟩, rule := .prefix, base := .seed, H := 39, t := 53, used := 7220, extension := [[4, 374, 8716, 109, 96]], seed := some 20 },
  { sourceId := 0, spec := ⟨40, 53, 39, 555, []⟩, rule := .peel, x := 181, child := some 22, quotient := 39, leftRank := 8897, rightRank := 741 },
  { sourceId := 0, spec := ⟨38, 60, 9, 324, []⟩, rule := .prefix, base := .absorb, H := 38, t := 60, used := 6684, extension := [[4, 324, 7980, 106, 138]] },
  { sourceId := 0, spec := ⟨39, 60, 9, 495, []⟩, rule := .peel, x := 171, child := some 24, quotient := 38, leftRank := 8151, rightRank := 702 },
  { sourceId := 0, spec := ⟨37, 40, 58, 293, []⟩, rule := .prefix, base := .seed, H := 37, t := 40, used := 6150, extension := [[4, 293, 7322, 103, 139]], seed := some 20 },
  { sourceId := 0, spec := ⟨38, 40, 58, 455, []⟩, rule := .peel, x := 162, child := some 26, quotient := 37, leftRank := 7484, rightRank := 664 },
  { sourceId := 0, spec := ⟨36, 30, 78, 271, []⟩, rule := .prefix, base := .seed, H := 36, t := 30, used := 5652, extension := [[4, 271, 6736, 100, 104]], seed := some 18 },
  { sourceId := 0, spec := ⟨37, 30, 78, 425, []⟩, rule := .peel, x := 154, child := some 28, quotient := 36, leftRank := 6890, rightRank := 630 },
  { sourceId := 0, spec := ⟨35, 51, 8, 230, []⟩, rule := .prefix, base := .absorb, H := 35, t := 51, used := 5211, extension := [[4, 230, 6131, 97, 123]] },
  { sourceId := 0, spec := ⟨36, 51, 8, 374, []⟩, rule := .peel, x := 144, child := some 30, quotient := 35, leftRank := 6275, rightRank := 593 },
  { sourceId := 0, spec := ⟨35, 46, 14, 328, []⟩, rule := .prefix, base := .absorb, H := 35, t := 46, used := 4924, extension := [[4, 328, 6236, 97, 18]] },
  { sourceId := 0, spec := ⟨33, 18, 87, 181, []⟩, rule := .prefix, base := .seed, H := 33, t := 18, used := 4335, extension := [[4, 181, 5059, 91, 124]], seed := some 16 },
  { sourceId := 0, spec := ⟨34, 18, 87, 310, []⟩, rule := .peel, x := 129, child := some 33, quotient := 33, leftRank := 5188, rightRank := 528 },
  { sourceId := 0, spec := ⟨32, 40, 15, 150, []⟩, rule := .prefix, base := .absorb, H := 32, t := 40, used := 3970, extension := [[4, 150, 4570, 88, 126]] },
  { sourceId := 0, spec := ⟨33, 40, 15, 270, []⟩, rule := .peel, x := 120, child := some 35, quotient := 32, leftRank := 4690, rightRank := 495 },
  { sourceId := 0, spec := ⟨32, 38, 13, 232, []⟩, rule := .prefix, base := .absorb, H := 32, t := 38, used := 3734, extension := [[4, 232, 4662, 88, 34]] },
  { sourceId := 0, spec := ⟨31, 15, 72, 217, []⟩, rule := .prefix, base := .seed, H := 31, t := 15, used := 3363, extension := [[4, 217, 4231, 85, 9]], seed := some 16 },
  { sourceId := 0, spec := ⟨30, 37, 1, 180, []⟩, rule := .prefix, base := .absorb, H := 30, t := 37, used := 3062, extension := [[4, 180, 3782, 82, 32]] },
  { sourceId := 0, spec := ⟨29, 11, 69, 169, []⟩, rule := .prefix, base := .seed, H := 29, t := 11, used := 2732, extension := [[4, 169, 3408, 79, 9]], seed := some 13 },
  { sourceId := 0, spec := ⟨27, 19, 39, 65, []⟩, rule := .prefix, base := .seed, H := 27, t := 19, used := 2362, extension := [[4, 65, 2622, 73, 84]], seed := some 14 },
  { sourceId := 0, spec := ⟨28, 19, 39, 150, []⟩, rule := .peel, x := 85, child := some 41, quotient := 27, leftRank := 2707, rightRank := 351 },
  { sourceId := 0, spec := ⟨26, 24, 18, 48, []⟩, rule := .prefix, base := .seed, H := 26, t := 24, used := 2112, extension := [[4, 48, 2304, 70, 86]], seed := some 11 },
  { sourceId := 0, spec := ⟨27, 24, 18, 126, []⟩, rule := .peel, x := 78, child := some 43, quotient := 26, leftRank := 2382, rightRank := 324 },
  { sourceId := 0, spec := ⟨25, 11, 49, 43, []⟩, rule := .prefix, base := .seed, H := 25, t := 11, used := 1864, extension := [[4, 43, 2036, 67, 63]], seed := some 10 },
  { sourceId := 0, spec := ⟨26, 11, 49, 115, []⟩, rule := .peel, x := 72, child := some 45, quotient := 25, leftRank := 2108, rightRank := 298 },
  { sourceId := 0, spec := ⟨24, 5, 60, 43, []⟩, rule := .prefix, base := .seed, H := 24, t := 5, used := 1640, extension := [[4, 43, 1812, 64, 20]], seed := some 10 },
  { sourceId := 0, spec := ⟨25, 5, 60, 110, []⟩, rule := .peel, x := 67, child := some 47, quotient := 24, leftRank := 1879, rightRank := 276 },
  { sourceId := 0, spec := ⟨23, 19, 14, 31, []⟩, rule := .prefix, base := .seed, H := 23, t := 19, used := 1453, extension := [[4, 31, 1577, 61, 11]], seed := some 7 },
  { sourceId := 0, spec := ⟨24, 19, 14, 91, []⟩, rule := .peel, x := 60, child := some 49, quotient := 23, leftRank := 1637, rightRank := 251 },
  { sourceId := 0, spec := ⟨22, 16, 17, 20, []⟩, rule := .prefix, base := .seed, H := 22, t := 16, used := 1268, extension := [[4, 20, 1348, 58, 18]], seed := some 7 },
  { sourceId := 0, spec := ⟨23, 16, 17, 75, []⟩, rule := .peel, x := 55, child := some 51, quotient := 22, leftRank := 1403, rightRank := 230 },
  { sourceId := 0, spec := ⟨21, 18, 6, 7, []⟩, rule := .prefix, base := .absorb, H := 21, t := 18, used := 1104, extension := [[4, 7, 1132, 55, 33]] },
  { sourceId := 0, spec := ⟨22, 18, 6, 57, []⟩, rule := .peel, x := 50, child := some 53, quotient := 21, leftRank := 1182, rightRank := 210 },
  { sourceId := 0, spec := ⟨20, 18, 1, 0, []⟩, rule := .prefix, base := .absorb, H := 20, t := 18, used := 954 },
  { sourceId := 0, spec := ⟨21, 18, 1, 39, []⟩, rule := .peel, x := 39, child := some 55, quotient := 20, leftRank := 993, rightRank := 172 },
  { sourceId := 0, spec := ⟨19, 5, 33, 0, []⟩, rule := .prefix, base := .seed, H := 19, t := 5, used := 806, seed := some 4 },
  { sourceId := 0, spec := ⟨20, 5, 33, 34, []⟩, rule := .peel, x := 34, child := some 57, quotient := 19, leftRank := 840, rightRank := 150 },
  { sourceId := 0, spec := ⟨19, 14, 3, 20, []⟩, rule := .prefix, base := .absorb, H := 19, t := 14, used := 737, extension := [[4, 20, 817, 49, 5]] },
  { sourceId := 0, spec := ⟨18, 10, 10, 10, []⟩, rule := .prefix, base := .seed, H := 18, t := 10, used := 620, extension := [[4, 10, 660, 46, 18]], seed := some 2 },
  { sourceId := 0, spec := ⟨17, 10, 6, 0, []⟩, rule := .prefix, base := .seed, H := 17, t := 10, used := 520, seed := some 2 },
  { sourceId := 0, spec := ⟨50, 112, 0, 765, []⟩, rule := .prefix, base := .absorb, H := 50, t := 112, used := 15904, extension := [[4, 765, 18964, 142, 210]] },
  { sourceId := 0, spec := ⟨51, 112, 0, 1061, []⟩, rule := .peel, x := 296, child := some 62, quotient := 50, leftRank := 19260, rightRank := 1224 }
]

private def quarticPredecessor4 : RootLiteral where
  key := ⟨4, 49, 1486⟩
  step := ⟨false, 1374, 112, [], -55, -28⟩
  leftPath := .split ⟨4, 48, 1374, 112, [], .enhanced, false, -55⟩ ⟨1276, 84, 0⟩
    (.split ⟨4, 47, 1276, 182, [], .cone, false, 0⟩ ⟨1175, 174, 0⟩
    (.split ⟨4, 46, 1175, 275, [], .cone, false, 0⟩ ⟨1104, 191, 0⟩
    (.split ⟨4, 45, 1104, 262, [], .cone, false, 0⟩ ⟨1020, 228, 0⟩
    (.split ⟨4, 44, 1020, 312, [], .cone, false, 0⟩ ⟨957, 228, 0⟩
    (.split ⟨4, 43, 957, 291, [], .cone, false, 0⟩ ⟨903, 192, 0⟩
    (.split ⟨4, 42, 903, 246, [], .cone, false, 0⟩ ⟨819, 246, 0⟩
    (.split ⟨4, 41, 819, 330, [], .cone, false, 0⟩ ⟨779, 212, 0⟩
    (.split ⟨4, 40, 779, 252, [], .cone, false, 0⟩ ⟨730, 171, 0⟩
    (.split ⟨4, 39, 730, 220, [], .cone, false, 0⟩ ⟨663, 202, 0⟩
    (.split ⟨4, 38, 663, 269, [], .cone, false, 0⟩ ⟨608, 226, 0⟩
    (.split ⟨4, 37, 608, 281, [], .cone, false, 0⟩ ⟨555, 242, 0⟩
    (.split ⟨4, 36, 555, 295, [], .cone, false, 0⟩ ⟨495, 286, 0⟩
    (.split ⟨4, 35, 495, 346, [], .cone, false, 0⟩ ⟨455, 288, 0⟩
    (.split ⟨4, 34, 455, 328, [], .cone, false, 0⟩ ⟨425, 250, 0⟩
    (.split ⟨4, 33, 425, 280, [], .cone, false, 0⟩ ⟨374, 272, 0⟩
    (.split ⟨4, 32, 374, 323, [], .cone, false, 0⟩ ⟨328, 309, 0⟩
    (.split ⟨4, 31, 328, 355, [], .cone, false, 0⟩ ⟨310, 268, 0⟩
    (.split ⟨4, 30, 310, 286, [], .cone, false, 0⟩ ⟨270, 271, 0⟩
    (.split ⟨4, 29, 270, 311, [], .cone, false, 0⟩ ⟨232, 298, 0⟩
    (.split ⟨4, 28, 232, 336, [], .cone, false, 0⟩ ⟨217, 264, 0⟩
    (.split ⟨4, 27, 217, 279, [], .cone, false, 0⟩ ⟨180, 278, 0⟩
    (.split ⟨4, 26, 180, 315, [], .cone, false, 0⟩ ⟨169, 246, 0⟩
    (.split ⟨4, 25, 169, 257, [], .cone, false, 0⟩ ⟨150, 218, 0⟩
    (.split ⟨4, 24, 150, 237, [], .cone, false, 0⟩ ⟨126, 219, 0⟩
    (.split ⟨4, 23, 126, 243, [], .cone, false, 0⟩ ⟨115, 194, 0⟩
    (.split ⟨4, 22, 115, 205, [], .cone, false, 0⟩ ⟨110, 145, 0⟩
    (.split ⟨4, 21, 110, 150, [], .cone, false, 0⟩ ⟨91, 136, 0⟩
    (.split ⟨4, 20, 91, 155, [], .cone, false, 0⟩ ⟨75, 138, 0⟩
    (.split ⟨4, 19, 75, 154, [], .cone, false, 0⟩ ⟨57, 148, 0⟩
    (.split ⟨4, 18, 57, 166, [], .cone, false, 0⟩ ⟨39, 165, 0⟩
    (.split ⟨4, 17, 39, 183, [], .cone, false, 0⟩ ⟨34, 150, 0⟩
    (.split ⟨4, 16, 34, 155, [], .cone, false, 0⟩ ⟨20, 152, 0⟩
    (.split ⟨4, 15, 20, 166, [], .cone, false, 0⟩ ⟨10, 156, 0⟩
    (.terminal ⟨4, 14, 10, 166, [], .cone, false, 0⟩ (.paired 160 0 6)))))))))))))))))))))))))))))))))))
  rightPath := .split ⟨49, 3, 112, 1374, [], .tangent, true, -28⟩ ⟨0, 313, 0⟩
    (.terminal ⟨49, 2, 0, 425, [], .cone, true, 0⟩ .cone)
  target := 0
  links := [⟨true, 0, false, 1⟩, ⟨true, 1, false, 3⟩, ⟨true, 2, false, 5⟩, ⟨true, 3, false, 7⟩, ⟨true, 4, false, 9⟩, ⟨true, 5, false, 11⟩, ⟨true, 6, false, 13⟩, ⟨true, 7, false, 15⟩, ⟨true, 8, false, 17⟩, ⟨true, 9, false, 19⟩, ⟨true, 10, false, 21⟩, ⟨true, 11, false, 23⟩, ⟨true, 12, false, 25⟩, ⟨true, 13, false, 27⟩, ⟨true, 14, false, 29⟩, ⟨true, 15, false, 31⟩, ⟨true, 16, false, 32⟩, ⟨true, 17, false, 34⟩, ⟨true, 18, false, 36⟩, ⟨true, 19, false, 37⟩, ⟨true, 20, false, 38⟩, ⟨true, 21, false, 39⟩, ⟨true, 22, false, 40⟩, ⟨true, 23, false, 42⟩, ⟨true, 24, false, 44⟩, ⟨true, 25, false, 46⟩, ⟨true, 26, false, 48⟩, ⟨true, 27, false, 50⟩, ⟨true, 28, false, 52⟩, ⟨true, 29, false, 54⟩, ⟨true, 30, false, 56⟩, ⟨true, 31, false, 58⟩, ⟨true, 32, false, 59⟩, ⟨true, 33, false, 60⟩, ⟨true, 34, true, 61⟩, ⟨false, 0, false, 63⟩]
  quarticNodes := []

private theorem quarticPredecessor_checked4 :
    (FiniteRoute.ordinary quarticPredecessor4).check quarticPredecessorPlans4 = true := by
  decide +kernel

/-- The remaining sibling and right suffix are checked with the existing
rectangular replay. -/
private def historicalPilotLeft4 : MixedPath :=
  .split ⟨5, 51, 14635, 1403, [⟨.multi 5, 1⟩], .enhanced, false, 0⟩ ⟨13311, 1376, 0⟩
    (.split ⟨5, 50, 13311, 2700, [], .cone, false, 0⟩ ⟨12060, 2664, 0⟩
    (.split ⟨5, 49, 12060, 3915, [], .cone, false, 0⟩ ⟨10878, 3881, 0⟩
    (.split ⟨5, 48, 10878, 5063, [], .cone, false, 0⟩ ⟨9756, 5056, 0⟩
    (.split ⟨5, 47, 9756, 6178, [], .cone, false, 0⟩ ⟨8742, 6000, 0⟩
    (.split ⟨5, 46, 8742, 7014, [], .cone, false, 0⟩ ⟨7751, 6988, 0⟩
    (.split ⟨5, 45, 7751, 7979, [], .cone, false, 0⟩ ⟨6849, 7837, 0⟩
    (.split ⟨5, 44, 6849, 8739, [], .cone, false, 0⟩ ⟨5973, 8718, 0⟩
    (.split ⟨5, 43, 5973, 9594, [], .cone, false, 0⟩ ⟨5160, 9540, 0⟩
    (.split ⟨5, 42, 5160, 10353, [], .cone, false, 0⟩ ⟨4389, 10339, 0⟩
    (.split ⟨5, 41, 4389, 11110, [], .cone, false, 0⟩ ⟨3690, 11010, 0⟩
    (.split ⟨5, 40, 3690, 11709, [], .cone, false, 0⟩ ⟨3018, 11690, 0⟩
    (.split ⟨5, 39, 3018, 12362, [], .cone, false, 0⟩ ⟨2418, 12240, 0⟩
    (.split ⟨5, 38, 2418, 12840, [], .cone, false, 0⟩ ⟨1843, 12790, 0⟩
    (.split ⟨5, 37, 1843, 13365, [], .cone, false, 0⟩ ⟨1332, 13227, 0⟩
    (.split ⟨5, 36, 1332, 13738, [], .cone, false, 0⟩ ⟨846, 13656, 0⟩
    (.split ⟨5, 35, 846, 14142, [], .cone, false, 0⟩ ⟨427, 13945, 0⟩
    (.split ⟨5, 34, 427, 14364, [], .cone, false, 0⟩ ⟨34, 14204, 0⟩
    (.terminal ⟨5, 33, 34, 14597, [], .cone, false, 0⟩ (.paired 13175 0 1422)))))))))))))))))))

private def historicalPilotRightSuffix4 : MixedPath :=
  .split ⟨52, 3, 3, 6436, [⟨.multi 5, 1⟩], .cone, true, 0⟩ ⟨0,474,0⟩
    (.terminal ⟨52, 2, 0, 477, [], .cone, true, 0⟩ .cone)

/-- Upper critical order of Gr(5,57), with three cone slots. -/
theorem historical_quartic_root_5_52_16043 (K : Type*) [Field K] [CharZero K]
    (compute : ExtendedComputeOK) : AchievesRoot K ⟨5,52,16043⟩ := by
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have previous : AchievesRoot K ⟨4,49,1486⟩ :=
    FiniteRoute.sound compute quarticPredecessor_checked4
  have left := MixedPath.sound_correlated_full_rectangular_closed (K := K) (p := historicalPilotLeft4)
    compute.original (by decide +kernel) (by decide +kernel)
  have tail := MixedPath.sound_correlated_full_rectangular_closed (K := K) (p := historicalPilotRightSuffix4)
    compute.original (by decide +kernel) (by decide +kernel)
  have witness := quartic_marked_nonradial (K := K) (s := 5) (m := 43) (t := 1403) (b := 9599)
    (r := 276391) (R := 288600) (P := 205)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (quartic_product_prefix_of_achieves (by decide) (by decide) (by decide) previous)
    (by decide) (by decide) (by decide) (by decide)
  have right := quartic_marked_signed_single (K := K) (s := 5) (m := 43) (a := 1403)
    (b := 14635) (α := 3) (β := 5036) (r := 336136) (by decide) 117 0
    historicalPilotRightSuffix4.state
    ⟨341055, [(1400,205),(3,52),(9599,5),(1,985)],5036,117⟩
    (by decide) rfl (by decide +kernel) (by decide) witness tail
  exact RootStep.sound_correlated (key := ⟨5,52,16043⟩)
    (step := ⟨false,14635,1408,[⟨.multi 5,1⟩],0,117⟩) (by decide +kernel) left right

/-- Literal plans from the route for `(4,51,1663)` in
`packet21r/SimpleReplayWitnesses.jsonl.gz`. -/
private def quarticPredecessorPlans5 : Array PlanLiteral := #[
  { sourceId := 0, spec := ⟨52, 114, 5, 1102, []⟩, rule := .prefix, base := .absorb, H := 52, t := 114, used := 17122, extension := [[4, 1102, 21530, 148, 126]] },
  { sourceId := 0, spec := ⟨53, 114, 5, 1428, []⟩, rule := .peel, x := 326, child := some 0 },
  { sourceId := 0, spec := ⟨51, 105, 21, 1010, []⟩, rule := .prefix, base := .absorb, H := 51, t := 105, used := 16254, extension := [[4, 1010, 20294, 145, 96]] },
  { sourceId := 0, spec := ⟨52, 105, 21, 1323, []⟩, rule := .peel, x := 313, child := some 2 },
  { sourceId := 0, spec := ⟨50, 95, 38, 928, []⟩, rule := .prefix, base := .absorb, H := 50, t := 95, used := 15314, extension := [[4, 928, 19026, 142, 148]] },
  { sourceId := 0, spec := ⟨51, 95, 38, 1228, []⟩, rule := .peel, x := 300, child := some 4 },
  { sourceId := 0, spec := ⟨49, 100, 11, 840, []⟩, rule := .prefix, base := .absorb, H := 49, t := 100, used := 14417, extension := [[4, 840, 17777, 139, 230]] },
  { sourceId := 0, spec := ⟨50, 100, 11, 1128, []⟩, rule := .peel, x := 288, child := some 6 },
  { sourceId := 0, spec := ⟨48, 70, 87, 781, []⟩, rule := .prefix, base := .seed, H := 48, t := 70, used := 13522, extension := [[4, 781, 16646, 136, 242]], seed := some 29 },
  { sourceId := 0, spec := ⟨49, 70, 87, 1058, []⟩, rule := .peel, x := 277, child := some 8 },
  { sourceId := 0, spec := ⟨47, 83, 37, 710, []⟩, rule := .prefix, base := .absorb, H := 47, t := 83, used := 12704, extension := [[4, 710, 15544, 133, 272]] },
  { sourceId := 0, spec := ⟨48, 83, 37, 975, []⟩, rule := .peel, x := 265, child := some 10 },
  { sourceId := 0, spec := ⟨47, 62, 87, 913, []⟩, rule := .prefix, base := .seed, H := 47, t := 62, used := 12161, extension := [[4, 913, 15813, 133, 3]], seed := some 28 },
  { sourceId := 0, spec := ⟨45, 53, 102, 617, []⟩, rule := .prefix, base := .seed, H := 45, t := 53, used := 11117, extension := [[4, 617, 13585, 127, 224]], seed := some 28 },
  { sourceId := 0, spec := ⟨46, 53, 102, 860, []⟩, rule := .peel, x := 243, child := some 13 },
  { sourceId := 0, spec := ⟨45, 83, 3, 777, []⟩, rule := .prefix, base := .absorb, H := 45, t := 83, used := 10670, extension := [[4, 777, 13778, 127, 31]] },
  { sourceId := 0, spec := ⟨44, 80, 1, 697, []⟩, rule := .prefix, base := .absorb, H := 44, t := 80, used := 9962, extension := [[4, 697, 12750, 124, 122]] },
  { sourceId := 0, spec := ⟨43, 47, 87, 650, []⟩, rule := .prefix, base := .seed, H := 43, t := 47, used := 9254, extension := [[4, 650, 11854, 121, 124]], seed := some 24 },
  { sourceId := 0, spec := ⟨42, 65, 24, 585, []⟩, rule := .prefix, base := .absorb, H := 42, t := 65, used := 8630, extension := [[4, 585, 10970, 118, 156]] },
  { sourceId := 0, spec := ⟨41, 53, 49, 532, []⟩, rule := .prefix, base := .seed, H := 41, t := 53, used := 8006, extension := [[4, 532, 10134, 115, 181]], seed := some 20 },
  { sourceId := 0, spec := ⟨40, 51, 45, 481, []⟩, rule := .prefix, base := .seed, H := 40, t := 51, used := 7422, extension := [[4, 481, 9346, 112, 198]], seed := some 20 },
  { sourceId := 0, spec := ⟨39, 58, 15, 423, []⟩, rule := .prefix, base := .absorb, H := 39, t := 58, used := 6877, extension := [[4, 423, 8569, 109, 243]] },
  { sourceId := 0, spec := ⟨38, 38, 64, 385, []⟩, rule := .prefix, base := .seed, H := 38, t := 38, used := 6332, extension := [[4, 385, 7872, 106, 246]], seed := some 18 },
  { sourceId := 0, spec := ⟨37, 28, 84, 357, []⟩, rule := .prefix, base := .seed, H := 37, t := 28, used := 5824, extension := [[4, 357, 7252, 103, 209]], seed := some 18 },
  { sourceId := 0, spec := ⟨36, 49, 14, 308, []⟩, rule := .prefix, base := .absorb, H := 36, t := 49, used := 5376, extension := [[4, 308, 6608, 100, 232]] },
  { sourceId := 0, spec := ⟨35, 44, 20, 264, []⟩, rule := .prefix, base := .absorb, H := 35, t := 44, used := 4928, extension := [[4, 264, 5984, 97, 270]] },
  { sourceId := 0, spec := ⟨34, 47, 3, 217, []⟩, rule := .prefix, base := .absorb, H := 34, t := 47, used := 4514, extension := [[4, 217, 5382, 94, 320]] },
  { sourceId := 0, spec := ⟨33, 37, 24, 180, []⟩, rule := .prefix, base := .seed, H := 33, t := 37, used := 4111, extension := [[4, 180, 4831, 91, 352]], seed := some 17 },
  { sourceId := 0, spec := ⟨32, 35, 22, 145, []⟩, rule := .prefix, base := .seed, H := 32, t := 35, used := 3740, extension := [[4, 145, 4320, 88, 376]], seed := some 17 },
  { sourceId := 0, spec := ⟨31, 40, 0, 105, []⟩, rule := .prefix, base := .absorb, H := 31, t := 40, used := 3400, extension := [[4, 105, 3820, 85, 420]] },
  { sourceId := 0, spec := ⟨30, 33, 13, 72, []⟩, rule := .prefix, base := .absorb, H := 30, t := 33, used := 3070, extension := [[4, 72, 3358, 82, 456]] },
  { sourceId := 0, spec := ⟨29, 33, 6, 39, []⟩, rule := .prefix, base := .absorb, H := 29, t := 33, used := 2769, extension := [[4, 39, 2925, 79, 492]] },
  { sourceId := 0, spec := ⟨28, 14, 54, 25, []⟩, rule := .prefix, base := .seed, H := 28, t := 14, used := 2468, extension := [[4, 25, 2568, 76, 480]], seed := some 13 },
  { sourceId := 0, spec := ⟨27, 25, 4, 0, [⟨.absorb, 49, 6, 1, []⟩]⟩, rule := .prefix, base := .absorb, H := 27, t := 31, used := 2219 },
  { sourceId := 0, spec := ⟨52, 120, 1, 916, []⟩, rule := .prefix, base := .absorb, H := 52, t := 120, used := 17810, extension := [[4, 916, 21474, 148, 182]] },
  { sourceId := 0, spec := ⟨53, 120, 1, 1237, []⟩, rule := .peel, x := 321, child := some 34 }
]

private def quarticPredecessor5 : RootLiteral where
  key := ⟨4, 51, 1663⟩
  step := ⟨false, 1542, 121, [], -138, -2⟩
  leftPath := .split ⟨4, 50, 1542, 121, [], .enhanced, false, -138⟩ ⟨1428, 116, -9⟩
    (.split ⟨4, 49, 1428, 230, [], .cone, false, -9⟩ ⟨1323, 209, 0⟩
    (.split ⟨4, 48, 1323, 314, [], .cone, false, 0⟩ ⟨1228, 276, 0⟩
    (.split ⟨4, 47, 1228, 371, [], .cone, false, 0⟩ ⟨1128, 360, 0⟩
    (.split ⟨4, 46, 1128, 460, [], .cone, false, 0⟩ ⟨1058, 373, 0⟩
    (.split ⟨4, 45, 1058, 443, [], .cone, false, 0⟩ ⟨975, 406, 0⟩
    (.split ⟨4, 44, 975, 489, [], .cone, false, 0⟩ ⟨913, 402, 0⟩
    (.split ⟨4, 43, 913, 464, [], .cone, false, 0⟩ ⟨860, 362, 0⟩
    (.split ⟨4, 42, 860, 415, [], .cone, false, 0⟩ ⟨777, 412, 0⟩
    (.split ⟨4, 41, 777, 495, [], .cone, false, 0⟩ ⟨697, 494, 0⟩
    (.split ⟨4, 40, 697, 574, [], .cone, false, 0⟩ ⟨650, 487, 0⟩
    (.split ⟨4, 39, 650, 534, [], .cone, false, 0⟩ ⟨585, 510, 0⟩
    (.split ⟨4, 38, 585, 575, [], .cone, false, 0⟩ ⟨532, 526, 0⟩
    (.split ⟨4, 37, 532, 579, [], .cone, false, 0⟩ ⟨481, 534, 0⟩
    (.split ⟨4, 36, 481, 585, [], .cone, false, 0⟩ ⟨423, 570, 0⟩
    (.split ⟨4, 35, 423, 628, [], .cone, false, 0⟩ ⟨385, 564, 0⟩
    (.split ⟨4, 34, 385, 602, [], .cone, false, 0⟩ ⟨357, 518, 0⟩
    (.split ⟨4, 33, 357, 546, [], .cone, false, 0⟩ ⟨308, 532, 0⟩
    (.split ⟨4, 32, 308, 581, [], .cone, false, 0⟩ ⟨264, 561, 0⟩
    (.split ⟨4, 31, 264, 605, [], .cone, false, 0⟩ ⟨217, 602, 0⟩
    (.split ⟨4, 30, 217, 649, [], .cone, false, 0⟩ ⟨180, 625, 0⟩
    (.split ⟨4, 29, 180, 662, [], .cone, false, 0⟩ ⟨145, 640, 0⟩
    (.split ⟨4, 28, 145, 675, [], .cone, false, 0⟩ ⟨105, 675, 0⟩
    (.split ⟨4, 27, 105, 715, [], .cone, false, 0⟩ ⟨72, 702, 0⟩
    (.split ⟨4, 26, 72, 735, [], .cone, false, 0⟩ ⟨39, 729, 0⟩
    (.split ⟨4, 25, 39, 762, [], .cone, false, 0⟩ ⟨25, 708, 0⟩
    (.terminal ⟨4, 24, 25, 722, [], .cone, false, 0⟩ (.paired 706 6 4)))))))))))))))))))))))))))
  rightPath := .split ⟨51, 3, 121, 1542, [], .tangent, true, -2⟩ ⟨1, 305, 0⟩
    (.terminal ⟨51, 2, 1, 425, [], .cone, true, 0⟩ .square)
  target := 0
  links := [⟨true, 0, false, 1⟩, ⟨true, 1, false, 3⟩, ⟨true, 2, false, 5⟩, ⟨true, 3, false, 7⟩, ⟨true, 4, false, 9⟩, ⟨true, 5, false, 11⟩, ⟨true, 6, false, 12⟩, ⟨true, 7, false, 14⟩, ⟨true, 8, false, 15⟩, ⟨true, 9, false, 16⟩, ⟨true, 10, false, 17⟩, ⟨true, 11, false, 18⟩, ⟨true, 12, false, 19⟩, ⟨true, 13, false, 20⟩, ⟨true, 14, false, 21⟩, ⟨true, 15, false, 22⟩, ⟨true, 16, false, 23⟩, ⟨true, 17, false, 24⟩, ⟨true, 18, false, 25⟩, ⟨true, 19, false, 26⟩, ⟨true, 20, false, 27⟩, ⟨true, 21, false, 28⟩, ⟨true, 22, false, 29⟩, ⟨true, 23, false, 30⟩, ⟨true, 24, false, 31⟩, ⟨true, 25, false, 32⟩, ⟨true, 26, true, 33⟩, ⟨false, 0, false, 35⟩]
  quarticNodes := []

private theorem quarticPredecessor_checked5 :
    (FiniteRoute.ordinary quarticPredecessor5).check quarticPredecessorPlans5 = true := by
  decide +kernel

/-- The remaining sibling and right suffix are checked with the existing
rectangular replay. -/
private def historicalPilotLeft5 : MixedPath :=
  .split ⟨5, 53, 16908, 1562, [⟨.multi 4, 1⟩], .enhanced, false, 0⟩ ⟨15476, 1358, 0⟩
    (.split ⟨5, 52, 15476, 2790, [], .cone, false, 0⟩ ⟨14079, 2749, 0⟩
    (.split ⟨5, 51, 14079, 4146, [], .cone, false, 0⟩ ⟨12750, 4132, 0⟩
    (.split ⟨5, 50, 12750, 5461, [], .cone, false, 0⟩ ⟨11510, 5381, 0⟩
    (.split ⟨5, 49, 11510, 6621, [], .cone, false, 0⟩ ⟨10339, 6543, 0⟩
    (.split ⟨5, 48, 10339, 7714, [], .cone, false, 0⟩ ⟨9216, 7710, 0⟩
    (.split ⟨5, 47, 9216, 8833, [], .cone, false, 0⟩ ⟨8178, 8748, 0⟩
    (.split ⟨5, 46, 8178, 9786, [], .cone, false, 0⟩ ⟨7199, 9712, 0⟩
    (.split ⟨5, 45, 7199, 10691, [], .cone, false, 0⟩ ⟨6264, 10677, 0⟩
    (.split ⟨5, 44, 6264, 11612, [], .cone, false, 0⟩ ⟨5390, 11582, 0⟩
    (.split ⟨5, 43, 5390, 12456, [], .cone, false, 0⟩ ⟨4601, 12307, 0⟩
    (.split ⟨5, 42, 4601, 13096, [], .cone, false, 0⟩ ⟨3843, 13030, 0⟩
    (.split ⟨5, 41, 3843, 13788, [], .cone, false, 0⟩ ⟨3157, 13636, 0⟩
    (.split ⟨5, 40, 3157, 14322, [], .cone, false, 0⟩ ⟨2488, 14290, 0⟩
    (.split ⟨5, 39, 2488, 14959, [], .cone, false, 0⟩ ⟨1872, 14898, 0⟩
    (.split ⟨5, 38, 1872, 15514, [], .cone, false, 0⟩ ⟨1311, 15408, 0⟩
    (.split ⟨5, 37, 1311, 15969, [], .cone, false, 0⟩ ⟨814, 15775, 0⟩
    (.split ⟨5, 36, 814, 16272, [], .cone, false, 0⟩ ⟨333, 16169, 0⟩
    (.terminal ⟨5, 35, 333, 16650, [], .cone, false, 0⟩ (.paired 16117 7 519)))))))))))))))))))


private def cubicState18474 : MixedState :=
  ⟨54,3,4,7148,[⟨.multi 4,1⟩],.cone,true,0⟩

private def cubicStep18474 : InternalStep := ⟨1,474,0⟩

private def cubicRight18474 : RightSystem :=
  ⟨27720,[(3,160),(1,54),(6674,4),(1,16)],474,0⟩

private def cubicTerminal18474 : MixedPath :=
  .terminal ⟨54,2,1,477,[],.cone,true,0⟩ .square

private def cubicPlans18474 : Array PlanLiteral := #[
  { sourceId := 12677, spec := ⟨55,3,1,6183,[⟨.localCube,16,1,10,[4,24,2,6]⟩]⟩,
    rule := .orbitExtension, H := 55, t := 3, extension := [[0,0,1],[1,1],[2,6183]] },
  { sourceId := 12678, spec := ⟨56,3,1,6674,[⟨.localCube,16,1,10,[4,24,2,6]⟩]⟩,
    rule := .peel, x := 491, leftRank := 25763, rightRank := 1483, child := some 0 }
]

private theorem checkedCubic18474 :
    supportedLocalOverride cubicPlans18474 cubicState18474 cubicStep18474 cubicRight18474
      ⟨false,1,false,1⟩ = true := by decide +kernel

/-- Upper critical order of Gr(5,59), including the supported local cubic
peel at R1 of the historical route. -/
theorem historical_quartic_root_5_54_18474 (K : Type*) [Field K] [CharZero K]
    (compute : ExtendedComputeOK) : AchievesRoot K ⟨5,54,18474⟩ := by
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have previous : AchievesRoot K ⟨4,51,1663⟩ :=
    FiniteRoute.sound compute quarticPredecessor_checked5
  have left := MixedPath.sound_correlated_full_rectangular_closed (K := K) (p := historicalPilotLeft5)
    compute.original (by decide +kernel) (by decide +kernel)
  have leaf := MixedPath.sound_correlated_full_rectangular_closed (K := K) (p := cubicTerminal18474)
    compute.original (by decide +kernel) (by decide +kernel)
  have tail : CorrelatedAchieves K cubicState18474 :=
    supported_local_override_sound compute.original cubicPlans18474 (by decide +kernel)
      (by decide +kernel) checkedCubic18474 leaf
  have witness := quartic_marked_nonradial (K := K) (s := 4) (m := 47) (t := 1562) (b := 11318)
    (r := 320210) (R := 333534) (P := 213)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (quartic_product_prefix_of_achieves (by decide) (by decide) (by decide) previous)
    (by decide) (by decide) (by decide) (by decide)
  have right := quartic_marked_signed_single (K := K) (s := 4) (m := 47) (a := 1562)
    (b := 16908) (α := 4) (β := 5590) (r := 389488) (by decide) 68 0
    cubicState18474
    ⟨395010, [(1558,213),(4,54),(11318,5),(1,828)],5590,68⟩
    (by decide) rfl (by decide +kernel) (by decide) witness tail
  exact RootStep.sound_correlated (key := ⟨5,54,18474⟩)
    (step := ⟨false,16908,1566,[⟨.multi 4,1⟩],0,68⟩) (by decide +kernel) left right

/-- Checked independent quartic predecessor from `Final141ForwardChainWitnesses.jsonl.gz`. -/

private def directPlans1322 : Array PlanLiteral := #[
  { sourceId := 0, spec := ⟨47, 73, 86, 0, []⟩, rule := .seed, seed := some 29 },
  { sourceId := 0, spec := ⟨47, 68, 86, 611, [⟨.radials, 265, 1, 5, [5, 40, 2, 8]⟩]⟩, rule := .frozenPrefix, H := 47, t := 73, used := 13179, child := some 0 },
  { sourceId := 0, spec := ⟨48, 68, 86, 873, [⟨.radials, 270, 1, 5, [5, 40, 2, 8]⟩]⟩, rule := .peel, x := 262, child := some 1, leftRank := 15885, rightRank := 1081 },
  { sourceId := 0, spec := ⟨49, 68, 86, 1150, [⟨.radials, 275, 1, 5, [5, 40, 2, 8]⟩]⟩, rule := .peel, x := 277, child := some 2, leftRank := 17243, rightRank := 1126 },
  { sourceId := 0, spec := ⟨46, 85, 31, 551, []⟩, rule := .prefix, base := .absorb, H := 46, t := 85, used := 12414 },
  { sourceId := 0, spec := ⟨47, 85, 31, 800, []⟩, rule := .peel, x := 249, child := some 4 },
  { sourceId := 0, spec := ⟨48, 85, 31, 1065, []⟩, rule := .peel, x := 265, child := some 5 },
  { sourceId := 0, spec := ⟨45, 64, 81, 508, []⟩, rule := .prefix, base := .seed, H := 45, t := 64, used := 11611, extension := [[4, 508, 13643, 127, 166]], seed := some 28 },
  { sourceId := 0, spec := ⟨46, 64, 81, 747, []⟩, rule := .peel, x := 239, child := some 7, quotient := 45 },
  { sourceId := 0, spec := ⟨47, 64, 81, 1001, []⟩, rule := .peel, x := 254, child := some 8, quotient := 46 },
  { sourceId := 0, spec := ⟨44, 55, 96, 475, []⟩, rule := .prefix, base := .seed, H := 44, t := 55, used := 10852, extension := [[4, 475, 12752, 124, 120]], seed := some 28 },
  { sourceId := 0, spec := ⟨45, 55, 96, 703, []⟩, rule := .peel, x := 228, child := some 10, quotient := 44 },
  { sourceId := 0, spec := ⟨46, 55, 96, 946, []⟩, rule := .peel, x := 243, child := some 11, quotient := 45 },
  { sourceId := 0, spec := ⟨43, 71, 38, 427, []⟩, rule := .prefix, base := .seed, H := 43, t := 71, used := 10149, extension := [[4, 427, 11857, 121, 121]], seed := some 26 },
  { sourceId := 0, spec := ⟨44, 71, 38, 644, []⟩, rule := .peel, x := 217, child := some 13, quotient := 43 },
  { sourceId := 0, spec := ⟨45, 71, 38, 875, []⟩, rule := .peel, x := 231, child := some 14, quotient := 44 },
  { sourceId := 0, spec := ⟨42, 55, 74, 392, []⟩, rule := .prefix, base := .seed, H := 42, t := 55, used := 9450, extension := [[4, 392, 11018, 118, 108]], seed := some 24 },
  { sourceId := 0, spec := ⟨43, 55, 74, 599, []⟩, rule := .peel, x := 207, child := some 16, quotient := 42 },
  { sourceId := 0, spec := ⟨44, 55, 74, 820, []⟩, rule := .peel, x := 221, child := some 17, quotient := 43 },
  { sourceId := 0, spec := ⟨41, 50, 78, 362, []⟩, rule := .prefix, base := .seed, H := 41, t := 50, used := 8792, extension := [[4, 362, 10240, 115, 75]], seed := some 24 },
  { sourceId := 0, spec := ⟨42, 50, 78, 559, []⟩, rule := .peel, x := 197, child := some 19, quotient := 41 },
  { sourceId := 0, spec := ⟨43, 50, 78, 770, []⟩, rule := .peel, x := 211, child := some 20, quotient := 42 },
  { sourceId := 0, spec := ⟨40, 68, 15, 315, []⟩, rule := .prefix, base := .absorb, H := 40, t := 68, used := 8186 },
  { sourceId := 0, spec := ⟨41, 68, 15, 502, []⟩, rule := .peel, x := 187, child := some 22 },
  { sourceId := 0, spec := ⟨42, 68, 15, 702, []⟩, rule := .peel, x := 200, child := some 23 },
  { sourceId := 0, spec := ⟨39, 56, 40, 279, []⟩, rule := .prefix, base := .seed, H := 39, t := 56, used := 7584, extension := [[4, 279, 8700, 109, 112]], seed := some 22 },
  { sourceId := 0, spec := ⟨40, 56, 40, 456, []⟩, rule := .peel, x := 177, child := some 25, quotient := 39 },
  { sourceId := 0, spec := ⟨41, 56, 40, 646, []⟩, rule := .peel, x := 190, child := some 26, quotient := 40 },
  { sourceId := 0, spec := ⟨38, 54, 36, 243, []⟩, rule := .prefix, base := .seed, H := 38, t := 54, used := 7020, extension := [[4, 243, 7992, 106, 126]], seed := some 20 },
  { sourceId := 0, spec := ⟨39, 54, 36, 411, []⟩, rule := .peel, x := 168, child := some 28, quotient := 38 },
  { sourceId := 0, spec := ⟨40, 54, 36, 592, []⟩, rule := .peel, x := 181, child := some 29, quotient := 39 },
  { sourceId := 0, spec := ⟨37, 61, 6, 201, []⟩, rule := .prefix, base := .absorb, H := 37, t := 61, used := 6493 },
  { sourceId := 0, spec := ⟨38, 61, 6, 360, []⟩, rule := .peel, x := 159, child := some 31 },
  { sourceId := 0, spec := ⟨39, 61, 6, 531, []⟩, rule := .peel, x := 171, child := some 32 },
  { sourceId := 0, spec := ⟨37, 41, 55, 328, []⟩, rule := .prefix, base := .seed, H := 37, t := 41, used := 6148, extension := [[4, 328, 7460, 103, 1]], seed := some 20 },
  { sourceId := 0, spec := ⟨38, 41, 55, 490, []⟩, rule := .peel, x := 162, child := some 34, quotient := 37 },
  { sourceId := 0, spec := ⟨35, 31, 75, 163, []⟩, rule := .prefix, base := .seed, H := 35, t := 31, used := 5482, extension := [[4, 163, 6134, 97, 120]], seed := some 18 },
  { sourceId := 0, spec := ⟨36, 31, 75, 305, []⟩, rule := .peel, x := 142, child := some 36, quotient := 35 },
  { sourceId := 0, spec := ⟨37, 31, 75, 459, []⟩, rule := .peel, x := 154, child := some 37, quotient := 36 },
  { sourceId := 0, spec := ⟨34, 52, 5, 130, []⟩, rule := .prefix, base := .absorb, H := 34, t := 52, used := 5048 },
  { sourceId := 0, spec := ⟨35, 52, 5, 263, []⟩, rule := .peel, x := 133, child := some 39 },
  { sourceId := 0, spec := ⟨36, 52, 5, 407, []⟩, rule := .peel, x := 144, child := some 40 },
  { sourceId := 0, spec := ⟨34, 47, 11, 224, []⟩, rule := .prefix, base := .absorb, H := 34, t := 47, used := 4770 },
  { sourceId := 0, spec := ⟨35, 47, 11, 360, []⟩, rule := .peel, x := 136, child := some 42 },
  { sourceId := 0, spec := ⟨33, 19, 84, 212, []⟩, rule := .prefix, base := .seed, H := 33, t := 19, used := 4333, extension := [[4, 212, 5181, 91, 2]], seed := some 16 },
  { sourceId := 0, spec := ⟨34, 19, 84, 341, []⟩, rule := .peel, x := 129, child := some 44, quotient := 33 },
  { sourceId := 0, spec := ⟨32, 41, 12, 180, []⟩, rule := .prefix, base := .absorb, H := 32, t := 41, used := 3968 },
  { sourceId := 0, spec := ⟨33, 41, 12, 300, []⟩, rule := .peel, x := 120, child := some 46 },
  { sourceId := 0, spec := ⟨31, 39, 10, 149, []⟩, rule := .prefix, base := .absorb, H := 31, t := 39, used := 3605 },
  { sourceId := 0, spec := ⟨32, 39, 10, 261, []⟩, rule := .peel, x := 112, child := some 48 },
  { sourceId := 0, spec := ⟨30, 16, 69, 139, []⟩, rule := .prefix, base := .seed, H := 30, t := 16, used := 3244, extension := [[4, 139, 3800, 82, 14]], seed := some 16 },
  { sourceId := 0, spec := ⟨31, 16, 69, 245, []⟩, rule := .peel, x := 106, child := some 50, quotient := 30 },
  { sourceId := 0, spec := ⟨29, 29, 24, 118, []⟩, rule := .prefix, base := .seed, H := 29, t := 29, used := 2939, extension := [[4, 118, 3411, 79, 6]], seed := some 15 },
  { sourceId := 0, spec := ⟨30, 29, 24, 216, []⟩, rule := .peel, x := 98, child := some 52, quotient := 29 },
  { sourceId := 0, spec := ⟨27, 21, 40, 22, []⟩, rule := .prefix, base := .seed, H := 27, t := 21, used := 2533, extension := [[4, 22, 2621, 73, 85]], seed := some 14 },
  { sourceId := 0, spec := ⟨28, 21, 40, 104, []⟩, rule := .peel, x := 82, child := some 54, quotient := 27 },
  { sourceId := 0, spec := ⟨29, 21, 40, 195, []⟩, rule := .peel, x := 91, child := some 55, quotient := 28 },
  { sourceId := 0, spec := ⟨26, 20, 36, 14, []⟩, rule := .prefix, base := .seed, H := 26, t := 20, used := 2264, extension := [[4, 14, 2320, 70, 70]], seed := some 12 },
  { sourceId := 0, spec := ⟨27, 20, 36, 90, []⟩, rule := .peel, x := 76, child := some 57, quotient := 26 },
  { sourceId := 0, spec := ⟨28, 20, 36, 175, []⟩, rule := .peel, x := 85, child := some 58, quotient := 27 },
  { sourceId := 0, spec := ⟨25, 25, 15, 2, []⟩, rule := .prefix, base := .seed, H := 25, t := 25, used := 2020, extension := [[4, 2, 2028, 67, 71]], seed := some 11 },
  { sourceId := 0, spec := ⟨26, 25, 15, 72, []⟩, rule := .peel, x := 70, child := some 60, quotient := 25 },
  { sourceId := 0, spec := ⟨27, 25, 15, 150, []⟩, rule := .peel, x := 78, child := some 61, quotient := 26 },
  { sourceId := 0, spec := ⟨24, 12, 46, 2, []⟩, rule := .prefix, base := .seed, H := 24, t := 12, used := 1780, extension := [[4, 2, 1788, 64, 44]], seed := some 10 },
  { sourceId := 0, spec := ⟨25, 12, 46, 66, []⟩, rule := .peel, x := 64, child := some 63, quotient := 24 },
  { sourceId := 0, spec := ⟨26, 12, 46, 138, []⟩, rule := .peel, x := 72, child := some 64, quotient := 25 },
  { sourceId := 0, spec := ⟨23, 6, 57, 6, []⟩, rule := .prefix, base := .seed, H := 23, t := 6, used := 1563, extension := [[4, 6, 1587, 61, 1]], seed := some 9 },
  { sourceId := 0, spec := ⟨24, 6, 57, 65, []⟩, rule := .peel, x := 59, child := some 66, quotient := 23 },
  { sourceId := 0, spec := ⟨25, 6, 57, 132, []⟩, rule := .peel, x := 67, child := some 67, quotient := 24 },
  { sourceId := 0, spec := ⟨22, 20, 11, 0, []⟩, rule := .prefix, base := .seed, H := 22, t := 20, used := 1380, seed := some 8 },
  { sourceId := 0, spec := ⟨23, 20, 11, 52, []⟩, rule := .peel, x := 52, child := some 69, quotient := 22 },
  { sourceId := 0, spec := ⟨24, 20, 11, 112, []⟩, rule := .peel, x := 60, child := some 70, quotient := 23 },
  { sourceId := 0, spec := ⟨21, 17, 14, 0, []⟩, rule := .prefix, base := .seed, H := 21, t := 17, used := 1201, seed := some 7 },
  { sourceId := 0, spec := ⟨22, 17, 14, 40, []⟩, rule := .peel, x := 40, child := some 72, quotient := 21 },
  { sourceId := 0, spec := ⟨23, 17, 14, 95, []⟩, rule := .peel, x := 55, child := some 73, quotient := 22 },
  { sourceId := 0, spec := ⟨20, 19, 3, 0, []⟩, rule := .prefix, base := .seed, H := 20, t := 19, used := 1042, seed := some 6 },
  { sourceId := 0, spec := ⟨21, 19, 3, 26, []⟩, rule := .peel, x := 26, child := some 75, quotient := 20 },
  { sourceId := 0, spec := ⟨22, 19, 3, 76, []⟩, rule := .peel, x := 50, child := some 76, quotient := 21 },
  { sourceId := 0, spec := ⟨19, 13, 15, 0, []⟩, rule := .prefix, base := .seed, H := 19, t := 13, used := 892, seed := some 5 },
  { sourceId := 0, spec := ⟨20, 13, 15, 18, []⟩, rule := .peel, x := 18, child := some 78, quotient := 19 },
  { sourceId := 0, spec := ⟨21, 13, 15, 63, []⟩, rule := .peel, x := 45, child := some 79, quotient := 20 },
  { sourceId := 0, spec := ⟨18, 12, 13, 0, []⟩, rule := .prefix, base := .seed, H := 18, t := 12, used := 760, seed := some 3 },
  { sourceId := 0, spec := ⟨19, 12, 13, 11, []⟩, rule := .peel, x := 11, child := some 81, quotient := 18 },
  { sourceId := 0, spec := ⟨20, 12, 13, 51, []⟩, rule := .peel, x := 40, child := some 82, quotient := 19 },
  { sourceId := 0, spec := ⟨18, 15, 0, 0, []⟩, rule := .prefix, base := .absorb, H := 18, t := 15, used := 690 },
  { sourceId := 0, spec := ⟨19, 15, 0, 36, []⟩, rule := .peel, x := 36, child := some 84 },
  { sourceId := 0, spec := ⟨17, 11, 7, 0, []⟩, rule := .prefix, base := .seed, H := 17, t := 11, used := 578, seed := some 2 },
  { sourceId := 0, spec := ⟨18, 11, 7, 25, []⟩, rule := .peel, x := 25, child := some 86, quotient := 17 },
  { sourceId := 0, spec := ⟨16, 11, 3, 0, []⟩, rule := .prefix, base := .absorb, H := 16, t := 11, used := 482 },
  { sourceId := 0, spec := ⟨17, 11, 3, 14, []⟩, rule := .peel, x := 14, child := some 88 },
  { sourceId := 0, spec := ⟨15, 1, 27, 0, []⟩, rule := .prefix, base := .seed, H := 15, t := 1, used := 388, seed := some 0 },
  { sourceId := 0, spec := ⟨16, 1, 27, 13, []⟩, rule := .peel, x := 13, child := some 90, quotient := 15 },
  { sourceId := 0, spec := ⟨14, 8, 4, 0, []⟩, rule := .prefix, base := .seed, H := 14, t := 8, used := 320, seed := some 1 },
  { sourceId := 0, spec := ⟨15, 8, 4, 5, []⟩, rule := .peel, x := 5, child := some 92, quotient := 14 },
  { sourceId := 0, spec := ⟨14, 5, 9, 0, []⟩, rule := .prefix, base := .seed, H := 14, t := 5, used := 278, seed := some 1 },
  { sourceId := 0, spec := ⟨48, 99, 5, 795, []⟩, rule := .prefix, base := .absorb, H := 48, t := 99, used := 13694 },
  { sourceId := 0, spec := ⟨49, 99, 0, 930, [⟨.tangentGroup, 655, 1, 11, [5, 40, 2, 8]⟩]⟩, rule := .commonLine, x := 135, child := some 95, group := some 0, removed := 5, quotient := 38, leftRank := 17009, rightRank := 1127 }]

private def directPred1322 : RootLiteral where
  key := ⟨4,47,1322⟩
  step := ⟨false, 1218, 104, [⟨.multi 5, 1⟩], -42, 0⟩
  leftPath := .split ⟨4, 46, 1218, 99, [⟨.multi 5, 1⟩], .enhanced, false, -42⟩ ⟨1150, 13, 0⟩
    (.split ⟨4, 45, 1150, 81, [], .cone, false, 0⟩ ⟨1065, 50, 0⟩
    (.split ⟨4, 44, 1065, 135, [], .cone, false, 0⟩ ⟨1001, 54, 0⟩
    (.split ⟨4, 43, 1001, 118, [], .cone, false, 0⟩ ⟨946, 22, 0⟩
    (.split ⟨4, 42, 946, 77, [], .cone, false, 0⟩ ⟨875, 39, 0⟩
    (.split ⟨4, 41, 875, 110, [], .cone, false, 0⟩ ⟨820, 36, 0⟩
    (.split ⟨4, 40, 820, 91, [], .cone, false, 0⟩ ⟨770, 13, 0⟩
    (.split ⟨4, 39, 770, 63, [], .cone, false, 0⟩ ⟨702, 48, 0⟩
    (.split ⟨4, 38, 702, 116, [], .cone, false, 0⟩ ⟨646, 76, 0⟩
    (.split ⟨4, 37, 646, 132, [], .cone, false, 0⟩ ⟨592, 96, 0⟩
    (.split ⟨4, 36, 592, 150, [], .cone, false, 0⟩ ⟨531, 144, 0⟩
    (.split ⟨4, 35, 531, 205, [], .cone, false, 0⟩ ⟨490, 150, 0⟩
    (.split ⟨4, 34, 490, 191, [], .cone, false, 0⟩ ⟨459, 116, 0⟩
    (.split ⟨4, 33, 459, 147, [], .cone, false, 0⟩ ⟨407, 142, 0⟩
    (.split ⟨4, 32, 407, 194, [], .cone, false, 0⟩ ⟨360, 183, 0⟩
    (.split ⟨4, 31, 360, 230, [], .cone, false, 0⟩ ⟨341, 146, 0⟩
    (.split ⟨4, 30, 341, 165, [], .cone, false, 0⟩ ⟨300, 153, 0⟩
    (.split ⟨4, 29, 300, 194, [], .cone, false, 0⟩ ⟨261, 184, 0⟩
    (.split ⟨4, 28, 261, 223, [], .cone, false, 0⟩ ⟨245, 154, 0⟩
    (.split ⟨4, 27, 245, 170, [], .cone, false, 0⟩ ⟨216, 146, 0⟩
    (.split ⟨4, 26, 216, 175, [], .cone, false, 0⟩ ⟨195, 135, 0⟩
    (.split ⟨4, 25, 195, 156, [], .cone, false, 0⟩ ⟨175, 120, 0⟩
    (.split ⟨4, 24, 175, 140, [], .cone, false, 0⟩ ⟨150, 125, 0⟩
    (.split ⟨4, 23, 150, 150, [], .cone, false, 0⟩ ⟨138, 104, 0⟩
    (.split ⟨4, 22, 138, 116, [], .cone, false, 0⟩ ⟨132, 59, 0⟩
    (.split ⟨4, 21, 132, 65, [], .cone, false, 0⟩ ⟨112, 54, 0⟩
    (.split ⟨4, 20, 112, 74, [], .cone, false, 0⟩ ⟨95, 60, 0⟩
    (.split ⟨4, 19, 95, 77, [], .cone, false, 0⟩ ⟨76, 74, 0⟩
    (.split ⟨4, 18, 76, 93, [], .cone, false, 0⟩ ⟨63, 78, 0⟩
    (.split ⟨4, 17, 63, 91, [], .cone, false, 0⟩ ⟨51, 78, 0⟩
    (.split ⟨4, 16, 51, 90, [], .cone, false, 0⟩ ⟨36, 90, 0⟩
    (.split ⟨4, 15, 36, 105, [], .cone, false, 0⟩ ⟨25, 98, 0⟩
    (.split ⟨4, 14, 25, 109, [], .cone, false, 0⟩ ⟨14, 106, 0⟩
    (.split ⟨4, 13, 14, 117, [], .cone, false, 0⟩ ⟨13, 90, 0⟩
    (.split ⟨4, 12, 13, 91, [], .cone, false, 0⟩ ⟨5, 87, 0⟩
    (.terminal ⟨4, 11, 5, 95, [], .cone, false, 0⟩ (.paired 86 0 9))))))))))))))))))))))))))))))))))))
  rightPath := .split ⟨47, 3, 99, 1218, [⟨.multi 5, 1⟩], .tangent, true, 0⟩ ⟨0, 288, 0⟩
    (.terminal ⟨47, 2, 0, 387, [⟨.multi 5, 1⟩], .cone, true, 0⟩ (.groupedSquare [0]))
  target := 0
  links := [⟨true, 0, false, 3⟩, ⟨true, 1, false, 6⟩, ⟨true, 2, false, 9⟩, ⟨true, 3, false, 12⟩, ⟨true, 4, false, 15⟩, ⟨true, 5, false, 18⟩, ⟨true, 6, false, 21⟩, ⟨true, 7, false, 24⟩, ⟨true, 8, false, 27⟩, ⟨true, 9, false, 30⟩, ⟨true, 10, false, 33⟩, ⟨true, 11, false, 35⟩, ⟨true, 12, false, 38⟩, ⟨true, 13, false, 41⟩, ⟨true, 14, false, 43⟩, ⟨true, 15, false, 45⟩, ⟨true, 16, false, 47⟩, ⟨true, 17, false, 49⟩, ⟨true, 18, false, 51⟩, ⟨true, 19, false, 53⟩, ⟨true, 20, false, 56⟩, ⟨true, 21, false, 59⟩, ⟨true, 22, false, 62⟩, ⟨true, 23, false, 65⟩, ⟨true, 24, false, 68⟩, ⟨true, 25, false, 71⟩, ⟨true, 26, false, 74⟩, ⟨true, 27, false, 77⟩, ⟨true, 28, false, 80⟩, ⟨true, 29, false, 83⟩, ⟨true, 30, false, 85⟩, ⟨true, 31, false, 87⟩, ⟨true, 32, false, 89⟩, ⟨true, 33, false, 91⟩, ⟨true, 34, false, 93⟩, ⟨true, 35, true, 94⟩, ⟨false, 0, false, 96⟩]
  quarticNodes := []

private theorem directPredChecked1322 :
    (FiniteRoute.ordinary directPred1322).check directPlans1322 = true := by decide +kernel
private def fourLeft13859 : MixedPath :=
  .split ⟨5, 49, 12599, 1258, [⟨.four, 1⟩], .enhanced, false, -152⟩ ⟨11417, 1230, 0⟩
    (.split ⟨5, 48, 11417, 2412, [], .cone, false, 0⟩ ⟨10296, 2402, 0⟩
    (.split ⟨5, 47, 10296, 3523, [], .cone, false, 0⟩ ⟨9259, 3436, 0⟩
    (.split ⟨5, 46, 9259, 4473, [], .cone, false, 0⟩ ⟨8280, 4401, 0⟩
    (.split ⟨5, 45, 8280, 5380, [], .cone, false, 0⟩ ⟨7344, 5372, 0⟩
    (.split ⟨5, 44, 7344, 6308, [], .cone, false, 0⟩ ⟨6468, 6288, 0⟩
    (.split ⟨5, 43, 6468, 7164, [], .cone, false, 0⟩ ⟨5676, 7029, 0⟩
    (.split ⟨5, 42, 5676, 7821, [], .cone, false, 0⟩ ⟨4914, 7773, 0⟩
    (.split ⟨5, 41, 4914, 8535, [], .cone, false, 0⟩ ⟨4223, 8405, 0⟩
    (.split ⟨5, 40, 4223, 9096, [], .cone, false, 0⟩ ⟨3548, 9090, 0⟩
    (.split ⟨5, 39, 3548, 9765, [], .cone, false, 0⟩ ⟨2925, 9734, 0⟩
    (.split ⟨5, 38, 2925, 10357, [], .cone, false, 0⟩ ⟨2356, 10285, 0⟩
    (.split ⟨5, 37, 2356, 10854, [], .cone, false, 0⟩ ⟨1850, 10698, 0⟩
    (.split ⟨5, 36, 1850, 11204, [], .cone, false, 0⟩ ⟨1368, 11108, 0⟩
    (.split ⟨5, 35, 1368, 11590, [], .cone, false, 0⟩ ⟨952, 11383, 0⟩
    (.split ⟨5, 34, 952, 11799, [], .cone, false, 0⟩ ⟨561, 11633, 0⟩
    (.split ⟨5, 33, 561, 12024, [], .cone, false, 0⟩ ⟨198, 11880, 0⟩
    (.terminal ⟨5, 32, 198, 12243, [], .cone, false, 0⟩ (.paired 11583 0 660))))))))))))))))))

private def fourCubicState13859 : MixedState := ⟨50,3,2,5779,[⟨.four,1⟩],.cone,true,0⟩
private def fourLeaf13859 : MixedPath := .terminal ⟨50,2,0,442,[],.cone,true,0⟩ .cone
private def fourPlans13859 : Array PlanLiteral := #[
  { sourceId := 12673, spec := ⟨51,2,0,4916,[⟨.localCube,8,1,6,[2,4,2,2]⟩]⟩,
    rule := .orbitExtension, H := 51, t := 2, extension := [[0,0,1],[2,4916]] },
  { sourceId := 12674, spec := ⟨52,2,0,5339,[⟨.localCube,8,1,6,[2,4,2,2]⟩]⟩,
    rule := .peel, x := 423, leftRank := 20385, rightRank := 1275, child := some 0 }
]

/-- The historical Gr(5,55) lower critical order uses the canonical FOUR
model at the complementary quartic node and its supported cubic suffix. -/
theorem historical_quartic_root_5_50_13859 (K : Type*) [Field K] [CharZero K]
    (compute : ExtendedComputeOK) : AchievesRoot K ⟨5,50,13859⟩ := by
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have previous : AchievesRoot K ⟨4,47,1322⟩ := FiniteRoute.sound compute directPredChecked1322
  have left := MixedPath.sound_correlated_full_rectangular_closed (K := K) (p := fourLeft13859)
    compute.original (by decide +kernel) (by decide +kernel)
  have leaf := MixedPath.sound_correlated_full_rectangular_closed (K := K) (p := fourLeaf13859)
    compute.original (by decide +kernel) (by decide +kernel)
  have tail : CorrelatedAchieves K fourCubicState13859 :=
    supported_local_override_sound compute.original fourPlans13859 (step := ⟨0,440,0⟩)
      (right := ⟨22100,[(2,148),(0,50),(5339,4),(1,8)],440,0⟩)
      (link := ⟨false,1,false,1⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) leaf
  have witness := quartic_marked_nonradial (K := K) (s := 2) (m := 47) (t := 1258) (b := 8076)
    (r := 237762) (R := 248216) (P := 197)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (quartic_product_prefix_of_achieves (by decide) (by decide) (by decide) previous)
    (by decide) (by decide) (by decide) (by decide)
  have right := quartic_marked_signed_from_model (K := K) (s := 2) (m := 47)
    (a := 1258) (b := 12599) (α := 2) (β := 4523) (r := 288302)
    (by decide) .four 0 0 fourCubicState13859
    ⟨292825,[(1256,197),(2,50),(8076,5),(1,390)],4523,0⟩
    (complementaryFourQuartic_model (K := K) (b := 46) (finrank_coord K _))
    (by decide) (by decide) rfl (by decide +kernel) (by decide) witness tail
  exact RootStep.sound_correlated (key := ⟨5,50,13859⟩)
    (step := ⟨false,12599,1260,[⟨.four,1⟩],-152,0⟩) (by decide +kernel) left right


/-- The finite keys supplied by already proved chunks and historical pilots. -/
def finalArchiveProvedKeys : List RootKey :=
  [⟨4,53,1855⟩, ⟨5,46,10169⟩, ⟨5,47,11012⟩, ⟨5,57,22626⟩, ⟨5,52,16043⟩, ⟨5,54,18474⟩, ⟨5,43,7927⟩, ⟨5,43,7928⟩, ⟨5,45,9375⟩, ⟨5,49,12856⟩, ⟨5,51,14921⟩, ⟨5,41,6654⟩, ⟨5,42,7270⟩, ⟨5,50,13859⟩] ++ finishingKeys

theorem finalArchiveProvedKeys_sound (K : Type*) [Field K] [CharZero K]
    (compute : ExtendedComputeOK) {key : RootKey} (hm : key ∈ finalArchiveProvedKeys) :
    AchievesRoot K key := by
  simp only [finalArchiveProvedKeys, List.cons_append, List.nil_append] at hm
  rcases List.mem_cons.mp hm with rfl | rest
  · exact historical_root_4_53_1855 K compute
  rcases List.mem_cons.mp rest with rfl | rest
  · exact historical_quartic_root_5_46_10169 K compute
  rcases List.mem_cons.mp rest with rfl | rest
  · exact historical_quartic_root_5_47_11012 K compute
  rcases List.mem_cons.mp rest with rfl | rest
  · exact historical_quartic_root_5_57_22626 K compute
  rcases List.mem_cons.mp rest with rfl | rest
  · exact historical_quartic_root_5_52_16043 K compute
  rcases List.mem_cons.mp rest with rfl | rest
  · exact historical_quartic_root_5_54_18474 K compute
  rcases List.mem_cons.mp rest with rfl | rest
  · exact historical_quartic_root_5_43_7927 K compute
  rcases List.mem_cons.mp rest with rfl | rest
  · exact historical_quartic_root_5_43_7928 K compute
  rcases List.mem_cons.mp rest with rfl | rest
  · exact historical_quartic_root_5_45_9375 K compute
  rcases List.mem_cons.mp rest with rfl | rest
  · exact historical_quartic_root_5_49_12856 K compute
  rcases List.mem_cons.mp rest with rfl | rest
  · exact historical_quartic_root_5_51_14921 K compute
  rcases List.mem_cons.mp rest with rfl | rest
  · exact historical_quartic_root_5_41_6654 K compute
  rcases List.mem_cons.mp rest with rfl | rest
  · exact historical_quartic_root_5_42_7270 K compute
  rcases List.mem_cons.mp rest with rfl | rest
  · exact historical_quartic_root_5_50_13859 K compute
  rw [← finishingChunks_keys K compute] at rest
  obtain ⟨chunk,_,inChunk⟩ := List.mem_flatMap.mp rest
  exact chunk.sound key inChunk

/-- Include the proved historical pilots and chunks in the finite coverage check. -/
def checkFinalReplayCoverage (keys : List RootKey) : Bool :=
  checkReplayCoverage (finalArchiveProvedKeys ++ keys)

def checkFiniteArchiveWithQuarticPilot (plans : Array PlanLiteral) (routes : List FiniteRoute) : Bool :=
  routes.all (FiniteRoute.check plans) && checkFinalReplayCoverage (routes.map FiniteRoute.key)

private theorem finite_achieves_of_final_coverage (K : Type*) [Field K] [CharZero K]
    (compute : ExtendedComputeOK) {keys : List RootKey}
    (coverage : checkFinalReplayCoverage keys = true)
    (sound : ∀ key ∈ keys, AchievesRoot K key) :
    ∀ key ∈ finiteKeys, (key.degree,key.height) ≠ (4,4) → AchievesRoot K key := by
  intro key hk he
  have hm := checkReplayCoverage_sound coverage (mem_ordinaryFiniteKeys.mpr ⟨hk,he⟩)
  rcases List.mem_append.mp hm with earlier | fresh
  · exact finalArchiveProvedKeys_sound K compute earlier
  · exact sound key fresh

theorem finite_achieves_with_quartic_pilot (K : Type*) [Field K] [CharZero K]
    (compute : ExtendedComputeOK) {plans : Array PlanLiteral} {routes : List FiniteRoute}
    (checked : checkFiniteArchiveWithQuarticPilot plans routes = true) :
    ∀ key ∈ finiteKeys, (key.degree,key.height) ≠ (4,4) → AchievesRoot K key := by
  obtain ⟨passes, coverage⟩ := Bool.and_eq_true_iff.mp checked
  apply finite_achieves_of_final_coverage K compute coverage
  intro key fresh
  obtain ⟨route,hr,rfl⟩ := List.mem_map.mp fresh
  exact FiniteRoute.sound compute (List.all_eq_true.mp passes route hr)

/-- A release archive uses an independent plan array for each route.
The executable checks each route as it is read, then checks coverage of the collected keys. -/
def checkFinalReplay (records : List (Array PlanLiteral × FiniteRoute)) : Bool :=
  records.all (fun (plans, route) => route.check plans) &&
    checkFinalReplayCoverage (records.map fun (_, route) => route.key)

theorem finite_achieves_of_checked_final_replay (K : Type*) [Field K] [CharZero K]
    (compute : ExtendedComputeOK) {records : List (Array PlanLiteral × FiniteRoute)}
    (checked : checkFinalReplay records = true) :
    ∀ key ∈ finiteKeys, (key.degree,key.height) ≠ (4,4) → AchievesRoot K key := by
  obtain ⟨passes, coverage⟩ := Bool.and_eq_true_iff.mp checked
  apply finite_achieves_of_final_coverage K compute coverage
  intro key fresh
  obtain ⟨⟨plans,route⟩,hr,rfl⟩ := List.mem_map.mp fresh
  exact FiniteRoute.sound compute (List.all_eq_true.mp passes (plans,route) hr)

theorem classification_of_checked_final_replay (K : Type*) [Field K] [CharZero K]
    (compute : ExtendedComputeOK) {records : List (Array PlanLiteral × FiniteRoute)}
    (checked : checkFinalReplay records = true)
    (k d r : ℕ) (hk : 3 ≤ k) (hd : 3 ≤ d) :
    fullGenericRank K (k-1) (k+d) r = expectedRank k d r :=
  classification_of_finite_achieves K compute.original (finite_achieves_of_checked_final_replay K compute checked)
    k d r hk hd

theorem classification_of_checked_final_archive (K : Type*) [Field K] [CharZero K]
    (h : ExtendedComputeOK) {plans : Array PlanLiteral} {routes : List FiniteRoute}
    (checked : checkFiniteArchiveWithQuarticPilot plans routes = true)
    (k d r : ℕ) (hk : 3 ≤ k) (hd : 3 ≤ d) :
    fullGenericRank K (k-1) (k+d) r = expectedRank k d r :=
  classification_of_finite_achieves K h.original (finite_achieves_with_quartic_pilot K h checked)
    k d r hk hd

theorem secant_cone_of_checked_final_archive (K : Type*) [Field K] [CharZero K]
    (h : ExtendedComputeOK) {plans : Array PlanLiteral} {routes : List FiniteRoute}
    (checked : checkFiniteArchiveWithQuarticPilot plans routes = true)
    (k d r : ℕ) (hk : 3 ≤ k) (hd : 3 ≤ d) :
    ringKrullDim (BDD.Geometry.secantConeCoordinateRing K (k-1) (k+d) r) = expectedRank k d r :=
  secant_cone_of_finite_achieves K h.original (finite_achieves_with_quartic_pilot K h checked)
    k d r hk hd

open BDD.Geometry in
/-- The classification on every normalized basic chart of the projective secant closure. -/
theorem projective_chart_of_checked_final_archive (K : Type*) [Field K] [CharZero K]
    (h : ExtendedComputeOK) {plans : Array PlanLiteral} {routes : List FiniteRoute}
    (checked : checkFiniteArchiveWithQuarticPilot plans routes = true)
    {k d r : ℕ} (hk : 3 ≤ k) (hd : 3 ≤ d) (hr : 0 < r)
    (t : Set.powersetCard (Fin (k+d)) (k-1+1)) :
    ringKrullDim (MvPolynomial (Set.powersetCard (Fin (k+d)) (k-1+1)) K ⧸
      pointIdeal (projectiveChartImage
        (projectiveClosure (projectivize (affineSecantPoints K (k-1) (k+d) r))) t)) + 1 =
      expectedRank k d r := by
  rw [projectiveSecant_chart_dimension_add_one K (by omega) hr,
    classification_of_checked_final_archive K h checked k d r hk hd]


theorem secant_cone_of_checked_final_replay (K : Type*) [Field K] [CharZero K]
    (compute : ExtendedComputeOK) {records : List (Array PlanLiteral × FiniteRoute)}
    (checked : checkFinalReplay records = true)
    (k d r : ℕ) (hk : 3 ≤ k) (hd : 3 ≤ d) :
    ringKrullDim (BDD.Geometry.secantConeCoordinateRing K (k-1) (k+d) r) = expectedRank k d r :=
  secant_cone_of_finite_achieves K compute.original (finite_achieves_of_checked_final_replay K compute checked)
    k d r hk hd

open BDD.Geometry in
/-- The projective secant dimension on every normalized basic chart. -/
theorem projective_chart_of_checked_final_replay (K : Type*) [Field K] [CharZero K]
    (compute : ExtendedComputeOK) {records : List (Array PlanLiteral × FiniteRoute)}
    (checked : checkFinalReplay records = true)
    {k d r : ℕ} (hk : 3 ≤ k) (hd : 3 ≤ d) (hr : 0 < r)
    (t : Set.powersetCard (Fin (k+d)) (k-1+1)) :
    ringKrullDim (MvPolynomial (Set.powersetCard (Fin (k+d)) (k-1+1)) K ⧸
      pointIdeal (projectiveChartImage
        (projectiveClosure (projectivize (affineSecantPoints K (k-1) (k+d) r))) t)) + 1 =
      expectedRank k d r := by
  rw [projectiveSecant_chart_dimension_add_one K (by omega) hr,
    classification_of_checked_final_replay K compute checked k d r hk hd]


end
end BDD.GeneralDegree.CubicAlternative
