module

public import BDdGLeanFormalization.GeneralDegree.FiniteReplay
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.DirectQuartic
import all BDdGLeanFormalization.GeneralDegree.Replay
import all Mathlib.Data.List.Sort

/-! Literal historical direct quartic routes and their proved predecessors. -/

namespace BDD.GeneralDegree.CubicAlternative

open Multiway PacketData

@[expose] public section

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

/-- Literal checked predecessor shared by the two Gr(5,48) critical orders. -/

private def quarticPredecessorPlans6 : Array PlanLiteral := #[
  { sourceId := 0, spec := ⟨40, 69, 20, 0, []⟩, rule := .seed, seed := some 22 },
  { sourceId := 0, spec := ⟨40, 64, 20, 314, [⟨.radials, 230, 1, 5, [5, 40, 2, 8]⟩]⟩, rule := .frozenPrefix, H := 40, t := 69, used := 8158, child := some 0 },
  { sourceId := 0, spec := ⟨41, 64, 20, 501, [⟨.radials, 235, 1, 5, [5, 40, 2, 8]⟩]⟩, rule := .peel, x := 187, child := some 1, leftRank := 9601, rightRank := 778 },
  { sourceId := 0, spec := ⟨42, 64, 20, 702, [⟨.radials, 240, 1, 5, [5, 40, 2, 8]⟩]⟩, rule := .peel, x := 201, child := some 2, leftRank := 10580, rightRank := 820 },
  { sourceId := 0, spec := ⟨39, 56, 40, 279, []⟩, rule := .prefix, base := .seed, H := 39, t := 56, used := 7584, extension := [[4, 279, 8700, 109, 112]], seed := some 22 },
  { sourceId := 0, spec := ⟨40, 56, 40, 456, []⟩, rule := .peel, x := 177, child := some 4, quotient := 39 },
  { sourceId := 0, spec := ⟨41, 56, 40, 646, []⟩, rule := .peel, x := 190, child := some 5, quotient := 40 },
  { sourceId := 0, spec := ⟨38, 54, 36, 243, []⟩, rule := .prefix, base := .seed, H := 38, t := 54, used := 7020, extension := [[4, 243, 7992, 106, 126]], seed := some 20 },
  { sourceId := 0, spec := ⟨39, 54, 36, 411, []⟩, rule := .peel, x := 168, child := some 7, quotient := 38 },
  { sourceId := 0, spec := ⟨40, 54, 36, 592, []⟩, rule := .peel, x := 181, child := some 8, quotient := 39 },
  { sourceId := 0, spec := ⟨37, 61, 6, 201, []⟩, rule := .prefix, base := .absorb, H := 37, t := 61, used := 6493 },
  { sourceId := 0, spec := ⟨38, 61, 6, 360, []⟩, rule := .peel, x := 159, child := some 10 },
  { sourceId := 0, spec := ⟨39, 61, 6, 531, []⟩, rule := .peel, x := 171, child := some 11 },
  { sourceId := 0, spec := ⟨37, 41, 55, 328, []⟩, rule := .prefix, base := .seed, H := 37, t := 41, used := 6148, extension := [[4, 328, 7460, 103, 1]], seed := some 20 },
  { sourceId := 0, spec := ⟨38, 41, 55, 490, []⟩, rule := .peel, x := 162, child := some 13, quotient := 37 },
  { sourceId := 0, spec := ⟨35, 31, 75, 163, []⟩, rule := .prefix, base := .seed, H := 35, t := 31, used := 5482, extension := [[4, 163, 6134, 97, 120]], seed := some 18 },
  { sourceId := 0, spec := ⟨36, 31, 75, 305, []⟩, rule := .peel, x := 142, child := some 15, quotient := 35 },
  { sourceId := 0, spec := ⟨37, 31, 75, 459, []⟩, rule := .peel, x := 154, child := some 16, quotient := 36 },
  { sourceId := 0, spec := ⟨34, 52, 5, 130, []⟩, rule := .prefix, base := .absorb, H := 34, t := 52, used := 5048 },
  { sourceId := 0, spec := ⟨35, 52, 5, 263, []⟩, rule := .peel, x := 133, child := some 18 },
  { sourceId := 0, spec := ⟨36, 52, 5, 407, []⟩, rule := .peel, x := 144, child := some 19 },
  { sourceId := 0, spec := ⟨34, 47, 11, 224, []⟩, rule := .prefix, base := .absorb, H := 34, t := 47, used := 4770 },
  { sourceId := 0, spec := ⟨35, 47, 11, 360, []⟩, rule := .peel, x := 136, child := some 21 },
  { sourceId := 0, spec := ⟨33, 19, 84, 212, []⟩, rule := .prefix, base := .seed, H := 33, t := 19, used := 4333, extension := [[4, 212, 5181, 91, 2]], seed := some 16 },
  { sourceId := 0, spec := ⟨34, 19, 84, 341, []⟩, rule := .peel, x := 129, child := some 23, quotient := 33 },
  { sourceId := 0, spec := ⟨32, 41, 12, 180, []⟩, rule := .prefix, base := .absorb, H := 32, t := 41, used := 3968 },
  { sourceId := 0, spec := ⟨33, 41, 12, 300, []⟩, rule := .peel, x := 120, child := some 25 },
  { sourceId := 0, spec := ⟨31, 39, 10, 149, []⟩, rule := .prefix, base := .absorb, H := 31, t := 39, used := 3605 },
  { sourceId := 0, spec := ⟨32, 39, 10, 261, []⟩, rule := .peel, x := 112, child := some 27 },
  { sourceId := 0, spec := ⟨30, 16, 69, 139, []⟩, rule := .prefix, base := .seed, H := 30, t := 16, used := 3244, extension := [[4, 139, 3800, 82, 14]], seed := some 16 },
  { sourceId := 0, spec := ⟨31, 16, 69, 245, []⟩, rule := .peel, x := 106, child := some 29, quotient := 30 },
  { sourceId := 0, spec := ⟨29, 29, 24, 118, []⟩, rule := .prefix, base := .seed, H := 29, t := 29, used := 2939, extension := [[4, 118, 3411, 79, 6]], seed := some 15 },
  { sourceId := 0, spec := ⟨30, 29, 24, 216, []⟩, rule := .peel, x := 98, child := some 31, quotient := 29 },
  { sourceId := 0, spec := ⟨27, 21, 40, 22, []⟩, rule := .prefix, base := .seed, H := 27, t := 21, used := 2533, extension := [[4, 22, 2621, 73, 85]], seed := some 14 },
  { sourceId := 0, spec := ⟨28, 21, 40, 104, []⟩, rule := .peel, x := 82, child := some 33, quotient := 27 },
  { sourceId := 0, spec := ⟨29, 21, 40, 195, []⟩, rule := .peel, x := 91, child := some 34, quotient := 28 },
  { sourceId := 0, spec := ⟨26, 20, 36, 14, []⟩, rule := .prefix, base := .seed, H := 26, t := 20, used := 2264, extension := [[4, 14, 2320, 70, 70]], seed := some 12 },
  { sourceId := 0, spec := ⟨27, 20, 36, 90, []⟩, rule := .peel, x := 76, child := some 36, quotient := 26 },
  { sourceId := 0, spec := ⟨28, 20, 36, 175, []⟩, rule := .peel, x := 85, child := some 37, quotient := 27 },
  { sourceId := 0, spec := ⟨25, 25, 15, 2, []⟩, rule := .prefix, base := .seed, H := 25, t := 25, used := 2020, extension := [[4, 2, 2028, 67, 71]], seed := some 11 },
  { sourceId := 0, spec := ⟨26, 25, 15, 72, []⟩, rule := .peel, x := 70, child := some 39, quotient := 25 },
  { sourceId := 0, spec := ⟨27, 25, 15, 150, []⟩, rule := .peel, x := 78, child := some 40, quotient := 26 },
  { sourceId := 0, spec := ⟨24, 12, 46, 2, []⟩, rule := .prefix, base := .seed, H := 24, t := 12, used := 1780, extension := [[4, 2, 1788, 64, 44]], seed := some 10 },
  { sourceId := 0, spec := ⟨25, 12, 46, 66, []⟩, rule := .peel, x := 64, child := some 42, quotient := 24 },
  { sourceId := 0, spec := ⟨26, 12, 46, 138, []⟩, rule := .peel, x := 72, child := some 43, quotient := 25 },
  { sourceId := 0, spec := ⟨23, 6, 57, 6, []⟩, rule := .prefix, base := .seed, H := 23, t := 6, used := 1563, extension := [[4, 6, 1587, 61, 1]], seed := some 9 },
  { sourceId := 0, spec := ⟨24, 6, 57, 65, []⟩, rule := .peel, x := 59, child := some 45, quotient := 23 },
  { sourceId := 0, spec := ⟨25, 6, 57, 132, []⟩, rule := .peel, x := 67, child := some 46, quotient := 24 },
  { sourceId := 0, spec := ⟨22, 20, 11, 0, []⟩, rule := .prefix, base := .seed, H := 22, t := 20, used := 1380, seed := some 8 },
  { sourceId := 0, spec := ⟨23, 20, 11, 52, []⟩, rule := .peel, x := 52, child := some 48, quotient := 22 },
  { sourceId := 0, spec := ⟨24, 20, 11, 112, []⟩, rule := .peel, x := 60, child := some 49, quotient := 23 },
  { sourceId := 0, spec := ⟨21, 17, 14, 0, []⟩, rule := .prefix, base := .seed, H := 21, t := 17, used := 1201, seed := some 7 },
  { sourceId := 0, spec := ⟨22, 17, 14, 40, []⟩, rule := .peel, x := 40, child := some 51, quotient := 21 },
  { sourceId := 0, spec := ⟨23, 17, 14, 95, []⟩, rule := .peel, x := 55, child := some 52, quotient := 22 },
  { sourceId := 0, spec := ⟨20, 19, 3, 0, []⟩, rule := .prefix, base := .seed, H := 20, t := 19, used := 1042, seed := some 6 },
  { sourceId := 0, spec := ⟨21, 19, 3, 26, []⟩, rule := .peel, x := 26, child := some 54, quotient := 20 },
  { sourceId := 0, spec := ⟨22, 19, 3, 76, []⟩, rule := .peel, x := 50, child := some 55, quotient := 21 },
  { sourceId := 0, spec := ⟨19, 13, 15, 0, []⟩, rule := .prefix, base := .seed, H := 19, t := 13, used := 892, seed := some 5 },
  { sourceId := 0, spec := ⟨20, 13, 15, 18, []⟩, rule := .peel, x := 18, child := some 57, quotient := 19 },
  { sourceId := 0, spec := ⟨21, 13, 15, 63, []⟩, rule := .peel, x := 45, child := some 58, quotient := 20 },
  { sourceId := 0, spec := ⟨18, 12, 13, 0, []⟩, rule := .prefix, base := .seed, H := 18, t := 12, used := 760, seed := some 3 },
  { sourceId := 0, spec := ⟨19, 12, 13, 11, []⟩, rule := .peel, x := 11, child := some 60, quotient := 18 },
  { sourceId := 0, spec := ⟨20, 12, 13, 51, []⟩, rule := .peel, x := 40, child := some 61, quotient := 19 },
  { sourceId := 0, spec := ⟨18, 15, 0, 0, []⟩, rule := .prefix, base := .absorb, H := 18, t := 15, used := 690 },
  { sourceId := 0, spec := ⟨19, 15, 0, 36, []⟩, rule := .peel, x := 36, child := some 63 },
  { sourceId := 0, spec := ⟨17, 11, 7, 0, []⟩, rule := .prefix, base := .seed, H := 17, t := 11, used := 578, seed := some 2 },
  { sourceId := 0, spec := ⟨18, 11, 7, 25, []⟩, rule := .peel, x := 25, child := some 65, quotient := 17 },
  { sourceId := 0, spec := ⟨16, 11, 3, 0, []⟩, rule := .prefix, base := .absorb, H := 16, t := 11, used := 482 },
  { sourceId := 0, spec := ⟨17, 11, 3, 14, []⟩, rule := .peel, x := 14, child := some 67 },
  { sourceId := 0, spec := ⟨15, 1, 27, 0, []⟩, rule := .prefix, base := .seed, H := 15, t := 1, used := 388, seed := some 0 },
  { sourceId := 0, spec := ⟨16, 1, 27, 13, []⟩, rule := .peel, x := 13, child := some 69, quotient := 15 },
  { sourceId := 0, spec := ⟨14, 8, 4, 0, []⟩, rule := .prefix, base := .seed, H := 14, t := 8, used := 320, seed := some 1 },
  { sourceId := 0, spec := ⟨15, 8, 4, 5, []⟩, rule := .peel, x := 5, child := some 71, quotient := 14 },
  { sourceId := 0, spec := ⟨14, 5, 9, 0, []⟩, rule := .prefix, base := .seed, H := 14, t := 5, used := 278, seed := some 1 },
  { sourceId := 0, spec := ⟨40, 72, 5, 287, []⟩, rule := .prefix, base := .absorb, H := 40, t := 72, used := 8254 },
  { sourceId := 0, spec := ⟨41, 72, 5, 473, []⟩, rule := .peel, x := 186, child := some 74 },
  { sourceId := 0, spec := ⟨42, 72, 0, 556, [⟨.tangentGroup, 550, 1, 11, [5, 40, 2, 8]⟩]⟩, rule := .commonLine, x := 83, child := some 75, group := some 0, removed := 5, quotient := 31, leftRank := 10450, rightRank := 820 }]

private def quarticPredecessor6 : RootLiteral where
  key := ⟨4,40,843⟩
  step := ⟨false, 766, 77, [⟨.multi 5, 1⟩], -28, 0⟩
  leftPath := .split ⟨4, 39, 766, 72, [⟨.multi 5, 1⟩], .enhanced, false, -28⟩ ⟨702, 52, 0⟩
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
    (.terminal ⟨4, 11, 5, 95, [], .cone, false, 0⟩ (.paired 86 0 9)))))))))))))))))))))))))))))
  rightPath := .split ⟨40, 3, 72, 766, [⟨.multi 5, 1⟩], .tangent, true, 0⟩ ⟨0, 210, 0⟩
    (.terminal ⟨40, 2, 0, 282, [⟨.multi 5, 1⟩], .cone, true, 0⟩ (.groupedSquare [0]))
  target := 0
  links := [⟨true, 0, false, 3⟩, ⟨true, 1, false, 6⟩, ⟨true, 2, false, 9⟩, ⟨true, 3, false, 12⟩, ⟨true, 4, false, 14⟩, ⟨true, 5, false, 17⟩, ⟨true, 6, false, 20⟩, ⟨true, 7, false, 22⟩, ⟨true, 8, false, 24⟩, ⟨true, 9, false, 26⟩, ⟨true, 10, false, 28⟩, ⟨true, 11, false, 30⟩, ⟨true, 12, false, 32⟩, ⟨true, 13, false, 35⟩, ⟨true, 14, false, 38⟩, ⟨true, 15, false, 41⟩, ⟨true, 16, false, 44⟩, ⟨true, 17, false, 47⟩, ⟨true, 18, false, 50⟩, ⟨true, 19, false, 53⟩, ⟨true, 20, false, 56⟩, ⟨true, 21, false, 59⟩, ⟨true, 22, false, 62⟩, ⟨true, 23, false, 64⟩, ⟨true, 24, false, 66⟩, ⟨true, 25, false, 68⟩, ⟨true, 26, false, 70⟩, ⟨true, 27, false, 72⟩, ⟨true, 28, true, 73⟩, ⟨false, 0, false, 76⟩]
  quarticNodes := []

private theorem quarticPredecessor_checked6 :
    (FiniteRoute.ordinary quarticPredecessor6).check quarticPredecessorPlans6 = true := by
  decide +kernel

private def direct43LeftSuffix : MixedPath :=
  .split ⟨5, 41, 6342, 1531, [], .cone, false, 0⟩ ⟨5658, 1377, 0⟩
    (.split ⟨5, 40, 5658, 2061, [], .cone, false, 0⟩ ⟨4988, 2039, 0⟩
    (.split ⟨5, 39, 4988, 2709, [], .cone, false, 0⟩ ⟨4368, 2670, 0⟩
    (.split ⟨5, 38, 4368, 3290, [], .cone, false, 0⟩ ⟨3800, 3218, 0⟩
    (.split ⟨5, 37, 3800, 3786, [], .cone, false, 0⟩ ⟨3293, 3638, 0⟩
    (.split ⟨5, 36, 3293, 4145, [], .cone, false, 0⟩ ⟨2808, 4065, 0⟩
    (.split ⟨5, 35, 2808, 4550, [], .cone, false, 0⟩ ⟨2387, 4367, 0⟩
    (.split ⟨5, 34, 2387, 4788, [], .cone, false, 0⟩ ⟨1989, 4654, 0⟩
    (.split ⟨5, 33, 1989, 5052, [], .cone, false, 0⟩ ⟨1650, 4820, 0⟩
    (.split ⟨5, 32, 1650, 5159, [], .cone, false, 0⟩ ⟨1328, 4985, 0⟩
    (.split ⟨5, 31, 1328, 5307, [], .cone, false, 0⟩ ⟨1054, 5064, 0⟩
    (.split ⟨5, 30, 1054, 5338, [], .cone, false, 0⟩ ⟨801, 5124, 0⟩
    (.split ⟨5, 29, 801, 5377, [], .cone, false, 0⟩ ⟨580, 5143, 0⟩
    (.split ⟨5, 28, 580, 5364, [], .cone, false, 0⟩ ⟨378, 5154, 0⟩
    (.split ⟨5, 27, 378, 5356, [], .cone, false, 0⟩ ⟨216, 5083, 0⟩
    (.split ⟨5, 26, 216, 5245, [], .cone, false, 0⟩ ⟨65, 5015, 0⟩
    (.terminal ⟨5, 25, 65, 5166, [], .cone, false, 0⟩ (.paired 4685 5 471)))))))))))))))))

private def direct43RightSuffix7927 : MixedPath :=
  .split ⟨43,3,0,3790,[⟨.multi 5, 1⟩],.cone,true,0⟩ ⟨0,330,0⟩
    (.terminal ⟨43,2,0,330,[],.cone,true,0⟩ .cone)

/-- The full historical critical order of Gr(5,48). -/
theorem historical_quartic_root_5_43_7927 (K : Type*) [Field K] [CharZero K]
    (compute : ExtendedComputeOK) : AchievesRoot K ⟨5,43,7927⟩ := by
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have previous : AchievesRoot K ⟨4,40,843⟩ :=
    FiniteRoute.sound compute quarticPredecessor_checked6
  have leftTail := MixedPath.sound_correlated_full_rectangular_closed (K := K) (p := direct43LeftSuffix)
    compute.original (by decide +kernel) (by decide +kernel)
  have tail := MixedPath.sound_correlated_full_rectangular_closed (K := K) (p := direct43RightSuffix7927)
    compute.original (by decide +kernel) (by decide +kernel)
  have lWitness := direct_quartic_marked_rank (K := K) (s := 5) (m := 30)
    (a := 759) (c := 49) (b := 6342) (R := 130633)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (quartic_product_prefix_of_achieves (by decide) (by decide) (by decide) previous)
    (by decide) (by decide) (by decide)
  have left := quartic_direct_signed_single (K := K) (s := 5) (m := 30)
    (a := 7101) (b := 821) (α := 6342) (β := 772) (r := 162343)
    (by decide) (-70) 0 direct43LeftSuffix.state
    ⟨163185,[(759,169),(6342,5),(49,43),(1,255)],772,-70⟩
    (by decide) rfl (by decide +kernel) (by decide) lWitness leftTail
  have rWitness := quartic_marked_nonradial (K := K) (s := 5) (m := 34)
    (t := 821) (b := 4132) (r := 132181) (R := 139554) (P := 169)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (quartic_product_prefix_of_achieves (by decide) (by decide) (by decide) previous)
    (by decide) (by decide) (by decide) (by decide)
  have right := quartic_marked_signed_single (K := K) (s := 5) (m := 34)
    (a := 821) (b := 7101) (α := 0) (β := 2969) (r := 160214)
    (by decide) (-2) 0 direct43RightSuffix7927.state
    ⟨163185,[(821,169),(0,43),(4132,5),(1,805)],2969,-2⟩
    (by decide) rfl (by decide +kernel) (by decide) rWitness tail
  exact RootStep.sound_correlated (key := ⟨5,43,7927⟩)
    (step := ⟨false,7101,826,[⟨.multi 5, 1⟩],-70,-2⟩) (by decide +kernel) left right

private def direct43RightSuffix7928 : MixedPath :=
  .split ⟨43,3,0,3788,[⟨.multi 7, 1⟩],.cone,true,0⟩ ⟨0,330,0⟩
    (.terminal ⟨43,2,0,330,[],.cone,true,0⟩ .cone)

/-- The full historical critical order of Gr(5,48). -/
theorem historical_quartic_root_5_43_7928 (K : Type*) [Field K] [CharZero K]
    (compute : ExtendedComputeOK) : AchievesRoot K ⟨5,43,7928⟩ := by
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have previous : AchievesRoot K ⟨4,40,843⟩ :=
    FiniteRoute.sound compute quarticPredecessor_checked6
  have leftTail := MixedPath.sound_correlated_full_rectangular_closed (K := K) (p := direct43LeftSuffix)
    compute.original (by decide +kernel) (by decide +kernel)
  have tail := MixedPath.sound_correlated_full_rectangular_closed (K := K) (p := direct43RightSuffix7928)
    compute.original (by decide +kernel) (by decide +kernel)
  have lWitness := direct_quartic_marked_rank (K := K) (s := 7) (m := 24)
    (a := 759) (c := 48) (b := 6342) (R := 130720)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (quartic_product_prefix_of_achieves (by decide) (by decide) (by decide) previous)
    (by decide) (by decide) (by decide)
  have left := quartic_direct_signed_single (K := K) (s := 7) (m := 24)
    (a := 7101) (b := 820) (α := 6342) (β := 772) (r := 162430)
    (by decide) (17) 0 direct43LeftSuffix.state
    ⟨163185,[(759,169),(6342,5),(48,43),(1,385)],772,17⟩
    (by decide) rfl (by decide +kernel) (by decide) lWitness leftTail
  have rWitness := quartic_marked_nonradial (K := K) (s := 7) (m := 30)
    (t := 820) (b := 4133) (r := 132020) (R := 139679) (P := 169)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (quartic_product_prefix_of_achieves (by decide) (by decide) (by decide) previous)
    (by decide) (by decide) (by decide) (by decide)
  have right := quartic_marked_signed_single (K := K) (s := 7) (m := 30)
    (a := 820) (b := 7101) (α := 0) (β := 2968) (r := 160344)
    (by decide) (127) 0 direct43RightSuffix7928.state
    ⟨163185,[(820,169),(0,43),(4133,5),(1,1099)],2968,127⟩
    (by decide) rfl (by decide +kernel) (by decide) rWitness tail
  exact RootStep.sound_correlated (key := ⟨5,43,7928⟩)
    (step := ⟨false,7101,827,[⟨.multi 7, 1⟩],17,127⟩) (by decide +kernel) left right

/-- The two historical critical orders give every tangent rank for Gr(5,48). -/
theorem historical_quartic_profile_5_43 (K : Type*) [Field K] [CharZero K]
    (compute : ExtendedComputeOK) (r : ℕ) :
    fullGenericRank K 4 48 r = expectedRank 5 43 r :=
  ordinary_profile_of_checkpoints K (k := 5) (d := 43) (by decide)
    (historical_quartic_root_5_43_7927 K compute) (historical_quartic_root_5_43_7928 K compute) r

/-- Checked independent quartic predecessor from `Final38ComplementaryCommonWitnesses.jsonl.gz`. -/

private def directPlans903 : Array PlanLiteral := #[
  { sourceId := 0, spec := ⟨41, 61, 61, 0, []⟩, rule := .seed, seed := some 24 },
  { sourceId := 0, spec := ⟨41, 52, 61, 361, [⟨.radials, 82, 1, 2, [2, 4, 2, 2]⟩, ⟨.radials, 357, 1, 7, [7, 84, 2, 12]⟩]⟩, rule := .frozenPrefix, H := 41, t := 61, used := 8798, child := some 0 },
  { sourceId := 0, spec := ⟨42, 52, 61, 559, [⟨.radials, 84, 1, 2, [2, 4, 2, 2]⟩, ⟨.radials, 364, 1, 7, [7, 84, 2, 12]⟩]⟩, rule := .peel, x := 198, child := some 1, leftRank := 10440, rightRank := 820 },
  { sourceId := 0, spec := ⟨43, 52, 61, 770, [⟨.radials, 86, 1, 2, [2, 4, 2, 2]⟩, ⟨.radials, 371, 1, 7, [7, 84, 2, 12]⟩]⟩, rule := .peel, x := 211, child := some 2, leftRank := 11471, rightRank := 859 },
  { sourceId := 0, spec := ⟨40, 68, 15, 315, []⟩, rule := .prefix, base := .absorb, H := 40, t := 68, used := 8186 },
  { sourceId := 0, spec := ⟨41, 68, 15, 502, []⟩, rule := .peel, x := 187, child := some 4 },
  { sourceId := 0, spec := ⟨42, 68, 15, 702, []⟩, rule := .peel, x := 200, child := some 5 },
  { sourceId := 0, spec := ⟨39, 56, 40, 279, []⟩, rule := .prefix, base := .seed, H := 39, t := 56, used := 7584, extension := [[4, 279, 8700, 109, 112]], seed := some 22 },
  { sourceId := 0, spec := ⟨40, 56, 40, 456, []⟩, rule := .peel, x := 177, child := some 7, quotient := 39 },
  { sourceId := 0, spec := ⟨41, 56, 40, 646, []⟩, rule := .peel, x := 190, child := some 8, quotient := 40 },
  { sourceId := 0, spec := ⟨38, 54, 36, 243, []⟩, rule := .prefix, base := .seed, H := 38, t := 54, used := 7020, extension := [[4, 243, 7992, 106, 126]], seed := some 20 },
  { sourceId := 0, spec := ⟨39, 54, 36, 411, []⟩, rule := .peel, x := 168, child := some 10, quotient := 38 },
  { sourceId := 0, spec := ⟨40, 54, 36, 592, []⟩, rule := .peel, x := 181, child := some 11, quotient := 39 },
  { sourceId := 0, spec := ⟨37, 61, 6, 201, []⟩, rule := .prefix, base := .absorb, H := 37, t := 61, used := 6493 },
  { sourceId := 0, spec := ⟨38, 61, 6, 360, []⟩, rule := .peel, x := 159, child := some 13 },
  { sourceId := 0, spec := ⟨39, 61, 6, 531, []⟩, rule := .peel, x := 171, child := some 14 },
  { sourceId := 0, spec := ⟨37, 41, 55, 328, []⟩, rule := .prefix, base := .seed, H := 37, t := 41, used := 6148, extension := [[4, 328, 7460, 103, 1]], seed := some 20 },
  { sourceId := 0, spec := ⟨38, 41, 55, 490, []⟩, rule := .peel, x := 162, child := some 16, quotient := 37 },
  { sourceId := 0, spec := ⟨35, 31, 75, 163, []⟩, rule := .prefix, base := .seed, H := 35, t := 31, used := 5482, extension := [[4, 163, 6134, 97, 120]], seed := some 18 },
  { sourceId := 0, spec := ⟨36, 31, 75, 305, []⟩, rule := .peel, x := 142, child := some 18, quotient := 35 },
  { sourceId := 0, spec := ⟨37, 31, 75, 459, []⟩, rule := .peel, x := 154, child := some 19, quotient := 36 },
  { sourceId := 0, spec := ⟨34, 52, 5, 130, []⟩, rule := .prefix, base := .absorb, H := 34, t := 52, used := 5048 },
  { sourceId := 0, spec := ⟨35, 52, 5, 263, []⟩, rule := .peel, x := 133, child := some 21 },
  { sourceId := 0, spec := ⟨36, 52, 5, 407, []⟩, rule := .peel, x := 144, child := some 22 },
  { sourceId := 0, spec := ⟨34, 47, 11, 224, []⟩, rule := .prefix, base := .absorb, H := 34, t := 47, used := 4770 },
  { sourceId := 0, spec := ⟨35, 47, 11, 360, []⟩, rule := .peel, x := 136, child := some 24 },
  { sourceId := 0, spec := ⟨33, 19, 84, 212, []⟩, rule := .prefix, base := .seed, H := 33, t := 19, used := 4333, extension := [[4, 212, 5181, 91, 2]], seed := some 16 },
  { sourceId := 0, spec := ⟨34, 19, 84, 341, []⟩, rule := .peel, x := 129, child := some 26, quotient := 33 },
  { sourceId := 0, spec := ⟨32, 41, 12, 180, []⟩, rule := .prefix, base := .absorb, H := 32, t := 41, used := 3968 },
  { sourceId := 0, spec := ⟨33, 41, 12, 300, []⟩, rule := .peel, x := 120, child := some 28 },
  { sourceId := 0, spec := ⟨31, 39, 10, 149, []⟩, rule := .prefix, base := .absorb, H := 31, t := 39, used := 3605 },
  { sourceId := 0, spec := ⟨32, 39, 10, 261, []⟩, rule := .peel, x := 112, child := some 30 },
  { sourceId := 0, spec := ⟨30, 16, 69, 139, []⟩, rule := .prefix, base := .seed, H := 30, t := 16, used := 3244, extension := [[4, 139, 3800, 82, 14]], seed := some 16 },
  { sourceId := 0, spec := ⟨31, 16, 69, 245, []⟩, rule := .peel, x := 106, child := some 32, quotient := 30 },
  { sourceId := 0, spec := ⟨29, 29, 24, 118, []⟩, rule := .prefix, base := .seed, H := 29, t := 29, used := 2939, extension := [[4, 118, 3411, 79, 6]], seed := some 15 },
  { sourceId := 0, spec := ⟨30, 29, 24, 216, []⟩, rule := .peel, x := 98, child := some 34, quotient := 29 },
  { sourceId := 0, spec := ⟨27, 21, 40, 22, []⟩, rule := .prefix, base := .seed, H := 27, t := 21, used := 2533, extension := [[4, 22, 2621, 73, 85]], seed := some 14 },
  { sourceId := 0, spec := ⟨28, 21, 40, 104, []⟩, rule := .peel, x := 82, child := some 36, quotient := 27 },
  { sourceId := 0, spec := ⟨29, 21, 40, 195, []⟩, rule := .peel, x := 91, child := some 37, quotient := 28 },
  { sourceId := 0, spec := ⟨26, 20, 36, 14, []⟩, rule := .prefix, base := .seed, H := 26, t := 20, used := 2264, extension := [[4, 14, 2320, 70, 70]], seed := some 12 },
  { sourceId := 0, spec := ⟨27, 20, 36, 90, []⟩, rule := .peel, x := 76, child := some 39, quotient := 26 },
  { sourceId := 0, spec := ⟨28, 20, 36, 175, []⟩, rule := .peel, x := 85, child := some 40, quotient := 27 },
  { sourceId := 0, spec := ⟨25, 25, 15, 2, []⟩, rule := .prefix, base := .seed, H := 25, t := 25, used := 2020, extension := [[4, 2, 2028, 67, 71]], seed := some 11 },
  { sourceId := 0, spec := ⟨26, 25, 15, 72, []⟩, rule := .peel, x := 70, child := some 42, quotient := 25 },
  { sourceId := 0, spec := ⟨27, 25, 15, 150, []⟩, rule := .peel, x := 78, child := some 43, quotient := 26 },
  { sourceId := 0, spec := ⟨24, 12, 46, 2, []⟩, rule := .prefix, base := .seed, H := 24, t := 12, used := 1780, extension := [[4, 2, 1788, 64, 44]], seed := some 10 },
  { sourceId := 0, spec := ⟨25, 12, 46, 66, []⟩, rule := .peel, x := 64, child := some 45, quotient := 24 },
  { sourceId := 0, spec := ⟨26, 12, 46, 138, []⟩, rule := .peel, x := 72, child := some 46, quotient := 25 },
  { sourceId := 0, spec := ⟨23, 6, 57, 6, []⟩, rule := .prefix, base := .seed, H := 23, t := 6, used := 1563, extension := [[4, 6, 1587, 61, 1]], seed := some 9 },
  { sourceId := 0, spec := ⟨24, 6, 57, 65, []⟩, rule := .peel, x := 59, child := some 48, quotient := 23 },
  { sourceId := 0, spec := ⟨25, 6, 57, 132, []⟩, rule := .peel, x := 67, child := some 49, quotient := 24 },
  { sourceId := 0, spec := ⟨22, 20, 11, 0, []⟩, rule := .prefix, base := .seed, H := 22, t := 20, used := 1380, seed := some 8 },
  { sourceId := 0, spec := ⟨23, 20, 11, 52, []⟩, rule := .peel, x := 52, child := some 51, quotient := 22 },
  { sourceId := 0, spec := ⟨24, 20, 11, 112, []⟩, rule := .peel, x := 60, child := some 52, quotient := 23 },
  { sourceId := 0, spec := ⟨21, 17, 14, 0, []⟩, rule := .prefix, base := .seed, H := 21, t := 17, used := 1201, seed := some 7 },
  { sourceId := 0, spec := ⟨22, 17, 14, 40, []⟩, rule := .peel, x := 40, child := some 54, quotient := 21 },
  { sourceId := 0, spec := ⟨23, 17, 14, 95, []⟩, rule := .peel, x := 55, child := some 55, quotient := 22 },
  { sourceId := 0, spec := ⟨20, 19, 3, 0, []⟩, rule := .prefix, base := .seed, H := 20, t := 19, used := 1042, seed := some 6 },
  { sourceId := 0, spec := ⟨21, 19, 3, 26, []⟩, rule := .peel, x := 26, child := some 57, quotient := 20 },
  { sourceId := 0, spec := ⟨22, 19, 3, 76, []⟩, rule := .peel, x := 50, child := some 58, quotient := 21 },
  { sourceId := 0, spec := ⟨19, 13, 15, 0, []⟩, rule := .prefix, base := .seed, H := 19, t := 13, used := 892, seed := some 5 },
  { sourceId := 0, spec := ⟨20, 13, 15, 18, []⟩, rule := .peel, x := 18, child := some 60, quotient := 19 },
  { sourceId := 0, spec := ⟨21, 13, 15, 63, []⟩, rule := .peel, x := 45, child := some 61, quotient := 20 },
  { sourceId := 0, spec := ⟨18, 12, 13, 0, []⟩, rule := .prefix, base := .seed, H := 18, t := 12, used := 760, seed := some 3 },
  { sourceId := 0, spec := ⟨19, 12, 13, 11, []⟩, rule := .peel, x := 11, child := some 63, quotient := 18 },
  { sourceId := 0, spec := ⟨20, 12, 13, 51, []⟩, rule := .peel, x := 40, child := some 64, quotient := 19 },
  { sourceId := 0, spec := ⟨18, 15, 0, 0, []⟩, rule := .prefix, base := .absorb, H := 18, t := 15, used := 690 },
  { sourceId := 0, spec := ⟨19, 15, 0, 36, []⟩, rule := .peel, x := 36, child := some 66 },
  { sourceId := 0, spec := ⟨17, 11, 7, 0, []⟩, rule := .prefix, base := .seed, H := 17, t := 11, used := 578, seed := some 2 },
  { sourceId := 0, spec := ⟨18, 11, 7, 25, []⟩, rule := .peel, x := 25, child := some 68, quotient := 17 },
  { sourceId := 0, spec := ⟨16, 11, 3, 0, []⟩, rule := .prefix, base := .absorb, H := 16, t := 11, used := 482 },
  { sourceId := 0, spec := ⟨17, 11, 3, 14, []⟩, rule := .peel, x := 14, child := some 70 },
  { sourceId := 0, spec := ⟨15, 1, 27, 0, []⟩, rule := .prefix, base := .seed, H := 15, t := 1, used := 388, seed := some 0 },
  { sourceId := 0, spec := ⟨16, 1, 27, 13, []⟩, rule := .peel, x := 13, child := some 72, quotient := 15 },
  { sourceId := 0, spec := ⟨14, 8, 4, 0, []⟩, rule := .prefix, base := .seed, H := 14, t := 8, used := 320, seed := some 1 },
  { sourceId := 0, spec := ⟨15, 8, 4, 5, []⟩, rule := .peel, x := 5, child := some 74, quotient := 14 },
  { sourceId := 0, spec := ⟨14, 5, 9, 0, []⟩, rule := .prefix, base := .seed, H := 14, t := 5, used := 278, seed := some 1 },
  { sourceId := 0, spec := ⟨41, 72, 9, 403, []⟩, rule := .prefix, base := .absorb, H := 41, t := 72, used := 8631 },
  { sourceId := 0, spec := ⟨42, 72, 2, 447, [⟨.tangentGroup, 742, 1, 15, [7, 84, 2, 12]⟩]⟩, rule := .commonLine, x := 44, child := some 77, group := some 0, removed := 7, quotient := 27, leftRank := 10287, rightRank := 819 },
  { sourceId := 0, spec := ⟨43, 72, 0, 602, [⟨.tangentGroup, 238, 1, 5, [2, 4, 2, 2]⟩, ⟨.tangentGroup, 763, 1, 15, [7, 84, 2, 12]⟩]⟩, rule := .commonLine, x := 155, allocation := [0, 0, 14, 0], child := some 78, group := some 0, removed := 2, quotient := 38, leftRank := 11261, rightRank := 860 }]

private def directPred903 : RootLiteral where
  key := ⟨4,41,903⟩
  step := ⟨false, 822, 81, [⟨.four, 1⟩, ⟨.multi 7, 1⟩], 0, 0⟩
  leftPath := .split ⟨4, 40, 822, 72, [⟨.four, 1⟩, ⟨.multi 7, 1⟩], .enhanced, false, 0⟩ ⟨770, 11, 0⟩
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
    (.terminal ⟨4, 11, 5, 95, [], .cone, false, 0⟩ (.paired 86 0 9))))))))))))))))))))))))))))))
  rightPath := .split ⟨41, 3, 72, 822, [⟨.four, 1⟩, ⟨.multi 7, 1⟩], .tangent, true, 0⟩ ⟨0, 220, 0⟩
    (.terminal ⟨41, 2, 0, 292, [⟨.four, 1⟩, ⟨.multi 7, 1⟩], .cone, true, 0⟩ (.groupedSquare [1, 0]))
  target := 0
  links := [⟨true, 0, false, 3⟩, ⟨true, 1, false, 6⟩, ⟨true, 2, false, 9⟩, ⟨true, 3, false, 12⟩, ⟨true, 4, false, 15⟩, ⟨true, 5, false, 17⟩, ⟨true, 6, false, 20⟩, ⟨true, 7, false, 23⟩, ⟨true, 8, false, 25⟩, ⟨true, 9, false, 27⟩, ⟨true, 10, false, 29⟩, ⟨true, 11, false, 31⟩, ⟨true, 12, false, 33⟩, ⟨true, 13, false, 35⟩, ⟨true, 14, false, 38⟩, ⟨true, 15, false, 41⟩, ⟨true, 16, false, 44⟩, ⟨true, 17, false, 47⟩, ⟨true, 18, false, 50⟩, ⟨true, 19, false, 53⟩, ⟨true, 20, false, 56⟩, ⟨true, 21, false, 59⟩, ⟨true, 22, false, 62⟩, ⟨true, 23, false, 65⟩, ⟨true, 24, false, 67⟩, ⟨true, 25, false, 69⟩, ⟨true, 26, false, 71⟩, ⟨true, 27, false, 73⟩, ⟨true, 28, false, 75⟩, ⟨true, 29, true, 76⟩, ⟨false, 0, false, 79⟩]
  quarticNodes := []

private theorem directPredChecked903 :
    (FiniteRoute.ordinary directPred903).check directPlans903 = true := by decide +kernel
/-- Checked independent quartic predecessor from `Final38EnhancedFamilyWitnesses.jsonl.gz`. -/

private def directPlans965 : Array PlanLiteral := #[
  { sourceId := 0, spec := ⟨42, 63, 52, 0, []⟩, rule := .seed, seed := some 23 },
  { sourceId := 0, spec := ⟨42, 61, 52, 390, [⟨.radials, 84, 1, 2, [2, 4, 2, 2]⟩]⟩, rule := .frozenPrefix, H := 42, t := 63, used := 9362, child := some 0 },
  { sourceId := 0, spec := ⟨43, 61, 52, 598, [⟨.radials, 86, 1, 2, [2, 4, 2, 2]⟩]⟩, rule := .peel, x := 208, child := some 1, leftRank := 11130, rightRank := 861 },
  { sourceId := 0, spec := ⟨44, 61, 52, 820, [⟨.radials, 88, 1, 2, [2, 4, 2, 2]⟩]⟩, rule := .peel, x := 222, child := some 2, leftRank := 12213, rightRank := 903 },
  { sourceId := 0, spec := ⟨41, 50, 78, 362, []⟩, rule := .prefix, base := .seed, H := 41, t := 50, used := 8792, extension := [[4, 362, 10240, 115, 75]], seed := some 24 },
  { sourceId := 0, spec := ⟨42, 50, 78, 559, []⟩, rule := .peel, x := 197, child := some 4, quotient := 41 },
  { sourceId := 0, spec := ⟨43, 50, 78, 770, []⟩, rule := .peel, x := 211, child := some 5, quotient := 42 },
  { sourceId := 0, spec := ⟨40, 68, 15, 315, []⟩, rule := .prefix, base := .absorb, H := 40, t := 68, used := 8186 },
  { sourceId := 0, spec := ⟨41, 68, 15, 502, []⟩, rule := .peel, x := 187, child := some 7 },
  { sourceId := 0, spec := ⟨42, 68, 15, 702, []⟩, rule := .peel, x := 200, child := some 8 },
  { sourceId := 0, spec := ⟨39, 56, 40, 279, []⟩, rule := .prefix, base := .seed, H := 39, t := 56, used := 7584, extension := [[4, 279, 8700, 109, 112]], seed := some 22 },
  { sourceId := 0, spec := ⟨40, 56, 40, 456, []⟩, rule := .peel, x := 177, child := some 10, quotient := 39 },
  { sourceId := 0, spec := ⟨41, 56, 40, 646, []⟩, rule := .peel, x := 190, child := some 11, quotient := 40 },
  { sourceId := 0, spec := ⟨38, 54, 36, 243, []⟩, rule := .prefix, base := .seed, H := 38, t := 54, used := 7020, extension := [[4, 243, 7992, 106, 126]], seed := some 20 },
  { sourceId := 0, spec := ⟨39, 54, 36, 411, []⟩, rule := .peel, x := 168, child := some 13, quotient := 38 },
  { sourceId := 0, spec := ⟨40, 54, 36, 592, []⟩, rule := .peel, x := 181, child := some 14, quotient := 39 },
  { sourceId := 0, spec := ⟨37, 61, 6, 201, []⟩, rule := .prefix, base := .absorb, H := 37, t := 61, used := 6493 },
  { sourceId := 0, spec := ⟨38, 61, 6, 360, []⟩, rule := .peel, x := 159, child := some 16 },
  { sourceId := 0, spec := ⟨39, 61, 6, 531, []⟩, rule := .peel, x := 171, child := some 17 },
  { sourceId := 0, spec := ⟨37, 41, 55, 328, []⟩, rule := .prefix, base := .seed, H := 37, t := 41, used := 6148, extension := [[4, 328, 7460, 103, 1]], seed := some 20 },
  { sourceId := 0, spec := ⟨38, 41, 55, 490, []⟩, rule := .peel, x := 162, child := some 19, quotient := 37 },
  { sourceId := 0, spec := ⟨35, 31, 75, 163, []⟩, rule := .prefix, base := .seed, H := 35, t := 31, used := 5482, extension := [[4, 163, 6134, 97, 120]], seed := some 18 },
  { sourceId := 0, spec := ⟨36, 31, 75, 305, []⟩, rule := .peel, x := 142, child := some 21, quotient := 35 },
  { sourceId := 0, spec := ⟨37, 31, 75, 459, []⟩, rule := .peel, x := 154, child := some 22, quotient := 36 },
  { sourceId := 0, spec := ⟨34, 52, 5, 130, []⟩, rule := .prefix, base := .absorb, H := 34, t := 52, used := 5048 },
  { sourceId := 0, spec := ⟨35, 52, 5, 263, []⟩, rule := .peel, x := 133, child := some 24 },
  { sourceId := 0, spec := ⟨36, 52, 5, 407, []⟩, rule := .peel, x := 144, child := some 25 },
  { sourceId := 0, spec := ⟨34, 47, 11, 224, []⟩, rule := .prefix, base := .absorb, H := 34, t := 47, used := 4770 },
  { sourceId := 0, spec := ⟨35, 47, 11, 360, []⟩, rule := .peel, x := 136, child := some 27 },
  { sourceId := 0, spec := ⟨33, 19, 84, 212, []⟩, rule := .prefix, base := .seed, H := 33, t := 19, used := 4333, extension := [[4, 212, 5181, 91, 2]], seed := some 16 },
  { sourceId := 0, spec := ⟨34, 19, 84, 341, []⟩, rule := .peel, x := 129, child := some 29, quotient := 33 },
  { sourceId := 0, spec := ⟨32, 41, 12, 180, []⟩, rule := .prefix, base := .absorb, H := 32, t := 41, used := 3968 },
  { sourceId := 0, spec := ⟨33, 41, 12, 300, []⟩, rule := .peel, x := 120, child := some 31 },
  { sourceId := 0, spec := ⟨31, 39, 10, 149, []⟩, rule := .prefix, base := .absorb, H := 31, t := 39, used := 3605 },
  { sourceId := 0, spec := ⟨32, 39, 10, 261, []⟩, rule := .peel, x := 112, child := some 33 },
  { sourceId := 0, spec := ⟨30, 16, 69, 139, []⟩, rule := .prefix, base := .seed, H := 30, t := 16, used := 3244, extension := [[4, 139, 3800, 82, 14]], seed := some 16 },
  { sourceId := 0, spec := ⟨31, 16, 69, 245, []⟩, rule := .peel, x := 106, child := some 35, quotient := 30 },
  { sourceId := 0, spec := ⟨29, 29, 24, 118, []⟩, rule := .prefix, base := .seed, H := 29, t := 29, used := 2939, extension := [[4, 118, 3411, 79, 6]], seed := some 15 },
  { sourceId := 0, spec := ⟨30, 29, 24, 216, []⟩, rule := .peel, x := 98, child := some 37, quotient := 29 },
  { sourceId := 0, spec := ⟨27, 21, 40, 22, []⟩, rule := .prefix, base := .seed, H := 27, t := 21, used := 2533, extension := [[4, 22, 2621, 73, 85]], seed := some 14 },
  { sourceId := 0, spec := ⟨28, 21, 40, 104, []⟩, rule := .peel, x := 82, child := some 39, quotient := 27 },
  { sourceId := 0, spec := ⟨29, 21, 40, 195, []⟩, rule := .peel, x := 91, child := some 40, quotient := 28 },
  { sourceId := 0, spec := ⟨26, 20, 36, 14, []⟩, rule := .prefix, base := .seed, H := 26, t := 20, used := 2264, extension := [[4, 14, 2320, 70, 70]], seed := some 12 },
  { sourceId := 0, spec := ⟨27, 20, 36, 90, []⟩, rule := .peel, x := 76, child := some 42, quotient := 26 },
  { sourceId := 0, spec := ⟨28, 20, 36, 175, []⟩, rule := .peel, x := 85, child := some 43, quotient := 27 },
  { sourceId := 0, spec := ⟨25, 25, 15, 2, []⟩, rule := .prefix, base := .seed, H := 25, t := 25, used := 2020, extension := [[4, 2, 2028, 67, 71]], seed := some 11 },
  { sourceId := 0, spec := ⟨26, 25, 15, 72, []⟩, rule := .peel, x := 70, child := some 45, quotient := 25 },
  { sourceId := 0, spec := ⟨27, 25, 15, 150, []⟩, rule := .peel, x := 78, child := some 46, quotient := 26 },
  { sourceId := 0, spec := ⟨24, 12, 46, 2, []⟩, rule := .prefix, base := .seed, H := 24, t := 12, used := 1780, extension := [[4, 2, 1788, 64, 44]], seed := some 10 },
  { sourceId := 0, spec := ⟨25, 12, 46, 66, []⟩, rule := .peel, x := 64, child := some 48, quotient := 24 },
  { sourceId := 0, spec := ⟨26, 12, 46, 138, []⟩, rule := .peel, x := 72, child := some 49, quotient := 25 },
  { sourceId := 0, spec := ⟨23, 6, 57, 6, []⟩, rule := .prefix, base := .seed, H := 23, t := 6, used := 1563, extension := [[4, 6, 1587, 61, 1]], seed := some 9 },
  { sourceId := 0, spec := ⟨24, 6, 57, 65, []⟩, rule := .peel, x := 59, child := some 51, quotient := 23 },
  { sourceId := 0, spec := ⟨25, 6, 57, 132, []⟩, rule := .peel, x := 67, child := some 52, quotient := 24 },
  { sourceId := 0, spec := ⟨22, 20, 11, 0, []⟩, rule := .prefix, base := .seed, H := 22, t := 20, used := 1380, seed := some 8 },
  { sourceId := 0, spec := ⟨23, 20, 11, 52, []⟩, rule := .peel, x := 52, child := some 54, quotient := 22 },
  { sourceId := 0, spec := ⟨24, 20, 11, 112, []⟩, rule := .peel, x := 60, child := some 55, quotient := 23 },
  { sourceId := 0, spec := ⟨21, 17, 14, 0, []⟩, rule := .prefix, base := .seed, H := 21, t := 17, used := 1201, seed := some 7 },
  { sourceId := 0, spec := ⟨22, 17, 14, 40, []⟩, rule := .peel, x := 40, child := some 57, quotient := 21 },
  { sourceId := 0, spec := ⟨23, 17, 14, 95, []⟩, rule := .peel, x := 55, child := some 58, quotient := 22 },
  { sourceId := 0, spec := ⟨20, 19, 3, 0, []⟩, rule := .prefix, base := .seed, H := 20, t := 19, used := 1042, seed := some 6 },
  { sourceId := 0, spec := ⟨21, 19, 3, 26, []⟩, rule := .peel, x := 26, child := some 60, quotient := 20 },
  { sourceId := 0, spec := ⟨22, 19, 3, 76, []⟩, rule := .peel, x := 50, child := some 61, quotient := 21 },
  { sourceId := 0, spec := ⟨19, 13, 15, 0, []⟩, rule := .prefix, base := .seed, H := 19, t := 13, used := 892, seed := some 5 },
  { sourceId := 0, spec := ⟨20, 13, 15, 18, []⟩, rule := .peel, x := 18, child := some 63, quotient := 19 },
  { sourceId := 0, spec := ⟨21, 13, 15, 63, []⟩, rule := .peel, x := 45, child := some 64, quotient := 20 },
  { sourceId := 0, spec := ⟨18, 12, 13, 0, []⟩, rule := .prefix, base := .seed, H := 18, t := 12, used := 760, seed := some 3 },
  { sourceId := 0, spec := ⟨19, 12, 13, 11, []⟩, rule := .peel, x := 11, child := some 66, quotient := 18 },
  { sourceId := 0, spec := ⟨20, 12, 13, 51, []⟩, rule := .peel, x := 40, child := some 67, quotient := 19 },
  { sourceId := 0, spec := ⟨18, 15, 0, 0, []⟩, rule := .prefix, base := .absorb, H := 18, t := 15, used := 690 },
  { sourceId := 0, spec := ⟨19, 15, 0, 36, []⟩, rule := .peel, x := 36, child := some 69 },
  { sourceId := 0, spec := ⟨17, 11, 7, 0, []⟩, rule := .prefix, base := .seed, H := 17, t := 11, used := 578, seed := some 2 },
  { sourceId := 0, spec := ⟨18, 11, 7, 25, []⟩, rule := .peel, x := 25, child := some 71, quotient := 17 },
  { sourceId := 0, spec := ⟨16, 11, 3, 0, []⟩, rule := .prefix, base := .absorb, H := 16, t := 11, used := 482 },
  { sourceId := 0, spec := ⟨17, 11, 3, 14, []⟩, rule := .peel, x := 14, child := some 73 },
  { sourceId := 0, spec := ⟨15, 1, 27, 0, []⟩, rule := .prefix, base := .seed, H := 15, t := 1, used := 388, seed := some 0 },
  { sourceId := 0, spec := ⟨16, 1, 27, 13, []⟩, rule := .peel, x := 13, child := some 75, quotient := 15 },
  { sourceId := 0, spec := ⟨14, 8, 4, 0, []⟩, rule := .prefix, base := .seed, H := 14, t := 8, used := 320, seed := some 1 },
  { sourceId := 0, spec := ⟨15, 8, 4, 5, []⟩, rule := .peel, x := 5, child := some 77, quotient := 14 },
  { sourceId := 0, spec := ⟨14, 5, 9, 0, []⟩, rule := .prefix, base := .seed, H := 14, t := 5, used := 278, seed := some 1 },
  { sourceId := 0, spec := ⟨43, 81, 3, 512, []⟩, rule := .prefix, base := .absorb, H := 43, t := 81, used := 9924 },
  { sourceId := 0, spec := ⟨44, 81, 1, 677, [⟨.tangentGroup, 244, 1, 5, [2, 4, 2, 2]⟩]⟩, rule := .commonLine, x := 165, child := some 80, group := some 0, removed := 2, quotient := 39, leftRank := 12137, rightRank := 901 }]

private def directPred965 : RootLiteral where
  key := ⟨4,42,965⟩
  step := ⟨false, 881, 84, [⟨.four, 1⟩], -98, -2⟩
  leftPath := .split ⟨4, 41, 881, 82, [⟨.four, 1⟩], .enhanced, false, -98⟩ ⟨820, 30, 0⟩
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
    (.terminal ⟨4, 11, 5, 95, [], .cone, false, 0⟩ (.paired 86 0 9)))))))))))))))))))))))))))))))
  rightPath := .split ⟨42, 3, 82, 881, [⟨.four, 1⟩], .tangent, true, -2⟩ ⟨1, 204, 0⟩
    (.terminal ⟨42, 2, 1, 285, [⟨.four, 1⟩], .cone, true, 0⟩ (.groupedSquare [0]))
  target := 0
  links := [⟨true, 0, false, 3⟩, ⟨true, 1, false, 6⟩, ⟨true, 2, false, 9⟩, ⟨true, 3, false, 12⟩, ⟨true, 4, false, 15⟩, ⟨true, 5, false, 18⟩, ⟨true, 6, false, 20⟩, ⟨true, 7, false, 23⟩, ⟨true, 8, false, 26⟩, ⟨true, 9, false, 28⟩, ⟨true, 10, false, 30⟩, ⟨true, 11, false, 32⟩, ⟨true, 12, false, 34⟩, ⟨true, 13, false, 36⟩, ⟨true, 14, false, 38⟩, ⟨true, 15, false, 41⟩, ⟨true, 16, false, 44⟩, ⟨true, 17, false, 47⟩, ⟨true, 18, false, 50⟩, ⟨true, 19, false, 53⟩, ⟨true, 20, false, 56⟩, ⟨true, 21, false, 59⟩, ⟨true, 22, false, 62⟩, ⟨true, 23, false, 65⟩, ⟨true, 24, false, 68⟩, ⟨true, 25, false, 70⟩, ⟨true, 26, false, 72⟩, ⟨true, 27, false, 74⟩, ⟨true, 28, false, 76⟩, ⟨true, 29, false, 78⟩, ⟨true, 30, true, 79⟩, ⟨false, 0, false, 81⟩]
  quarticNodes := []

private theorem directPredChecked965 :
    (FiniteRoute.ordinary directPred965).check directPlans965 = true := by decide +kernel

private def directLeftTail9375 : MixedPath :=
  .split ⟨5, 43, 7568, 1764, [], .cone, false, 0⟩ ⟨6751, 1729, 0⟩
    (.split ⟨5, 42, 6751, 2546, [], .cone, false, 0⟩ ⟨5985, 2516, 0⟩
    (.split ⟨5, 41, 5985, 3282, [], .cone, false, 0⟩ ⟨5289, 3174, 0⟩
    (.split ⟨5, 40, 5289, 3870, [], .cone, false, 0⟩ ⟨4618, 3851, 0⟩
    (.split ⟨5, 39, 4618, 4522, [], .cone, false, 0⟩ ⟨4017, 4408, 0⟩
    (.split ⟨5, 38, 4017, 5009, [], .cone, false, 0⟩ ⟨3439, 4975, 0⟩
    (.split ⟨5, 37, 3439, 5553, [], .cone, false, 0⟩ ⟨2923, 5439, 0⟩
    (.split ⟨5, 36, 2923, 5955, [], .cone, false, 0⟩ ⟨2439, 5870, 0⟩
    (.split ⟨5, 35, 2439, 6354, [], .cone, false, 0⟩ ⟨2002, 6232, 0⟩
    (.split ⟨5, 34, 2002, 6669, [], .cone, false, 0⟩ ⟨1615, 6491, 0⟩
    (.split ⟨5, 33, 1615, 6878, [], .cone, false, 0⟩ ⟨1254, 6730, 0⟩
    (.split ⟨5, 32, 1254, 7091, [], .cone, false, 0⟩ ⟨928, 6931, 0⟩
    (.split ⟨5, 31, 928, 7257, [], .cone, false, 0⟩ ⟨651, 7024, 0⟩
    (.split ⟨5, 30, 651, 7301, [], .cone, false, 0⟩ ⟨396, 7093, 0⟩
    (.split ⟨5, 29, 396, 7348, [], .cone, false, 0⟩ ⟨174, 7116, 0⟩
    (.terminal ⟨5, 28, 174, 7338, [], .cone, false, 0⟩ (.paired 7018 0 320))))))))))))))))

private def directRightTail9375 : MixedPath :=
  .split ⟨45,3,1,4278,[⟨.multi 12, 1⟩],.cone,true,0⟩ ⟨1,330,0⟩
    (.terminal ⟨45,2,1,330,[],.cone,true,0⟩ .square)

/-- The two checked marked quartic branches of the historical Gr(5,50) record. -/
theorem historical_quartic_root_5_45_9375 (K : Type*) [Field K] [CharZero K]
    (compute : ExtendedComputeOK) : AchievesRoot K ⟨5,45,9375⟩ := by
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have prevLeft : AchievesRoot K ⟨4,41,903⟩ := FiniteRoute.sound compute directPredChecked903
  have prevRight : AchievesRoot K ⟨4,42,965⟩ := FiniteRoute.sound compute directPredChecked965
  have leftTail := MixedPath.sound_correlated_full_rectangular_closed (K := K) (p := directLeftTail9375)
    compute.original (by decide +kernel) (by decide +kernel)
  have tail := MixedPath.sound_correlated_full_rectangular_closed (K := K) (p := directRightTail9375)
    compute.original (by decide +kernel) (by decide +kernel)
  have lWitness := direct_quartic_marked_rank (K := K) (s := 12) (m := 11)
    (a := 868) (c := 31) (b := 7568) (R := 155835)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (quartic_product_prefix_of_achieves (by decide) (by decide) (by decide) prevLeft)
    (by decide) (by decide) (by decide)
  have left := quartic_direct_signed_single (K := K) (s := 12) (m := 11)
    (a := 8436) (b := 927) (α := 7568) (β := 896) (r := 193675)
    (by decide) (-9) 0 directLeftTail9375.state
    ⟨194580,[(868,177),(7568,5),(31,45),(1,804)],896,-9⟩
    (by decide) rfl (by decide +kernel) (by decide) lWitness leftTail
  have rWitness := quartic_marked_nonradial (K := K) (s := 12) (m := 22)
    (t := 927) (b := 5084) (r := 156663) (R := 165939) (P := 177)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (quartic_product_prefix_of_achieves (by decide) (by decide) (by decide) prevRight)
    (by decide) (by decide) (by decide) (by decide)
  have right := quartic_marked_signed_single (K := K) (s := 12) (m := 22)
    (a := 927) (b := 8436) (α := 1) (β := 3352) (r := 191227)
    (by decide) (-1) 0 directRightTail9375.state
    ⟨194580,[(926,177),(1,45),(5084,5),(1,1860)],3352,-1⟩
    (by decide) rfl (by decide +kernel) (by decide) rWitness tail
  exact RootStep.sound_correlated (key := ⟨5,45,9375⟩)
    (step := ⟨false,8436,939,[⟨.multi 12, 1⟩],-9,-1⟩) (by decide +kernel) left right


/-- Checked independent quartic predecessor from the historical `SpecialRecords.json` and `CubicPlans.json`. -/

private def directPlans1170 : Array PlanLiteral := #[
  { sourceId := 0, spec := ⟨34, 52, 5, 130, []⟩, rule := .prefix, base := .absorb, H := 34, t := 52, used := 5048, extension := [[4, 130, 5568, 94, 134]] },
  { sourceId := 0, spec := ⟨35, 52, 5, 263, []⟩, rule := .peel, x := 133, child := some 0, quotient := 34, leftRank := 5701, rightRank := 560 },
  { sourceId := 0, spec := ⟨36, 52, 5, 407, []⟩, rule := .peel, x := 144, child := some 1, quotient := 35, leftRank := 6405, rightRank := 593 },
  { sourceId := 0, spec := ⟨34, 47, 11, 224, []⟩, rule := .prefix, base := .absorb, H := 34, t := 47, used := 4770, extension := [[4, 224, 5666, 94, 36]] },
  { sourceId := 0, spec := ⟨35, 47, 11, 360, []⟩, rule := .peel, x := 136, child := some 3, quotient := 34, leftRank := 5802, rightRank := 560 },
  { sourceId := 0, spec := ⟨33, 19, 84, 212, []⟩, rule := .prefix, base := .seed, H := 33, t := 19, used := 4333, extension := [[4, 212, 5181, 91, 2]], seed := some 16 },
  { sourceId := 0, spec := ⟨34, 19, 84, 341, []⟩, rule := .peel, x := 129, child := some 5, quotient := 33, leftRank := 5310, rightRank := 528 },
  { sourceId := 0, spec := ⟨32, 41, 12, 180, []⟩, rule := .prefix, base := .absorb, H := 32, t := 41, used := 3968, extension := [[4, 180, 4688, 88, 8]] },
  { sourceId := 0, spec := ⟨33, 41, 12, 300, []⟩, rule := .peel, x := 120, child := some 7, quotient := 32, leftRank := 4808, rightRank := 495 },
  { sourceId := 0, spec := ⟨31, 39, 10, 149, []⟩, rule := .prefix, base := .absorb, H := 31, t := 39, used := 3605, extension := [[4, 149, 4201, 85, 39]] },
  { sourceId := 0, spec := ⟨32, 39, 10, 261, []⟩, rule := .peel, x := 112, child := some 9, quotient := 31, leftRank := 4313, rightRank := 463 },
  { sourceId := 0, spec := ⟨30, 16, 69, 139, []⟩, rule := .prefix, base := .seed, H := 30, t := 16, used := 3244, extension := [[4, 139, 3800, 82, 14]], seed := some 16 },
  { sourceId := 0, spec := ⟨31, 16, 69, 245, []⟩, rule := .peel, x := 106, child := some 11, quotient := 30, leftRank := 3906, rightRank := 435 },
  { sourceId := 0, spec := ⟨29, 29, 24, 118, []⟩, rule := .prefix, base := .seed, H := 29, t := 29, used := 2939, extension := [[4, 118, 3411, 79, 6]], seed := some 15 },
  { sourceId := 0, spec := ⟨30, 29, 24, 216, []⟩, rule := .peel, x := 98, child := some 13, quotient := 29, leftRank := 3509, rightRank := 405 },
  { sourceId := 0, spec := ⟨27, 21, 40, 22, []⟩, rule := .prefix, base := .seed, H := 27, t := 21, used := 2533, extension := [[4, 22, 2621, 73, 85]], seed := some 14 },
  { sourceId := 0, spec := ⟨28, 21, 40, 104, []⟩, rule := .peel, x := 82, child := some 15, quotient := 27, leftRank := 2703, rightRank := 349 },
  { sourceId := 0, spec := ⟨29, 21, 40, 195, []⟩, rule := .peel, x := 91, child := some 16, quotient := 28, leftRank := 3143, rightRank := 376 },
  { sourceId := 0, spec := ⟨26, 20, 36, 14, []⟩, rule := .prefix, base := .seed, H := 26, t := 20, used := 2264, extension := [[4, 14, 2320, 70, 70]], seed := some 12 },
  { sourceId := 0, spec := ⟨27, 20, 36, 90, []⟩, rule := .peel, x := 76, child := some 18, quotient := 26, leftRank := 2396, rightRank := 324 },
  { sourceId := 0, spec := ⟨28, 20, 36, 175, []⟩, rule := .peel, x := 85, child := some 19, quotient := 27, leftRank := 2805, rightRank := 351 },
  { sourceId := 0, spec := ⟨25, 25, 15, 2, []⟩, rule := .prefix, base := .seed, H := 25, t := 25, used := 2020, extension := [[4, 2, 2028, 67, 71]], seed := some 11 },
  { sourceId := 0, spec := ⟨26, 25, 15, 72, []⟩, rule := .peel, x := 70, child := some 21, quotient := 25, leftRank := 2098, rightRank := 300 },
  { sourceId := 0, spec := ⟨27, 25, 15, 150, []⟩, rule := .peel, x := 78, child := some 22, quotient := 26, leftRank := 2476, rightRank := 324 },
  { sourceId := 0, spec := ⟨24, 12, 46, 2, []⟩, rule := .prefix, base := .seed, H := 24, t := 12, used := 1780, extension := [[4, 2, 1788, 64, 44]], seed := some 10 },
  { sourceId := 0, spec := ⟨25, 12, 46, 66, []⟩, rule := .peel, x := 64, child := some 24, quotient := 24, leftRank := 1852, rightRank := 274 },
  { sourceId := 0, spec := ⟨26, 12, 46, 138, []⟩, rule := .peel, x := 72, child := some 25, quotient := 25, leftRank := 2198, rightRank := 298 },
  { sourceId := 0, spec := ⟨23, 6, 57, 6, []⟩, rule := .prefix, base := .seed, H := 23, t := 6, used := 1563, extension := [[4, 6, 1587, 61, 1]], seed := some 9 },
  { sourceId := 0, spec := ⟨24, 6, 57, 65, []⟩, rule := .peel, x := 59, child := some 27, quotient := 23, leftRank := 1646, rightRank := 252 },
  { sourceId := 0, spec := ⟨25, 6, 57, 132, []⟩, rule := .peel, x := 67, child := some 28, quotient := 24, leftRank := 1965, rightRank := 276 },
  { sourceId := 0, spec := ⟨22, 20, 11, 0, []⟩, rule := .prefix, base := .seed, H := 22, t := 20, used := 1380, seed := some 8 },
  { sourceId := 0, spec := ⟨23, 20, 11, 52, []⟩, rule := .peel, x := 52, child := some 30, quotient := 22, leftRank := 1432, rightRank := 227 },
  { sourceId := 0, spec := ⟨24, 20, 11, 112, []⟩, rule := .peel, x := 60, child := some 31, quotient := 23, leftRank := 1719, rightRank := 251 },
  { sourceId := 0, spec := ⟨21, 17, 14, 0, []⟩, rule := .prefix, base := .seed, H := 21, t := 17, used := 1201, seed := some 7 },
  { sourceId := 0, spec := ⟨22, 17, 14, 40, []⟩, rule := .peel, x := 40, child := some 33, quotient := 21, leftRank := 1241, rightRank := 185 },
  { sourceId := 0, spec := ⟨23, 17, 14, 95, []⟩, rule := .peel, x := 55, child := some 34, quotient := 22, leftRank := 1481, rightRank := 230 },
  { sourceId := 0, spec := ⟨20, 19, 3, 0, []⟩, rule := .prefix, base := .seed, H := 20, t := 19, used := 1042, seed := some 6 },
  { sourceId := 0, spec := ⟨21, 19, 3, 26, []⟩, rule := .peel, x := 26, child := some 36, quotient := 20, leftRank := 1068, rightRank := 138 },
  { sourceId := 0, spec := ⟨22, 19, 3, 76, []⟩, rule := .peel, x := 50, child := some 37, quotient := 21, leftRank := 1256, rightRank := 210 },
  { sourceId := 0, spec := ⟨19, 13, 15, 0, []⟩, rule := .prefix, base := .seed, H := 19, t := 13, used := 892, seed := some 5 },
  { sourceId := 0, spec := ⟨20, 13, 15, 18, []⟩, rule := .peel, x := 18, child := some 39, quotient := 19, leftRank := 910, rightRank := 108 },
  { sourceId := 0, spec := ⟨21, 13, 15, 63, []⟩, rule := .peel, x := 45, child := some 40, quotient := 20, leftRank := 1063, rightRank := 189 },
  { sourceId := 0, spec := ⟨18, 12, 13, 0, []⟩, rule := .prefix, base := .seed, H := 18, t := 12, used := 760, seed := some 3 },
  { sourceId := 0, spec := ⟨19, 12, 13, 11, []⟩, rule := .peel, x := 11, child := some 42, quotient := 18, leftRank := 771, rightRank := 82 },
  { sourceId := 0, spec := ⟨20, 12, 13, 51, []⟩, rule := .peel, x := 40, child := some 43, quotient := 19, leftRank := 893, rightRank := 169 },
  { sourceId := 0, spec := ⟨18, 15, 0, 0, []⟩, rule := .prefix, base := .absorb, H := 18, t := 15, used := 690 },
  { sourceId := 0, spec := ⟨19, 15, 0, 36, []⟩, rule := .peel, x := 36, child := some 45, quotient := 18, leftRank := 726, rightRank := 153 },
  { sourceId := 0, spec := ⟨17, 11, 7, 0, []⟩, rule := .prefix, base := .seed, H := 17, t := 11, used := 578, seed := some 2 },
  { sourceId := 0, spec := ⟨18, 11, 7, 25, []⟩, rule := .peel, x := 25, child := some 47, quotient := 17, leftRank := 603, rightRank := 115 },
  { sourceId := 0, spec := ⟨16, 11, 3, 0, []⟩, rule := .prefix, base := .absorb, H := 16, t := 11, used := 482 },
  { sourceId := 0, spec := ⟨17, 11, 3, 14, []⟩, rule := .peel, x := 14, child := some 49, quotient := 16, leftRank := 496, rightRank := 78 },
  { sourceId := 0, spec := ⟨15, 1, 27, 0, []⟩, rule := .prefix, base := .seed, H := 15, t := 1, used := 388, seed := some 0 },
  { sourceId := 0, spec := ⟨16, 1, 27, 13, []⟩, rule := .peel, x := 13, child := some 51, quotient := 15, leftRank := 401, rightRank := 69 },
  { sourceId := 0, spec := ⟨14, 8, 4, 0, []⟩, rule := .prefix, base := .seed, H := 14, t := 8, used := 320, seed := some 1 },
  { sourceId := 0, spec := ⟨15, 8, 4, 5, []⟩, rule := .peel, x := 5, child := some 53, quotient := 14, leftRank := 325, rightRank := 43 },
  { sourceId := 0, spec := ⟨14, 5, 9, 0, []⟩, rule := .prefix, base := .seed, H := 14, t := 5, used := 278, seed := some 1 },
  { sourceId := 0, spec := ⟨35, 31, 75, 163, []⟩, rule := .prefix, base := .seed, H := 35, t := 31, used := 5482, extension := [[4, 163, 6134, 97, 120]], seed := some 18 },
  { sourceId := 0, spec := ⟨36, 31, 75, 305, []⟩, rule := .peel, x := 142, child := some 56, quotient := 35, leftRank := 6276, rightRank := 594 },
  { sourceId := 0, spec := ⟨37, 31, 75, 459, []⟩, rule := .peel, x := 154, child := some 57, quotient := 36, leftRank := 7024, rightRank := 630 },
  { sourceId := 0, spec := ⟨37, 61, 6, 201, []⟩, rule := .prefix, base := .absorb, H := 37, t := 61, used := 6493, extension := [[4, 201, 7297, 103, 164]] },
  { sourceId := 0, spec := ⟨38, 61, 6, 360, []⟩, rule := .peel, x := 159, child := some 59, quotient := 37, leftRank := 7456, rightRank := 666 },
  { sourceId := 0, spec := ⟨39, 61, 6, 531, []⟩, rule := .peel, x := 171, child := some 60, quotient := 38, leftRank := 8293, rightRank := 702 },
  { sourceId := 0, spec := ⟨37, 41, 55, 328, []⟩, rule := .prefix, base := .seed, H := 37, t := 41, used := 6148, extension := [[4, 328, 7460, 103, 1]], seed := some 20 },
  { sourceId := 0, spec := ⟨38, 41, 55, 490, []⟩, rule := .peel, x := 162, child := some 62, quotient := 37, leftRank := 7622, rightRank := 664 },
  { sourceId := 0, spec := ⟨38, 54, 36, 243, []⟩, rule := .prefix, base := .seed, H := 38, t := 54, used := 7020, extension := [[4, 243, 7992, 106, 126]], seed := some 20 },
  { sourceId := 0, spec := ⟨39, 54, 36, 411, []⟩, rule := .peel, x := 168, child := some 64, quotient := 38, leftRank := 8160, rightRank := 702 },
  { sourceId := 0, spec := ⟨40, 54, 36, 592, []⟩, rule := .peel, x := 181, child := some 65, quotient := 39, leftRank := 9043, rightRank := 741 },
  { sourceId := 0, spec := ⟨39, 56, 40, 279, []⟩, rule := .prefix, base := .seed, H := 39, t := 56, used := 7584, extension := [[4, 279, 8700, 109, 112]], seed := some 22 },
  { sourceId := 0, spec := ⟨40, 56, 40, 456, []⟩, rule := .peel, x := 177, child := some 67, quotient := 39, leftRank := 8877, rightRank := 739 },
  { sourceId := 0, spec := ⟨41, 56, 40, 646, []⟩, rule := .peel, x := 190, child := some 68, quotient := 40, leftRank := 9806, rightRank := 778 },
  { sourceId := 0, spec := ⟨40, 68, 15, 315, []⟩, rule := .prefix, base := .absorb, H := 40, t := 68, used := 8186, extension := [[4, 315, 9446, 112, 98]] },
  { sourceId := 0, spec := ⟨41, 68, 15, 502, []⟩, rule := .peel, x := 187, child := some 70, quotient := 40, leftRank := 9633, rightRank := 780 },
  { sourceId := 0, spec := ⟨42, 68, 15, 702, []⟩, rule := .peel, x := 200, child := some 71, quotient := 41, leftRank := 10613, rightRank := 819 },
  { sourceId := 0, spec := ⟨41, 50, 78, 362, []⟩, rule := .prefix, base := .seed, H := 41, t := 50, used := 8792, extension := [[4, 362, 10240, 115, 75]], seed := some 24 },
  { sourceId := 0, spec := ⟨42, 50, 78, 559, []⟩, rule := .peel, x := 197, child := some 73, quotient := 41, leftRank := 10437, rightRank := 819 },
  { sourceId := 0, spec := ⟨43, 50, 78, 770, []⟩, rule := .peel, x := 211, child := some 74, quotient := 42, leftRank := 11467, rightRank := 861 },
  { sourceId := 0, spec := ⟨42, 55, 74, 392, []⟩, rule := .prefix, base := .seed, H := 42, t := 55, used := 9450, extension := [[4, 392, 11018, 118, 108]], seed := some 24 },
  { sourceId := 0, spec := ⟨43, 55, 74, 599, []⟩, rule := .peel, x := 207, child := some 76, quotient := 42, leftRank := 11225, rightRank := 860 },
  { sourceId := 0, spec := ⟨44, 55, 74, 820, []⟩, rule := .peel, x := 221, child := some 77, quotient := 43, leftRank := 12306, rightRank := 902 },
  { sourceId := 0, spec := ⟨43, 71, 38, 427, []⟩, rule := .prefix, base := .seed, H := 43, t := 71, used := 10149, extension := [[4, 427, 11857, 121, 121]], seed := some 26 },
  { sourceId := 0, spec := ⟨44, 71, 38, 644, []⟩, rule := .peel, x := 217, child := some 79, quotient := 43, leftRank := 12074, rightRank := 902 },
  { sourceId := 0, spec := ⟨45, 71, 38, 875, []⟩, rule := .peel, x := 231, child := some 80, quotient := 44, leftRank := 13207, rightRank := 944 },
  { sourceId := 0, spec := ⟨45, 74, 51, 508, []⟩, rule := .prefix, base := .seed, H := 45, t := 74, used := 11591, extension := [[4, 508, 13623, 127, 186]], seed := some 29 },
  { sourceId := 0, spec := ⟨46, 74, 51, 747, []⟩, rule := .peel, x := 239, child := some 82, quotient := 45, leftRank := 13862, rightRank := 990 },
  { sourceId := 0, spec := ⟨47, 74, 51, 1001, []⟩, rule := .peel, x := 254, child := some 83, quotient := 46, leftRank := 15106, rightRank := 1035 },
  { sourceId := 0, spec := ⟨44, 55, 96, 475, []⟩, rule := .prefix, base := .seed, H := 44, t := 55, used := 10852, extension := [[4, 475, 12752, 124, 120]], seed := some 28 },
  { sourceId := 0, spec := ⟨45, 55, 96, 703, []⟩, rule := .peel, x := 228, child := some 85, quotient := 44, leftRank := 12980, rightRank := 945 },
  { sourceId := 0, spec := ⟨46, 55, 96, 946, []⟩, rule := .peel, x := 243, child := some 86, quotient := 45, leftRank := 14168, rightRank := 990 },
  { sourceId := 0, spec := ⟨46, 94, 1, 589, []⟩, rule := .prefix, base := .absorb, H := 46, t := 94, used := 12264, extension := [[4, 589, 14620, 130, 170]] },
  { sourceId := 0, spec := ⟨47, 94, 1, 839, []⟩, rule := .peel, x := 250, child := some 88, quotient := 46, leftRank := 14870, rightRank := 1033 }]

private def directPred1170 : RootLiteral where
  key := ⟨4,45,1170⟩
  step := ⟨false, 1075, 95, [], -30, -76⟩
  leftPath := .split ⟨4, 44, 1075, 95, [], .enhanced, false, -30⟩ ⟨1001, 44, 0⟩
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
    (.terminal ⟨4, 11, 5, 95, [], .cone, false, 0⟩ (.paired 86 0 9))))))))))))))))))))))))))))))))))
  rightPath := .split ⟨45, 3, 95, 1075, [], .tangent, true, -76⟩ ⟨1, 236, 0⟩
    (.terminal ⟨45, 2, 1, 330, [], .cone, true, 0⟩ .square)
  target := 0
  links := [⟨true, 0, false, 84⟩, ⟨true, 1, false, 87⟩, ⟨true, 2, false, 81⟩, ⟨true, 3, false, 78⟩, ⟨true, 4, false, 75⟩, ⟨true, 5, false, 72⟩, ⟨true, 6, false, 69⟩, ⟨true, 7, false, 66⟩, ⟨true, 8, false, 61⟩, ⟨true, 9, false, 63⟩, ⟨true, 10, false, 58⟩, ⟨true, 11, false, 2⟩, ⟨true, 12, false, 4⟩, ⟨true, 13, false, 6⟩, ⟨true, 14, false, 8⟩, ⟨true, 15, false, 10⟩, ⟨true, 16, false, 12⟩, ⟨true, 17, false, 14⟩, ⟨true, 18, false, 17⟩, ⟨true, 19, false, 20⟩, ⟨true, 20, false, 23⟩, ⟨true, 21, false, 26⟩, ⟨true, 22, false, 29⟩, ⟨true, 23, false, 32⟩, ⟨true, 24, false, 35⟩, ⟨true, 25, false, 38⟩, ⟨true, 26, false, 41⟩, ⟨true, 27, false, 44⟩, ⟨true, 28, false, 46⟩, ⟨true, 29, false, 48⟩, ⟨true, 30, false, 50⟩, ⟨true, 31, false, 52⟩, ⟨true, 32, false, 54⟩, ⟨true, 33, true, 55⟩, ⟨false, 0, false, 89⟩]
  quarticNodes := []

private theorem directPredChecked1170 :
    (FiniteRoute.ordinary directPred1170).check directPlans1170 = true := by decide +kernel
/-- Checked independent quartic predecessor from the historical `SpecialRecords.json` and `CubicPlans.json`. -/

private def directPlans1244 : Array PlanLiteral := #[
  { sourceId := 0, spec := ⟨34, 52, 5, 130, []⟩, rule := .prefix, base := .absorb, H := 34, t := 52, used := 5048, extension := [[4, 130, 5568, 94, 134]] },
  { sourceId := 0, spec := ⟨35, 52, 5, 263, []⟩, rule := .peel, x := 133, child := some 0, quotient := 34, leftRank := 5701, rightRank := 560 },
  { sourceId := 0, spec := ⟨36, 52, 5, 407, []⟩, rule := .peel, x := 144, child := some 1, quotient := 35, leftRank := 6405, rightRank := 593 },
  { sourceId := 0, spec := ⟨34, 47, 11, 224, []⟩, rule := .prefix, base := .absorb, H := 34, t := 47, used := 4770, extension := [[4, 224, 5666, 94, 36]] },
  { sourceId := 0, spec := ⟨35, 47, 11, 360, []⟩, rule := .peel, x := 136, child := some 3, quotient := 34, leftRank := 5802, rightRank := 560 },
  { sourceId := 0, spec := ⟨33, 19, 84, 212, []⟩, rule := .prefix, base := .seed, H := 33, t := 19, used := 4333, extension := [[4, 212, 5181, 91, 2]], seed := some 16 },
  { sourceId := 0, spec := ⟨34, 19, 84, 341, []⟩, rule := .peel, x := 129, child := some 5, quotient := 33, leftRank := 5310, rightRank := 528 },
  { sourceId := 0, spec := ⟨32, 41, 12, 180, []⟩, rule := .prefix, base := .absorb, H := 32, t := 41, used := 3968, extension := [[4, 180, 4688, 88, 8]] },
  { sourceId := 0, spec := ⟨33, 41, 12, 300, []⟩, rule := .peel, x := 120, child := some 7, quotient := 32, leftRank := 4808, rightRank := 495 },
  { sourceId := 0, spec := ⟨31, 39, 10, 149, []⟩, rule := .prefix, base := .absorb, H := 31, t := 39, used := 3605, extension := [[4, 149, 4201, 85, 39]] },
  { sourceId := 0, spec := ⟨32, 39, 10, 261, []⟩, rule := .peel, x := 112, child := some 9, quotient := 31, leftRank := 4313, rightRank := 463 },
  { sourceId := 0, spec := ⟨30, 16, 69, 139, []⟩, rule := .prefix, base := .seed, H := 30, t := 16, used := 3244, extension := [[4, 139, 3800, 82, 14]], seed := some 16 },
  { sourceId := 0, spec := ⟨31, 16, 69, 245, []⟩, rule := .peel, x := 106, child := some 11, quotient := 30, leftRank := 3906, rightRank := 435 },
  { sourceId := 0, spec := ⟨29, 29, 24, 118, []⟩, rule := .prefix, base := .seed, H := 29, t := 29, used := 2939, extension := [[4, 118, 3411, 79, 6]], seed := some 15 },
  { sourceId := 0, spec := ⟨30, 29, 24, 216, []⟩, rule := .peel, x := 98, child := some 13, quotient := 29, leftRank := 3509, rightRank := 405 },
  { sourceId := 0, spec := ⟨27, 21, 40, 22, []⟩, rule := .prefix, base := .seed, H := 27, t := 21, used := 2533, extension := [[4, 22, 2621, 73, 85]], seed := some 14 },
  { sourceId := 0, spec := ⟨28, 21, 40, 104, []⟩, rule := .peel, x := 82, child := some 15, quotient := 27, leftRank := 2703, rightRank := 349 },
  { sourceId := 0, spec := ⟨29, 21, 40, 195, []⟩, rule := .peel, x := 91, child := some 16, quotient := 28, leftRank := 3143, rightRank := 376 },
  { sourceId := 0, spec := ⟨26, 20, 36, 14, []⟩, rule := .prefix, base := .seed, H := 26, t := 20, used := 2264, extension := [[4, 14, 2320, 70, 70]], seed := some 12 },
  { sourceId := 0, spec := ⟨27, 20, 36, 90, []⟩, rule := .peel, x := 76, child := some 18, quotient := 26, leftRank := 2396, rightRank := 324 },
  { sourceId := 0, spec := ⟨28, 20, 36, 175, []⟩, rule := .peel, x := 85, child := some 19, quotient := 27, leftRank := 2805, rightRank := 351 },
  { sourceId := 0, spec := ⟨25, 25, 15, 2, []⟩, rule := .prefix, base := .seed, H := 25, t := 25, used := 2020, extension := [[4, 2, 2028, 67, 71]], seed := some 11 },
  { sourceId := 0, spec := ⟨26, 25, 15, 72, []⟩, rule := .peel, x := 70, child := some 21, quotient := 25, leftRank := 2098, rightRank := 300 },
  { sourceId := 0, spec := ⟨27, 25, 15, 150, []⟩, rule := .peel, x := 78, child := some 22, quotient := 26, leftRank := 2476, rightRank := 324 },
  { sourceId := 0, spec := ⟨24, 12, 46, 2, []⟩, rule := .prefix, base := .seed, H := 24, t := 12, used := 1780, extension := [[4, 2, 1788, 64, 44]], seed := some 10 },
  { sourceId := 0, spec := ⟨25, 12, 46, 66, []⟩, rule := .peel, x := 64, child := some 24, quotient := 24, leftRank := 1852, rightRank := 274 },
  { sourceId := 0, spec := ⟨26, 12, 46, 138, []⟩, rule := .peel, x := 72, child := some 25, quotient := 25, leftRank := 2198, rightRank := 298 },
  { sourceId := 0, spec := ⟨23, 6, 57, 6, []⟩, rule := .prefix, base := .seed, H := 23, t := 6, used := 1563, extension := [[4, 6, 1587, 61, 1]], seed := some 9 },
  { sourceId := 0, spec := ⟨24, 6, 57, 65, []⟩, rule := .peel, x := 59, child := some 27, quotient := 23, leftRank := 1646, rightRank := 252 },
  { sourceId := 0, spec := ⟨25, 6, 57, 132, []⟩, rule := .peel, x := 67, child := some 28, quotient := 24, leftRank := 1965, rightRank := 276 },
  { sourceId := 0, spec := ⟨22, 20, 11, 0, []⟩, rule := .prefix, base := .seed, H := 22, t := 20, used := 1380, seed := some 8 },
  { sourceId := 0, spec := ⟨23, 20, 11, 52, []⟩, rule := .peel, x := 52, child := some 30, quotient := 22, leftRank := 1432, rightRank := 227 },
  { sourceId := 0, spec := ⟨24, 20, 11, 112, []⟩, rule := .peel, x := 60, child := some 31, quotient := 23, leftRank := 1719, rightRank := 251 },
  { sourceId := 0, spec := ⟨21, 17, 14, 0, []⟩, rule := .prefix, base := .seed, H := 21, t := 17, used := 1201, seed := some 7 },
  { sourceId := 0, spec := ⟨22, 17, 14, 40, []⟩, rule := .peel, x := 40, child := some 33, quotient := 21, leftRank := 1241, rightRank := 185 },
  { sourceId := 0, spec := ⟨23, 17, 14, 95, []⟩, rule := .peel, x := 55, child := some 34, quotient := 22, leftRank := 1481, rightRank := 230 },
  { sourceId := 0, spec := ⟨20, 19, 3, 0, []⟩, rule := .prefix, base := .seed, H := 20, t := 19, used := 1042, seed := some 6 },
  { sourceId := 0, spec := ⟨21, 19, 3, 26, []⟩, rule := .peel, x := 26, child := some 36, quotient := 20, leftRank := 1068, rightRank := 138 },
  { sourceId := 0, spec := ⟨22, 19, 3, 76, []⟩, rule := .peel, x := 50, child := some 37, quotient := 21, leftRank := 1256, rightRank := 210 },
  { sourceId := 0, spec := ⟨19, 13, 15, 0, []⟩, rule := .prefix, base := .seed, H := 19, t := 13, used := 892, seed := some 5 },
  { sourceId := 0, spec := ⟨20, 13, 15, 18, []⟩, rule := .peel, x := 18, child := some 39, quotient := 19, leftRank := 910, rightRank := 108 },
  { sourceId := 0, spec := ⟨21, 13, 15, 63, []⟩, rule := .peel, x := 45, child := some 40, quotient := 20, leftRank := 1063, rightRank := 189 },
  { sourceId := 0, spec := ⟨18, 12, 13, 0, []⟩, rule := .prefix, base := .seed, H := 18, t := 12, used := 760, seed := some 3 },
  { sourceId := 0, spec := ⟨19, 12, 13, 11, []⟩, rule := .peel, x := 11, child := some 42, quotient := 18, leftRank := 771, rightRank := 82 },
  { sourceId := 0, spec := ⟨20, 12, 13, 51, []⟩, rule := .peel, x := 40, child := some 43, quotient := 19, leftRank := 893, rightRank := 169 },
  { sourceId := 0, spec := ⟨18, 15, 0, 0, []⟩, rule := .prefix, base := .absorb, H := 18, t := 15, used := 690 },
  { sourceId := 0, spec := ⟨19, 15, 0, 36, []⟩, rule := .peel, x := 36, child := some 45, quotient := 18, leftRank := 726, rightRank := 153 },
  { sourceId := 0, spec := ⟨17, 11, 7, 0, []⟩, rule := .prefix, base := .seed, H := 17, t := 11, used := 578, seed := some 2 },
  { sourceId := 0, spec := ⟨18, 11, 7, 25, []⟩, rule := .peel, x := 25, child := some 47, quotient := 17, leftRank := 603, rightRank := 115 },
  { sourceId := 0, spec := ⟨16, 11, 3, 0, []⟩, rule := .prefix, base := .absorb, H := 16, t := 11, used := 482 },
  { sourceId := 0, spec := ⟨17, 11, 3, 14, []⟩, rule := .peel, x := 14, child := some 49, quotient := 16, leftRank := 496, rightRank := 78 },
  { sourceId := 0, spec := ⟨15, 1, 27, 0, []⟩, rule := .prefix, base := .seed, H := 15, t := 1, used := 388, seed := some 0 },
  { sourceId := 0, spec := ⟨16, 1, 27, 13, []⟩, rule := .peel, x := 13, child := some 51, quotient := 15, leftRank := 401, rightRank := 69 },
  { sourceId := 0, spec := ⟨14, 8, 4, 0, []⟩, rule := .prefix, base := .seed, H := 14, t := 8, used := 320, seed := some 1 },
  { sourceId := 0, spec := ⟨15, 8, 4, 5, []⟩, rule := .peel, x := 5, child := some 53, quotient := 14, leftRank := 325, rightRank := 43 },
  { sourceId := 0, spec := ⟨14, 5, 9, 0, []⟩, rule := .prefix, base := .seed, H := 14, t := 5, used := 278, seed := some 1 },
  { sourceId := 0, spec := ⟨35, 31, 75, 163, []⟩, rule := .prefix, base := .seed, H := 35, t := 31, used := 5482, extension := [[4, 163, 6134, 97, 120]], seed := some 18 },
  { sourceId := 0, spec := ⟨36, 31, 75, 305, []⟩, rule := .peel, x := 142, child := some 56, quotient := 35, leftRank := 6276, rightRank := 594 },
  { sourceId := 0, spec := ⟨37, 31, 75, 459, []⟩, rule := .peel, x := 154, child := some 57, quotient := 36, leftRank := 7024, rightRank := 630 },
  { sourceId := 0, spec := ⟨37, 61, 6, 201, []⟩, rule := .prefix, base := .absorb, H := 37, t := 61, used := 6493, extension := [[4, 201, 7297, 103, 164]] },
  { sourceId := 0, spec := ⟨38, 61, 6, 360, []⟩, rule := .peel, x := 159, child := some 59, quotient := 37, leftRank := 7456, rightRank := 666 },
  { sourceId := 0, spec := ⟨39, 61, 6, 531, []⟩, rule := .peel, x := 171, child := some 60, quotient := 38, leftRank := 8293, rightRank := 702 },
  { sourceId := 0, spec := ⟨37, 41, 55, 328, []⟩, rule := .prefix, base := .seed, H := 37, t := 41, used := 6148, extension := [[4, 328, 7460, 103, 1]], seed := some 20 },
  { sourceId := 0, spec := ⟨38, 41, 55, 490, []⟩, rule := .peel, x := 162, child := some 62, quotient := 37, leftRank := 7622, rightRank := 664 },
  { sourceId := 0, spec := ⟨38, 54, 36, 243, []⟩, rule := .prefix, base := .seed, H := 38, t := 54, used := 7020, extension := [[4, 243, 7992, 106, 126]], seed := some 20 },
  { sourceId := 0, spec := ⟨39, 54, 36, 411, []⟩, rule := .peel, x := 168, child := some 64, quotient := 38, leftRank := 8160, rightRank := 702 },
  { sourceId := 0, spec := ⟨40, 54, 36, 592, []⟩, rule := .peel, x := 181, child := some 65, quotient := 39, leftRank := 9043, rightRank := 741 },
  { sourceId := 0, spec := ⟨39, 56, 40, 279, []⟩, rule := .prefix, base := .seed, H := 39, t := 56, used := 7584, extension := [[4, 279, 8700, 109, 112]], seed := some 22 },
  { sourceId := 0, spec := ⟨40, 56, 40, 456, []⟩, rule := .peel, x := 177, child := some 67, quotient := 39, leftRank := 8877, rightRank := 739 },
  { sourceId := 0, spec := ⟨41, 56, 40, 646, []⟩, rule := .peel, x := 190, child := some 68, quotient := 40, leftRank := 9806, rightRank := 778 },
  { sourceId := 0, spec := ⟨40, 68, 15, 315, []⟩, rule := .prefix, base := .absorb, H := 40, t := 68, used := 8186, extension := [[4, 315, 9446, 112, 98]] },
  { sourceId := 0, spec := ⟨41, 68, 15, 502, []⟩, rule := .peel, x := 187, child := some 70, quotient := 40, leftRank := 9633, rightRank := 780 },
  { sourceId := 0, spec := ⟨42, 68, 15, 702, []⟩, rule := .peel, x := 200, child := some 71, quotient := 41, leftRank := 10613, rightRank := 819 },
  { sourceId := 0, spec := ⟨41, 50, 78, 362, []⟩, rule := .prefix, base := .seed, H := 41, t := 50, used := 8792, extension := [[4, 362, 10240, 115, 75]], seed := some 24 },
  { sourceId := 0, spec := ⟨42, 50, 78, 559, []⟩, rule := .peel, x := 197, child := some 73, quotient := 41, leftRank := 10437, rightRank := 819 },
  { sourceId := 0, spec := ⟨43, 50, 78, 770, []⟩, rule := .peel, x := 211, child := some 74, quotient := 42, leftRank := 11467, rightRank := 861 },
  { sourceId := 0, spec := ⟨42, 55, 74, 392, []⟩, rule := .prefix, base := .seed, H := 42, t := 55, used := 9450, extension := [[4, 392, 11018, 118, 108]], seed := some 24 },
  { sourceId := 0, spec := ⟨43, 55, 74, 599, []⟩, rule := .peel, x := 207, child := some 76, quotient := 42, leftRank := 11225, rightRank := 860 },
  { sourceId := 0, spec := ⟨44, 55, 74, 820, []⟩, rule := .peel, x := 221, child := some 77, quotient := 43, leftRank := 12306, rightRank := 902 },
  { sourceId := 0, spec := ⟨43, 71, 38, 427, []⟩, rule := .prefix, base := .seed, H := 43, t := 71, used := 10149, extension := [[4, 427, 11857, 121, 121]], seed := some 26 },
  { sourceId := 0, spec := ⟨44, 71, 38, 644, []⟩, rule := .peel, x := 217, child := some 79, quotient := 43, leftRank := 12074, rightRank := 902 },
  { sourceId := 0, spec := ⟨45, 71, 38, 875, []⟩, rule := .peel, x := 231, child := some 80, quotient := 44, leftRank := 13207, rightRank := 944 },
  { sourceId := 0, spec := ⟨44, 55, 96, 475, []⟩, rule := .prefix, base := .seed, H := 44, t := 55, used := 10852, extension := [[4, 475, 12752, 124, 120]], seed := some 28 },
  { sourceId := 0, spec := ⟨45, 55, 96, 703, []⟩, rule := .peel, x := 228, child := some 82, quotient := 44, leftRank := 12980, rightRank := 945 },
  { sourceId := 0, spec := ⟨46, 55, 96, 946, []⟩, rule := .peel, x := 243, child := some 83, quotient := 45, leftRank := 14168, rightRank := 990 },
  { sourceId := 0, spec := ⟨47, 95, 0, 785, []⟩, rule := .prefix, base := .absorb, H := 47, t := 95, used := 12635, extension := [[4, 785, 15775, 133, 41]] },
  { sourceId := 0, spec := ⟨48, 95, 0, 1050, []⟩, rule := .peel, x := 265, child := some 85, quotient := 47, leftRank := 16040, rightRank := 1080 },
  { sourceId := 0, spec := ⟨45, 49, 125, 508, []⟩, rule := .prefix, base := .seed, H := 45, t := 49, used := 11598, extension := [[4, 508, 13630, 127, 179]], seed := some 29 },
  { sourceId := 0, spec := ⟨46, 49, 125, 747, []⟩, rule := .peel, x := 239, child := some 87, quotient := 45, leftRank := 13869, rightRank := 989 },
  { sourceId := 0, spec := ⟨47, 49, 125, 1001, []⟩, rule := .peel, x := 254, child := some 88, quotient := 46, leftRank := 15112, rightRank := 1034 },
  { sourceId := 0, spec := ⟨47, 99, 0, 607, []⟩, rule := .prefix, base := .absorb, H := 47, t := 99, used := 13167, extension := [[4, 607, 15595, 133, 221]] },
  { sourceId := 0, spec := ⟨48, 99, 0, 868, []⟩, rule := .peel, x := 261, child := some 90, quotient := 47, leftRank := 15856, rightRank := 1080 }]

private def directPred1244 : RootLiteral where
  key := ⟨4,46,1244⟩
  step := ⟨false, 1145, 99, [], -77, -83⟩
  leftPath := .split ⟨4, 45, 1145, 99, [], .enhanced, false, -77⟩ ⟨1050, 99, 0⟩
    (.split ⟨4, 44, 1050, 194, [], .cone, false, 0⟩ ⟨1001, 69, 0⟩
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
    (.terminal ⟨4, 11, 5, 95, [], .cone, false, 0⟩ (.paired 86 0 9)))))))))))))))))))))))))))))))))))
  rightPath := .split ⟨46, 3, 99, 1145, [], .tangent, true, -83⟩ ⟨0, 277, 0⟩
    (.terminal ⟨46, 2, 0, 376, [], .cone, true, 0⟩ .cone)
  target := 0
  links := [⟨true, 0, false, 86⟩, ⟨true, 1, false, 89⟩, ⟨true, 2, false, 84⟩, ⟨true, 3, false, 81⟩, ⟨true, 4, false, 78⟩, ⟨true, 5, false, 75⟩, ⟨true, 6, false, 72⟩, ⟨true, 7, false, 69⟩, ⟨true, 8, false, 66⟩, ⟨true, 9, false, 61⟩, ⟨true, 10, false, 63⟩, ⟨true, 11, false, 58⟩, ⟨true, 12, false, 2⟩, ⟨true, 13, false, 4⟩, ⟨true, 14, false, 6⟩, ⟨true, 15, false, 8⟩, ⟨true, 16, false, 10⟩, ⟨true, 17, false, 12⟩, ⟨true, 18, false, 14⟩, ⟨true, 19, false, 17⟩, ⟨true, 20, false, 20⟩, ⟨true, 21, false, 23⟩, ⟨true, 22, false, 26⟩, ⟨true, 23, false, 29⟩, ⟨true, 24, false, 32⟩, ⟨true, 25, false, 35⟩, ⟨true, 26, false, 38⟩, ⟨true, 27, false, 41⟩, ⟨true, 28, false, 44⟩, ⟨true, 29, false, 46⟩, ⟨true, 30, false, 48⟩, ⟨true, 31, false, 50⟩, ⟨true, 32, false, 52⟩, ⟨true, 33, false, 54⟩, ⟨true, 34, true, 55⟩, ⟨false, 0, false, 91⟩]
  quarticNodes := []

private theorem directPredChecked1244 :
    (FiniteRoute.ordinary directPred1244).check directPlans1244 = true := by decide +kernel

private def directLeftTail12856 : MixedPath :=
  .split ⟨5, 47, 10548, 2284, [], .cone, false, 0⟩ ⟨9494, 2264, 0⟩
    (.split ⟨5, 46, 9494, 3318, [], .cone, false, 0⟩ ⟨8510, 3266, 0⟩
    (.split ⟨5, 45, 8510, 4250, [], .cone, false, 0⟩ ⟨7614, 4086, 0⟩
    (.split ⟨5, 44, 7614, 4982, [], .cone, false, 0⟩ ⟨6743, 4943, 0⟩
    (.split ⟨5, 43, 6743, 5814, [], .cone, false, 0⟩ ⟨5934, 5746, 0⟩
    (.split ⟨5, 42, 5934, 6555, [], .cone, false, 0⟩ ⟨5166, 6531, 0⟩
    (.split ⟨5, 41, 5166, 7299, [], .cone, false, 0⟩ ⟨4469, 7193, 0⟩
    (.split ⟨5, 40, 4469, 7890, [], .cone, false, 0⟩ ⟨3798, 7869, 0⟩
    (.split ⟨5, 39, 3798, 8540, [], .cone, false, 0⟩ ⟨3198, 8420, 0⟩
    (.split ⟨5, 38, 3198, 9020, [], .cone, false, 0⟩ ⟨2622, 8976, 0⟩
    (.split ⟨5, 37, 2622, 9552, [], .cone, false, 0⟩ ⟨2109, 9424, 0⟩
    (.split ⟨5, 36, 2109, 9937, [], .cone, false, 0⟩ ⟨1629, 9834, 0⟩
    (.split ⟨5, 35, 1629, 10314, [], .cone, false, 0⟩ ⟨1197, 10170, 0⟩
    (.split ⟨5, 34, 1197, 10602, [], .cone, false, 0⟩ ⟨799, 10464, 0⟩
    (.split ⟨5, 33, 799, 10862, [], .cone, false, 0⟩ ⟨462, 10618, 0⟩
    (.split ⟨5, 32, 462, 10955, [], .cone, false, 0⟩ ⟨136, 10792, 0⟩
    (.terminal ⟨5, 31, 136, 11118, [], .cone, false, 0⟩ (.paired 10336 0 782)))))))))))))))))

private def directRightTail12856 : MixedPath :=
  .split ⟨49,3,0,5518,[⟨.multi 7, 1⟩],.cone,true,0⟩ ⟨0,425,0⟩
    (.terminal ⟨49,2,0,425,[],.cone,true,0⟩ .cone)

/-- The two checked marked quartic branches of the historical Gr(5,54) record. -/
theorem historical_quartic_root_5_49_12856 (K : Type*) [Field K] [CharZero K]
    (compute : ExtendedComputeOK) : AchievesRoot K ⟨5,49,12856⟩ := by
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have prevLeft : AchievesRoot K ⟨4,45,1170⟩ := FiniteRoute.sound compute directPredChecked1170
  have prevRight : AchievesRoot K ⟨4,46,1244⟩ := FiniteRoute.sound compute directPredChecked1244
  have leftTail := MixedPath.sound_correlated_full_rectangular_closed (K := K) (p := directLeftTail12856)
    compute.original (by decide +kernel) (by decide +kernel)
  have tail := MixedPath.sound_correlated_full_rectangular_closed (K := K) (p := directRightTail12856)
    compute.original (by decide +kernel) (by decide +kernel)
  have lWitness := direct_quartic_marked_rank (K := K) (s := 7) (m := 30)
    (a := 1117) (c := 17) (b := 10548) (R := 216841)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (quartic_product_prefix_of_achieves (by decide) (by decide) (by decide) prevLeft)
    (by decide) (by decide) (by decide)
  have left := quartic_direct_signed_single (K := K) (s := 7) (m := 30)
    (a := 11665) (b := 1184) (α := 10548) (β := 1167) (r := 269581)
    (by decide) (23) 0 directLeftTail12856.state
    ⟨270725,[(1117,193),(10548,5),(17,49),(1,427)],1167,23⟩
    (by decide) rfl (by decide +kernel) (by decide) lWitness leftTail
  have rWitness := quartic_marked_nonradial (K := K) (s := 7) (m := 36)
    (t := 1184) (b := 7331) (r := 219040) (R := 229779) (P := 193)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (quartic_product_prefix_of_achieves (by decide) (by decide) (by decide) prevRight)
    (by decide) (by decide) (by decide) (by decide)
  have right := quartic_marked_signed_single (K := K) (s := 7) (m := 36)
    (a := 1184) (b := 11665) (α := 0) (β := 4334) (r := 266434)
    (by decide) (43) 0 directRightTail12856.state
    ⟨270725,[(1184,193),(0,49),(7331,5),(1,1267)],4334,43⟩
    (by decide) rfl (by decide +kernel) (by decide) rWitness tail
  exact RootStep.sound_correlated (key := ⟨5,49,12856⟩)
    (step := ⟨false,11665,1191,[⟨.multi 7, 1⟩],23,43⟩) (by decide +kernel) left right


/-- Checked independent quartic predecessor from the historical `SpecialRecords.json` and `CubicPlans.json`. -/

private def directPlans1402 : Array PlanLiteral := #[
  { sourceId := 0, spec := ⟨34, 52, 5, 130, []⟩, rule := .prefix, base := .absorb, H := 34, t := 52, used := 5048, extension := [[4, 130, 5568, 94, 134]] },
  { sourceId := 0, spec := ⟨35, 52, 5, 263, []⟩, rule := .peel, x := 133, child := some 0, quotient := 34, leftRank := 5701, rightRank := 560 },
  { sourceId := 0, spec := ⟨36, 52, 5, 407, []⟩, rule := .peel, x := 144, child := some 1, quotient := 35, leftRank := 6405, rightRank := 593 },
  { sourceId := 0, spec := ⟨34, 47, 11, 224, []⟩, rule := .prefix, base := .absorb, H := 34, t := 47, used := 4770, extension := [[4, 224, 5666, 94, 36]] },
  { sourceId := 0, spec := ⟨35, 47, 11, 360, []⟩, rule := .peel, x := 136, child := some 3, quotient := 34, leftRank := 5802, rightRank := 560 },
  { sourceId := 0, spec := ⟨33, 19, 84, 212, []⟩, rule := .prefix, base := .seed, H := 33, t := 19, used := 4333, extension := [[4, 212, 5181, 91, 2]], seed := some 16 },
  { sourceId := 0, spec := ⟨34, 19, 84, 341, []⟩, rule := .peel, x := 129, child := some 5, quotient := 33, leftRank := 5310, rightRank := 528 },
  { sourceId := 0, spec := ⟨32, 41, 12, 180, []⟩, rule := .prefix, base := .absorb, H := 32, t := 41, used := 3968, extension := [[4, 180, 4688, 88, 8]] },
  { sourceId := 0, spec := ⟨33, 41, 12, 300, []⟩, rule := .peel, x := 120, child := some 7, quotient := 32, leftRank := 4808, rightRank := 495 },
  { sourceId := 0, spec := ⟨31, 39, 10, 149, []⟩, rule := .prefix, base := .absorb, H := 31, t := 39, used := 3605, extension := [[4, 149, 4201, 85, 39]] },
  { sourceId := 0, spec := ⟨32, 39, 10, 261, []⟩, rule := .peel, x := 112, child := some 9, quotient := 31, leftRank := 4313, rightRank := 463 },
  { sourceId := 0, spec := ⟨30, 16, 69, 139, []⟩, rule := .prefix, base := .seed, H := 30, t := 16, used := 3244, extension := [[4, 139, 3800, 82, 14]], seed := some 16 },
  { sourceId := 0, spec := ⟨31, 16, 69, 245, []⟩, rule := .peel, x := 106, child := some 11, quotient := 30, leftRank := 3906, rightRank := 435 },
  { sourceId := 0, spec := ⟨29, 29, 24, 118, []⟩, rule := .prefix, base := .seed, H := 29, t := 29, used := 2939, extension := [[4, 118, 3411, 79, 6]], seed := some 15 },
  { sourceId := 0, spec := ⟨30, 29, 24, 216, []⟩, rule := .peel, x := 98, child := some 13, quotient := 29, leftRank := 3509, rightRank := 405 },
  { sourceId := 0, spec := ⟨27, 21, 40, 22, []⟩, rule := .prefix, base := .seed, H := 27, t := 21, used := 2533, extension := [[4, 22, 2621, 73, 85]], seed := some 14 },
  { sourceId := 0, spec := ⟨28, 21, 40, 104, []⟩, rule := .peel, x := 82, child := some 15, quotient := 27, leftRank := 2703, rightRank := 349 },
  { sourceId := 0, spec := ⟨29, 21, 40, 195, []⟩, rule := .peel, x := 91, child := some 16, quotient := 28, leftRank := 3143, rightRank := 376 },
  { sourceId := 0, spec := ⟨26, 20, 36, 14, []⟩, rule := .prefix, base := .seed, H := 26, t := 20, used := 2264, extension := [[4, 14, 2320, 70, 70]], seed := some 12 },
  { sourceId := 0, spec := ⟨27, 20, 36, 90, []⟩, rule := .peel, x := 76, child := some 18, quotient := 26, leftRank := 2396, rightRank := 324 },
  { sourceId := 0, spec := ⟨28, 20, 36, 175, []⟩, rule := .peel, x := 85, child := some 19, quotient := 27, leftRank := 2805, rightRank := 351 },
  { sourceId := 0, spec := ⟨25, 25, 15, 2, []⟩, rule := .prefix, base := .seed, H := 25, t := 25, used := 2020, extension := [[4, 2, 2028, 67, 71]], seed := some 11 },
  { sourceId := 0, spec := ⟨26, 25, 15, 72, []⟩, rule := .peel, x := 70, child := some 21, quotient := 25, leftRank := 2098, rightRank := 300 },
  { sourceId := 0, spec := ⟨27, 25, 15, 150, []⟩, rule := .peel, x := 78, child := some 22, quotient := 26, leftRank := 2476, rightRank := 324 },
  { sourceId := 0, spec := ⟨24, 12, 46, 2, []⟩, rule := .prefix, base := .seed, H := 24, t := 12, used := 1780, extension := [[4, 2, 1788, 64, 44]], seed := some 10 },
  { sourceId := 0, spec := ⟨25, 12, 46, 66, []⟩, rule := .peel, x := 64, child := some 24, quotient := 24, leftRank := 1852, rightRank := 274 },
  { sourceId := 0, spec := ⟨26, 12, 46, 138, []⟩, rule := .peel, x := 72, child := some 25, quotient := 25, leftRank := 2198, rightRank := 298 },
  { sourceId := 0, spec := ⟨23, 6, 57, 6, []⟩, rule := .prefix, base := .seed, H := 23, t := 6, used := 1563, extension := [[4, 6, 1587, 61, 1]], seed := some 9 },
  { sourceId := 0, spec := ⟨24, 6, 57, 65, []⟩, rule := .peel, x := 59, child := some 27, quotient := 23, leftRank := 1646, rightRank := 252 },
  { sourceId := 0, spec := ⟨25, 6, 57, 132, []⟩, rule := .peel, x := 67, child := some 28, quotient := 24, leftRank := 1965, rightRank := 276 },
  { sourceId := 0, spec := ⟨22, 20, 11, 0, []⟩, rule := .prefix, base := .seed, H := 22, t := 20, used := 1380, seed := some 8 },
  { sourceId := 0, spec := ⟨23, 20, 11, 52, []⟩, rule := .peel, x := 52, child := some 30, quotient := 22, leftRank := 1432, rightRank := 227 },
  { sourceId := 0, spec := ⟨24, 20, 11, 112, []⟩, rule := .peel, x := 60, child := some 31, quotient := 23, leftRank := 1719, rightRank := 251 },
  { sourceId := 0, spec := ⟨21, 17, 14, 0, []⟩, rule := .prefix, base := .seed, H := 21, t := 17, used := 1201, seed := some 7 },
  { sourceId := 0, spec := ⟨22, 17, 14, 40, []⟩, rule := .peel, x := 40, child := some 33, quotient := 21, leftRank := 1241, rightRank := 185 },
  { sourceId := 0, spec := ⟨23, 17, 14, 95, []⟩, rule := .peel, x := 55, child := some 34, quotient := 22, leftRank := 1481, rightRank := 230 },
  { sourceId := 0, spec := ⟨20, 19, 3, 0, []⟩, rule := .prefix, base := .seed, H := 20, t := 19, used := 1042, seed := some 6 },
  { sourceId := 0, spec := ⟨21, 19, 3, 26, []⟩, rule := .peel, x := 26, child := some 36, quotient := 20, leftRank := 1068, rightRank := 138 },
  { sourceId := 0, spec := ⟨22, 19, 3, 76, []⟩, rule := .peel, x := 50, child := some 37, quotient := 21, leftRank := 1256, rightRank := 210 },
  { sourceId := 0, spec := ⟨19, 13, 15, 0, []⟩, rule := .prefix, base := .seed, H := 19, t := 13, used := 892, seed := some 5 },
  { sourceId := 0, spec := ⟨20, 13, 15, 18, []⟩, rule := .peel, x := 18, child := some 39, quotient := 19, leftRank := 910, rightRank := 108 },
  { sourceId := 0, spec := ⟨21, 13, 15, 63, []⟩, rule := .peel, x := 45, child := some 40, quotient := 20, leftRank := 1063, rightRank := 189 },
  { sourceId := 0, spec := ⟨18, 12, 13, 0, []⟩, rule := .prefix, base := .seed, H := 18, t := 12, used := 760, seed := some 3 },
  { sourceId := 0, spec := ⟨19, 12, 13, 11, []⟩, rule := .peel, x := 11, child := some 42, quotient := 18, leftRank := 771, rightRank := 82 },
  { sourceId := 0, spec := ⟨20, 12, 13, 51, []⟩, rule := .peel, x := 40, child := some 43, quotient := 19, leftRank := 893, rightRank := 169 },
  { sourceId := 0, spec := ⟨18, 15, 0, 0, []⟩, rule := .prefix, base := .absorb, H := 18, t := 15, used := 690 },
  { sourceId := 0, spec := ⟨19, 15, 0, 36, []⟩, rule := .peel, x := 36, child := some 45, quotient := 18, leftRank := 726, rightRank := 153 },
  { sourceId := 0, spec := ⟨17, 11, 7, 0, []⟩, rule := .prefix, base := .seed, H := 17, t := 11, used := 578, seed := some 2 },
  { sourceId := 0, spec := ⟨18, 11, 7, 25, []⟩, rule := .peel, x := 25, child := some 47, quotient := 17, leftRank := 603, rightRank := 115 },
  { sourceId := 0, spec := ⟨16, 11, 3, 0, []⟩, rule := .prefix, base := .absorb, H := 16, t := 11, used := 482 },
  { sourceId := 0, spec := ⟨17, 11, 3, 14, []⟩, rule := .peel, x := 14, child := some 49, quotient := 16, leftRank := 496, rightRank := 78 },
  { sourceId := 0, spec := ⟨15, 1, 27, 0, []⟩, rule := .prefix, base := .seed, H := 15, t := 1, used := 388, seed := some 0 },
  { sourceId := 0, spec := ⟨16, 1, 27, 13, []⟩, rule := .peel, x := 13, child := some 51, quotient := 15, leftRank := 401, rightRank := 69 },
  { sourceId := 0, spec := ⟨14, 8, 4, 0, []⟩, rule := .prefix, base := .seed, H := 14, t := 8, used := 320, seed := some 1 },
  { sourceId := 0, spec := ⟨15, 8, 4, 5, []⟩, rule := .peel, x := 5, child := some 53, quotient := 14, leftRank := 325, rightRank := 43 },
  { sourceId := 0, spec := ⟨14, 5, 9, 0, []⟩, rule := .prefix, base := .seed, H := 14, t := 5, used := 278, seed := some 1 },
  { sourceId := 0, spec := ⟨35, 31, 75, 163, []⟩, rule := .prefix, base := .seed, H := 35, t := 31, used := 5482, extension := [[4, 163, 6134, 97, 120]], seed := some 18 },
  { sourceId := 0, spec := ⟨36, 31, 75, 305, []⟩, rule := .peel, x := 142, child := some 56, quotient := 35, leftRank := 6276, rightRank := 594 },
  { sourceId := 0, spec := ⟨37, 31, 75, 459, []⟩, rule := .peel, x := 154, child := some 57, quotient := 36, leftRank := 7024, rightRank := 630 },
  { sourceId := 0, spec := ⟨37, 61, 6, 201, []⟩, rule := .prefix, base := .absorb, H := 37, t := 61, used := 6493, extension := [[4, 201, 7297, 103, 164]] },
  { sourceId := 0, spec := ⟨38, 61, 6, 360, []⟩, rule := .peel, x := 159, child := some 59, quotient := 37, leftRank := 7456, rightRank := 666 },
  { sourceId := 0, spec := ⟨39, 61, 6, 531, []⟩, rule := .peel, x := 171, child := some 60, quotient := 38, leftRank := 8293, rightRank := 702 },
  { sourceId := 0, spec := ⟨37, 41, 55, 328, []⟩, rule := .prefix, base := .seed, H := 37, t := 41, used := 6148, extension := [[4, 328, 7460, 103, 1]], seed := some 20 },
  { sourceId := 0, spec := ⟨38, 41, 55, 490, []⟩, rule := .peel, x := 162, child := some 62, quotient := 37, leftRank := 7622, rightRank := 664 },
  { sourceId := 0, spec := ⟨38, 54, 36, 243, []⟩, rule := .prefix, base := .seed, H := 38, t := 54, used := 7020, extension := [[4, 243, 7992, 106, 126]], seed := some 20 },
  { sourceId := 0, spec := ⟨39, 54, 36, 411, []⟩, rule := .peel, x := 168, child := some 64, quotient := 38, leftRank := 8160, rightRank := 702 },
  { sourceId := 0, spec := ⟨40, 54, 36, 592, []⟩, rule := .peel, x := 181, child := some 65, quotient := 39, leftRank := 9043, rightRank := 741 },
  { sourceId := 0, spec := ⟨39, 56, 40, 279, []⟩, rule := .prefix, base := .seed, H := 39, t := 56, used := 7584, extension := [[4, 279, 8700, 109, 112]], seed := some 22 },
  { sourceId := 0, spec := ⟨40, 56, 40, 456, []⟩, rule := .peel, x := 177, child := some 67, quotient := 39, leftRank := 8877, rightRank := 739 },
  { sourceId := 0, spec := ⟨41, 56, 40, 646, []⟩, rule := .peel, x := 190, child := some 68, quotient := 40, leftRank := 9806, rightRank := 778 },
  { sourceId := 0, spec := ⟨40, 68, 15, 315, []⟩, rule := .prefix, base := .absorb, H := 40, t := 68, used := 8186, extension := [[4, 315, 9446, 112, 98]] },
  { sourceId := 0, spec := ⟨41, 68, 15, 502, []⟩, rule := .peel, x := 187, child := some 70, quotient := 40, leftRank := 9633, rightRank := 780 },
  { sourceId := 0, spec := ⟨42, 68, 15, 702, []⟩, rule := .peel, x := 200, child := some 71, quotient := 41, leftRank := 10613, rightRank := 819 },
  { sourceId := 0, spec := ⟨41, 50, 78, 362, []⟩, rule := .prefix, base := .seed, H := 41, t := 50, used := 8792, extension := [[4, 362, 10240, 115, 75]], seed := some 24 },
  { sourceId := 0, spec := ⟨42, 50, 78, 559, []⟩, rule := .peel, x := 197, child := some 73, quotient := 41, leftRank := 10437, rightRank := 819 },
  { sourceId := 0, spec := ⟨43, 50, 78, 770, []⟩, rule := .peel, x := 211, child := some 74, quotient := 42, leftRank := 11467, rightRank := 861 },
  { sourceId := 0, spec := ⟨42, 55, 74, 392, []⟩, rule := .prefix, base := .seed, H := 42, t := 55, used := 9450, extension := [[4, 392, 11018, 118, 108]], seed := some 24 },
  { sourceId := 0, spec := ⟨43, 55, 74, 599, []⟩, rule := .peel, x := 207, child := some 76, quotient := 42, leftRank := 11225, rightRank := 860 },
  { sourceId := 0, spec := ⟨44, 55, 74, 820, []⟩, rule := .peel, x := 221, child := some 77, quotient := 43, leftRank := 12306, rightRank := 902 },
  { sourceId := 0, spec := ⟨43, 71, 38, 427, []⟩, rule := .prefix, base := .seed, H := 43, t := 71, used := 10149, extension := [[4, 427, 11857, 121, 121]], seed := some 26 },
  { sourceId := 0, spec := ⟨44, 71, 38, 644, []⟩, rule := .peel, x := 217, child := some 79, quotient := 43, leftRank := 12074, rightRank := 902 },
  { sourceId := 0, spec := ⟨45, 71, 38, 875, []⟩, rule := .peel, x := 231, child := some 80, quotient := 44, leftRank := 13207, rightRank := 944 },
  { sourceId := 0, spec := ⟨44, 55, 96, 475, []⟩, rule := .prefix, base := .seed, H := 44, t := 55, used := 10852, extension := [[4, 475, 12752, 124, 120]], seed := some 28 },
  { sourceId := 0, spec := ⟨45, 55, 96, 703, []⟩, rule := .peel, x := 228, child := some 82, quotient := 44, leftRank := 12980, rightRank := 945 },
  { sourceId := 0, spec := ⟨46, 55, 96, 946, []⟩, rule := .peel, x := 243, child := some 83, quotient := 45, leftRank := 14168, rightRank := 990 },
  { sourceId := 0, spec := ⟨45, 64, 81, 508, []⟩, rule := .prefix, base := .seed, H := 45, t := 64, used := 11611, extension := [[4, 508, 13643, 127, 166]], seed := some 28 },
  { sourceId := 0, spec := ⟨46, 64, 81, 747, []⟩, rule := .peel, x := 239, child := some 85, quotient := 45, leftRank := 13882, rightRank := 990 },
  { sourceId := 0, spec := ⟨47, 64, 81, 1001, []⟩, rule := .peel, x := 254, child := some 86, quotient := 46, leftRank := 15126, rightRank := 1035 },
  { sourceId := 0, spec := ⟨46, 85, 31, 551, []⟩, rule := .prefix, base := .absorb, H := 46, t := 85, used := 12414, extension := [[4, 551, 14618, 130, 172]] },
  { sourceId := 0, spec := ⟨47, 85, 31, 800, []⟩, rule := .peel, x := 249, child := some 88, quotient := 46, leftRank := 14867, rightRank := 1033 },
  { sourceId := 0, spec := ⟨48, 85, 31, 1065, []⟩, rule := .peel, x := 265, child := some 89, quotient := 47, leftRank := 16165, rightRank := 1081 },
  { sourceId := 0, spec := ⟨48, 73, 90, 660, []⟩, rule := .prefix, base := .seed, H := 48, t := 73, used := 14068, extension := [[4, 660, 16708, 136, 180]], seed := some 29 },
  { sourceId := 0, spec := ⟨49, 73, 90, 933, []⟩, rule := .peel, x := 273, child := some 91, quotient := 48, leftRank := 16981, rightRank := 1128 },
  { sourceId := 0, spec := ⟨50, 73, 90, 1222, []⟩, rule := .peel, x := 289, child := some 92, quotient := 49, leftRank := 18398, rightRank := 1176 },
  { sourceId := 0, spec := ⟨47, 72, 81, 612, []⟩, rule := .prefix, base := .seed, H := 47, t := 72, used := 13221, extension := [[4, 612, 15669, 133, 147]], seed := some 29 },
  { sourceId := 0, spec := ⟨48, 72, 81, 873, []⟩, rule := .peel, x := 261, child := some 94, quotient := 47, leftRank := 15930, rightRank := 1080 },
  { sourceId := 0, spec := ⟨49, 72, 81, 1150, []⟩, rule := .peel, x := 277, child := some 95, quotient := 48, leftRank := 17287, rightRank := 1128 },
  { sourceId := 0, spec := ⟨49, 106, 1, 740, []⟩, rule := .prefix, base := .absorb, H := 49, t := 106, used := 14781, extension := [[4, 740, 17741, 139, 266]] },
  { sourceId := 0, spec := ⟨50, 106, 1, 1025, []⟩, rule := .peel, x := 285, child := some 97, quotient := 49, leftRank := 18026, rightRank := 1174 }]

private def directPred1402 : RootLiteral where
  key := ⟨4,48,1402⟩
  step := ⟨false, 1295, 107, [], -9, -130⟩
  leftPath := .split ⟨4, 47, 1295, 107, [], .enhanced, false, -9⟩ ⟨1222, 17, 0⟩
    (.split ⟨4, 46, 1222, 90, [], .cone, false, 0⟩ ⟨1150, 9, 0⟩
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
    (.terminal ⟨4, 11, 5, 95, [], .cone, false, 0⟩ (.paired 86 0 9)))))))))))))))))))))))))))))))))))))
  rightPath := .split ⟨48, 3, 107, 1295, [], .tangent, true, -130⟩ ⟨1, 270, 0⟩
    (.terminal ⟨48, 2, 1, 376, [], .cone, true, 0⟩ .square)
  target := 0
  links := [⟨true, 0, false, 93⟩, ⟨true, 1, false, 96⟩, ⟨true, 2, false, 90⟩, ⟨true, 3, false, 87⟩, ⟨true, 4, false, 84⟩, ⟨true, 5, false, 81⟩, ⟨true, 6, false, 78⟩, ⟨true, 7, false, 75⟩, ⟨true, 8, false, 72⟩, ⟨true, 9, false, 69⟩, ⟨true, 10, false, 66⟩, ⟨true, 11, false, 61⟩, ⟨true, 12, false, 63⟩, ⟨true, 13, false, 58⟩, ⟨true, 14, false, 2⟩, ⟨true, 15, false, 4⟩, ⟨true, 16, false, 6⟩, ⟨true, 17, false, 8⟩, ⟨true, 18, false, 10⟩, ⟨true, 19, false, 12⟩, ⟨true, 20, false, 14⟩, ⟨true, 21, false, 17⟩, ⟨true, 22, false, 20⟩, ⟨true, 23, false, 23⟩, ⟨true, 24, false, 26⟩, ⟨true, 25, false, 29⟩, ⟨true, 26, false, 32⟩, ⟨true, 27, false, 35⟩, ⟨true, 28, false, 38⟩, ⟨true, 29, false, 41⟩, ⟨true, 30, false, 44⟩, ⟨true, 31, false, 46⟩, ⟨true, 32, false, 48⟩, ⟨true, 33, false, 50⟩, ⟨true, 34, false, 52⟩, ⟨true, 35, false, 54⟩, ⟨true, 36, true, 55⟩, ⟨false, 0, false, 98⟩]
  quarticNodes := []

private theorem directPredChecked1402 :
    (FiniteRoute.ordinary directPred1402).check directPlans1402 = true := by decide +kernel

private def directLeftTail14921 : MixedPath :=
  .split ⟨5, 49, 12335, 2562, [], .cone, false, 0⟩ ⟨11172, 2454, 0⟩
    (.split ⟨5, 48, 11172, 3617, [], .cone, false, 0⟩ ⟨10056, 3587, 0⟩
    (.split ⟨5, 47, 10056, 4703, [], .cone, false, 0⟩ ⟨9024, 4596, 0⟩
    (.split ⟨5, 46, 9024, 5628, [], .cone, false, 0⟩ ⟨8027, 5626, 0⟩
    (.split ⟨5, 45, 8027, 6623, [], .cone, false, 0⟩ ⟨7119, 6505, 0⟩
    (.split ⟨5, 44, 7119, 7413, [], .cone, false, 0⟩ ⟨6248, 7373, 0⟩
    (.split ⟨5, 43, 6248, 8244, [], .cone, false, 0⟩ ⟨5461, 8089, 0⟩
    (.split ⟨5, 42, 5461, 8876, [], .cone, false, 0⟩ ⟨4704, 8808, 0⟩
    (.split ⟨5, 41, 4704, 9565, [], .cone, false, 0⟩ ⟨4018, 9415, 0⟩
    (.split ⟨5, 40, 4018, 10101, [], .cone, false, 0⟩ ⟨3348, 10075, 0⟩
    (.split ⟨5, 39, 3348, 10745, [], .cone, false, 0⟩ ⟨2730, 10694, 0⟩
    (.split ⟨5, 38, 2730, 11312, [], .cone, false, 0⟩ ⟨2166, 11220, 0⟩
    (.split ⟨5, 37, 2166, 11784, [], .cone, false, 0⟩ ⟨1665, 11608, 0⟩
    (.split ⟨5, 36, 1665, 12109, [], .cone, false, 0⟩ ⟨1179, 12028, 0⟩
    (.split ⟨5, 35, 1179, 12514, [], .cone, false, 0⟩ ⟨742, 12388, 0⟩
    (.split ⟨5, 34, 742, 12825, [], .cone, false, 0⟩ ⟨340, 12701, 0⟩
    (.terminal ⟨5, 33, 340, 13103, [], .cone, false, 0⟩ (.paired 12869 0 234)))))))))))))))))

private def localState14921 : MixedState := ⟨51,3,2,6114,[⟨.multi 10,1⟩],.cone,true,0⟩
private def localLeaf14921 : MixedPath := .terminal ⟨51,2,1,425,[],.cone,true,0⟩ .square
private def localPlans14921 : Array PlanLiteral := #[
  { sourceId := 12675, spec := ⟨52,1,1,5250,[⟨.localCube,40,1,22,[10,180,2,18]⟩]⟩,
    rule := .orbitExtension, H := 52, t := 1, extension := [[0,0,1],[1,1],[2,5250]] },
  { sourceId := 12676, spec := ⟨53,1,1,5690,[⟨.localCube,40,1,22,[10,180,2,18]⟩]⟩,
    rule := .peel, x := 440, leftRank := 21678, rightRank := 1324, child := some 0 }
]

/-- The two checked marked quartic branches of the historical Gr(5,56) record. -/
theorem historical_quartic_root_5_51_14921 (K : Type*) [Field K] [CharZero K]
    (compute : ExtendedComputeOK) : AchievesRoot K ⟨5,51,14921⟩ := by
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have prevLeft : AchievesRoot K ⟨4,48,1402⟩ := FiniteRoute.sound compute directPredChecked1402
  have prevRight : AchievesRoot K ⟨4,48,1402⟩ := FiniteRoute.sound compute directPredChecked1402
  have leftTail := MixedPath.sound_correlated_full_rectangular_closed (K := K) (p := directLeftTail14921)
    compute.original (by decide +kernel) (by decide +kernel)
  have leaf := MixedPath.sound_correlated_full_rectangular_closed (K := K) (p := localLeaf14921)
    compute.original (by decide +kernel) (by decide +kernel)
  have tail : CorrelatedAchieves K localState14921 :=
    supported_local_override_sound compute.original localPlans14921 (step := ⟨1,424,0⟩)
      (right := ⟨23426,[(1,151),(1,51),(5690,4),(1,40)],424,0⟩)
      (link := ⟨false,1,false,1⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) leaf
  have lWitness := direct_quartic_marked_rank (K := K) (s := 10) (m := 23)
    (a := 1253) (c := 14) (b := 12335) (R := 253257)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (quartic_product_prefix_of_achieves (by decide) (by decide) (by decide) prevLeft)
    (by decide) (by decide) (by decide)
  have left := quartic_direct_signed_single (K := K) (s := 10) (m := 23)
    (a := 13588) (b := 1323) (α := 12335) (β := 1309) (r := 314932)
    (by decide) (-10) 0 directLeftTail14921.state
    ⟨316251,[(1253,201),(12335,5),(14,51),(1,690)],1309,-10⟩
    (by decide) rfl (by decide +kernel) (by decide) lWitness leftTail
  have rWitness := quartic_marked_nonradial (K := K) (s := 10) (m := 32)
    (t := 1323) (b := 8795) (r := 255339) (R := 267753) (P := 201)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (quartic_product_prefix_of_achieves (by decide) (by decide) (by decide) prevRight)
    (by decide) (by decide) (by decide) (by decide)
  have right := quartic_marked_signed_single (K := K) (s := 10) (m := 32)
    (a := 1323) (b := 13588) (α := 2) (β := 4793) (r := 311428)
    (by decide) (-30) 0 localState14921
    ⟨316251,[(1321,201),(2,51),(8795,5),(1,1830)],4793,-30⟩
    (by decide) rfl (by decide +kernel) (by decide) rWitness tail
  exact RootStep.sound_correlated (key := ⟨5,51,14921⟩)
    (step := ⟨false,13588,1333,[⟨.multi 10, 1⟩],-10,-30⟩) (by decide +kernel) left right

/-- Checked independent quartic predecessor from the historical `SpecialRecords.json` and `CubicPlans.json`. -/

private def directPlans731 : Array PlanLiteral := #[
  { sourceId := 0, spec := ⟨34, 52, 5, 130, []⟩, rule := .prefix, base := .absorb, H := 34, t := 52, used := 5048, extension := [[4, 130, 5568, 94, 134]] },
  { sourceId := 0, spec := ⟨35, 52, 5, 263, []⟩, rule := .peel, x := 133, child := some 0, quotient := 34, leftRank := 5701, rightRank := 560 },
  { sourceId := 0, spec := ⟨36, 52, 5, 407, []⟩, rule := .peel, x := 144, child := some 1, quotient := 35, leftRank := 6405, rightRank := 593 },
  { sourceId := 0, spec := ⟨34, 47, 11, 224, []⟩, rule := .prefix, base := .absorb, H := 34, t := 47, used := 4770, extension := [[4, 224, 5666, 94, 36]] },
  { sourceId := 0, spec := ⟨35, 47, 11, 360, []⟩, rule := .peel, x := 136, child := some 3, quotient := 34, leftRank := 5802, rightRank := 560 },
  { sourceId := 0, spec := ⟨33, 19, 84, 212, []⟩, rule := .prefix, base := .seed, H := 33, t := 19, used := 4333, extension := [[4, 212, 5181, 91, 2]], seed := some 16 },
  { sourceId := 0, spec := ⟨34, 19, 84, 341, []⟩, rule := .peel, x := 129, child := some 5, quotient := 33, leftRank := 5310, rightRank := 528 },
  { sourceId := 0, spec := ⟨32, 41, 12, 180, []⟩, rule := .prefix, base := .absorb, H := 32, t := 41, used := 3968, extension := [[4, 180, 4688, 88, 8]] },
  { sourceId := 0, spec := ⟨33, 41, 12, 300, []⟩, rule := .peel, x := 120, child := some 7, quotient := 32, leftRank := 4808, rightRank := 495 },
  { sourceId := 0, spec := ⟨31, 39, 10, 149, []⟩, rule := .prefix, base := .absorb, H := 31, t := 39, used := 3605, extension := [[4, 149, 4201, 85, 39]] },
  { sourceId := 0, spec := ⟨32, 39, 10, 261, []⟩, rule := .peel, x := 112, child := some 9, quotient := 31, leftRank := 4313, rightRank := 463 },
  { sourceId := 0, spec := ⟨30, 16, 69, 139, []⟩, rule := .prefix, base := .seed, H := 30, t := 16, used := 3244, extension := [[4, 139, 3800, 82, 14]], seed := some 16 },
  { sourceId := 0, spec := ⟨31, 16, 69, 245, []⟩, rule := .peel, x := 106, child := some 11, quotient := 30, leftRank := 3906, rightRank := 435 },
  { sourceId := 0, spec := ⟨29, 29, 24, 118, []⟩, rule := .prefix, base := .seed, H := 29, t := 29, used := 2939, extension := [[4, 118, 3411, 79, 6]], seed := some 15 },
  { sourceId := 0, spec := ⟨30, 29, 24, 216, []⟩, rule := .peel, x := 98, child := some 13, quotient := 29, leftRank := 3509, rightRank := 405 },
  { sourceId := 0, spec := ⟨27, 21, 40, 22, []⟩, rule := .prefix, base := .seed, H := 27, t := 21, used := 2533, extension := [[4, 22, 2621, 73, 85]], seed := some 14 },
  { sourceId := 0, spec := ⟨28, 21, 40, 104, []⟩, rule := .peel, x := 82, child := some 15, quotient := 27, leftRank := 2703, rightRank := 349 },
  { sourceId := 0, spec := ⟨29, 21, 40, 195, []⟩, rule := .peel, x := 91, child := some 16, quotient := 28, leftRank := 3143, rightRank := 376 },
  { sourceId := 0, spec := ⟨26, 20, 36, 14, []⟩, rule := .prefix, base := .seed, H := 26, t := 20, used := 2264, extension := [[4, 14, 2320, 70, 70]], seed := some 12 },
  { sourceId := 0, spec := ⟨27, 20, 36, 90, []⟩, rule := .peel, x := 76, child := some 18, quotient := 26, leftRank := 2396, rightRank := 324 },
  { sourceId := 0, spec := ⟨28, 20, 36, 175, []⟩, rule := .peel, x := 85, child := some 19, quotient := 27, leftRank := 2805, rightRank := 351 },
  { sourceId := 0, spec := ⟨25, 25, 15, 2, []⟩, rule := .prefix, base := .seed, H := 25, t := 25, used := 2020, extension := [[4, 2, 2028, 67, 71]], seed := some 11 },
  { sourceId := 0, spec := ⟨26, 25, 15, 72, []⟩, rule := .peel, x := 70, child := some 21, quotient := 25, leftRank := 2098, rightRank := 300 },
  { sourceId := 0, spec := ⟨27, 25, 15, 150, []⟩, rule := .peel, x := 78, child := some 22, quotient := 26, leftRank := 2476, rightRank := 324 },
  { sourceId := 0, spec := ⟨24, 12, 46, 2, []⟩, rule := .prefix, base := .seed, H := 24, t := 12, used := 1780, extension := [[4, 2, 1788, 64, 44]], seed := some 10 },
  { sourceId := 0, spec := ⟨25, 12, 46, 66, []⟩, rule := .peel, x := 64, child := some 24, quotient := 24, leftRank := 1852, rightRank := 274 },
  { sourceId := 0, spec := ⟨26, 12, 46, 138, []⟩, rule := .peel, x := 72, child := some 25, quotient := 25, leftRank := 2198, rightRank := 298 },
  { sourceId := 0, spec := ⟨23, 6, 57, 6, []⟩, rule := .prefix, base := .seed, H := 23, t := 6, used := 1563, extension := [[4, 6, 1587, 61, 1]], seed := some 9 },
  { sourceId := 0, spec := ⟨24, 6, 57, 65, []⟩, rule := .peel, x := 59, child := some 27, quotient := 23, leftRank := 1646, rightRank := 252 },
  { sourceId := 0, spec := ⟨25, 6, 57, 132, []⟩, rule := .peel, x := 67, child := some 28, quotient := 24, leftRank := 1965, rightRank := 276 },
  { sourceId := 0, spec := ⟨22, 20, 11, 0, []⟩, rule := .prefix, base := .seed, H := 22, t := 20, used := 1380, seed := some 8 },
  { sourceId := 0, spec := ⟨23, 20, 11, 52, []⟩, rule := .peel, x := 52, child := some 30, quotient := 22, leftRank := 1432, rightRank := 227 },
  { sourceId := 0, spec := ⟨24, 20, 11, 112, []⟩, rule := .peel, x := 60, child := some 31, quotient := 23, leftRank := 1719, rightRank := 251 },
  { sourceId := 0, spec := ⟨21, 17, 14, 0, []⟩, rule := .prefix, base := .seed, H := 21, t := 17, used := 1201, seed := some 7 },
  { sourceId := 0, spec := ⟨22, 17, 14, 40, []⟩, rule := .peel, x := 40, child := some 33, quotient := 21, leftRank := 1241, rightRank := 185 },
  { sourceId := 0, spec := ⟨23, 17, 14, 95, []⟩, rule := .peel, x := 55, child := some 34, quotient := 22, leftRank := 1481, rightRank := 230 },
  { sourceId := 0, spec := ⟨20, 19, 3, 0, []⟩, rule := .prefix, base := .seed, H := 20, t := 19, used := 1042, seed := some 6 },
  { sourceId := 0, spec := ⟨21, 19, 3, 26, []⟩, rule := .peel, x := 26, child := some 36, quotient := 20, leftRank := 1068, rightRank := 138 },
  { sourceId := 0, spec := ⟨22, 19, 3, 76, []⟩, rule := .peel, x := 50, child := some 37, quotient := 21, leftRank := 1256, rightRank := 210 },
  { sourceId := 0, spec := ⟨19, 13, 15, 0, []⟩, rule := .prefix, base := .seed, H := 19, t := 13, used := 892, seed := some 5 },
  { sourceId := 0, spec := ⟨20, 13, 15, 18, []⟩, rule := .peel, x := 18, child := some 39, quotient := 19, leftRank := 910, rightRank := 108 },
  { sourceId := 0, spec := ⟨21, 13, 15, 63, []⟩, rule := .peel, x := 45, child := some 40, quotient := 20, leftRank := 1063, rightRank := 189 },
  { sourceId := 0, spec := ⟨18, 12, 13, 0, []⟩, rule := .prefix, base := .seed, H := 18, t := 12, used := 760, seed := some 3 },
  { sourceId := 0, spec := ⟨19, 12, 13, 11, []⟩, rule := .peel, x := 11, child := some 42, quotient := 18, leftRank := 771, rightRank := 82 },
  { sourceId := 0, spec := ⟨20, 12, 13, 51, []⟩, rule := .peel, x := 40, child := some 43, quotient := 19, leftRank := 893, rightRank := 169 },
  { sourceId := 0, spec := ⟨18, 15, 0, 0, []⟩, rule := .prefix, base := .absorb, H := 18, t := 15, used := 690 },
  { sourceId := 0, spec := ⟨19, 15, 0, 36, []⟩, rule := .peel, x := 36, child := some 45, quotient := 18, leftRank := 726, rightRank := 153 },
  { sourceId := 0, spec := ⟨17, 11, 7, 0, []⟩, rule := .prefix, base := .seed, H := 17, t := 11, used := 578, seed := some 2 },
  { sourceId := 0, spec := ⟨18, 11, 7, 25, []⟩, rule := .peel, x := 25, child := some 47, quotient := 17, leftRank := 603, rightRank := 115 },
  { sourceId := 0, spec := ⟨16, 11, 3, 0, []⟩, rule := .prefix, base := .absorb, H := 16, t := 11, used := 482 },
  { sourceId := 0, spec := ⟨17, 11, 3, 14, []⟩, rule := .peel, x := 14, child := some 49, quotient := 16, leftRank := 496, rightRank := 78 },
  { sourceId := 0, spec := ⟨15, 1, 27, 0, []⟩, rule := .prefix, base := .seed, H := 15, t := 1, used := 388, seed := some 0 },
  { sourceId := 0, spec := ⟨16, 1, 27, 13, []⟩, rule := .peel, x := 13, child := some 51, quotient := 15, leftRank := 401, rightRank := 69 },
  { sourceId := 0, spec := ⟨14, 8, 4, 0, []⟩, rule := .prefix, base := .seed, H := 14, t := 8, used := 320, seed := some 1 },
  { sourceId := 0, spec := ⟨15, 8, 4, 5, []⟩, rule := .peel, x := 5, child := some 53, quotient := 14, leftRank := 325, rightRank := 43 },
  { sourceId := 0, spec := ⟨14, 5, 9, 0, []⟩, rule := .prefix, base := .seed, H := 14, t := 5, used := 278, seed := some 1 },
  { sourceId := 0, spec := ⟨38, 57, 27, 256, []⟩, rule := .prefix, base := .seed, H := 38, t := 57, used := 7014, extension := [[4, 256, 8038, 106, 80]], seed := some 22 },
  { sourceId := 0, spec := ⟨39, 57, 27, 424, []⟩, rule := .peel, x := 168, child := some 56, quotient := 38, leftRank := 8206, rightRank := 702 },
  { sourceId := 0, spec := ⟨40, 57, 27, 605, []⟩, rule := .peel, x := 181, child := some 57, quotient := 39, leftRank := 9089, rightRank := 741 },
  { sourceId := 0, spec := ⟨37, 62, 3, 213, []⟩, rule := .prefix, base := .absorb, H := 37, t := 62, used := 6491, extension := [[4, 213, 7343, 103, 118]] },
  { sourceId := 0, spec := ⟨38, 62, 3, 372, []⟩, rule := .peel, x := 159, child := some 59, quotient := 37, leftRank := 7502, rightRank := 666 },
  { sourceId := 0, spec := ⟨39, 62, 3, 543, []⟩, rule := .peel, x := 171, child := some 60, quotient := 38, leftRank := 8339, rightRank := 702 },
  { sourceId := 0, spec := ⟨38, 53, 20, 490, []⟩, rule := .seed, seed := some 21 },
  { sourceId := 0, spec := ⟨35, 31, 75, 163, []⟩, rule := .prefix, base := .seed, H := 35, t := 31, used := 5482, extension := [[4, 163, 6134, 97, 120]], seed := some 18 },
  { sourceId := 0, spec := ⟨36, 31, 75, 305, []⟩, rule := .peel, x := 142, child := some 63, quotient := 35, leftRank := 6276, rightRank := 594 },
  { sourceId := 0, spec := ⟨37, 31, 75, 459, []⟩, rule := .peel, x := 154, child := some 64, quotient := 36, leftRank := 7024, rightRank := 630 },
  { sourceId := 0, spec := ⟨39, 69, 0, 293, []⟩, rule := .prefix, base := .absorb, H := 39, t := 69, used := 7521, extension := [[4, 293, 8693, 109, 119]] },
  { sourceId := 0, spec := ⟨40, 69, 0, 471, []⟩, rule := .peel, x := 178, child := some 66, quotient := 39, leftRank := 8871, rightRank := 741 }]

private def directPred731 : RootLiteral where
  key := ⟨4,38,731⟩
  step := ⟨false, 662, 69, [], -10, -77⟩
  leftPath := .split ⟨4, 37, 662, 69, [], .enhanced, false, -10⟩ ⟨605, 42, -2⟩
    (.split ⟨4, 36, 605, 99, [], .cone, false, -2⟩ ⟨543, 96, 0⟩
    (.split ⟨4, 35, 543, 158, [], .cone, false, 0⟩ ⟨490, 138, 0⟩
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
    (.terminal ⟨4, 11, 5, 95, [], .cone, false, 0⟩ (.paired 86 0 9)))))))))))))))))))))))))))
  rightPath := .split ⟨38, 3, 69, 662, [], .tangent, true, -77⟩ ⟨0, 191, 0⟩
    (.terminal ⟨38, 2, 0, 260, [], .cone, true, 0⟩ .cone)
  target := 0
  links := [⟨true, 0, false, 58⟩, ⟨true, 1, false, 61⟩, ⟨true, 2, false, 62⟩, ⟨true, 3, false, 65⟩, ⟨true, 4, false, 2⟩, ⟨true, 5, false, 4⟩, ⟨true, 6, false, 6⟩, ⟨true, 7, false, 8⟩, ⟨true, 8, false, 10⟩, ⟨true, 9, false, 12⟩, ⟨true, 10, false, 14⟩, ⟨true, 11, false, 17⟩, ⟨true, 12, false, 20⟩, ⟨true, 13, false, 23⟩, ⟨true, 14, false, 26⟩, ⟨true, 15, false, 29⟩, ⟨true, 16, false, 32⟩, ⟨true, 17, false, 35⟩, ⟨true, 18, false, 38⟩, ⟨true, 19, false, 41⟩, ⟨true, 20, false, 44⟩, ⟨true, 21, false, 46⟩, ⟨true, 22, false, 48⟩, ⟨true, 23, false, 50⟩, ⟨true, 24, false, 52⟩, ⟨true, 25, false, 54⟩, ⟨true, 26, true, 55⟩, ⟨false, 0, false, 67⟩]
  quarticNodes := []

private theorem directPredChecked731 :
    (FiniteRoute.ordinary directPred731).check directPlans731 = true := by decide +kernel

private theorem finishing_rank {K : Type*} [Field K] [CharZero K]
    (compute : ExtendedComputeOK) {key : RootKey} (mem : key ∈ finishingKeys) : AchievesRoot K key := by
  rw [← finishingChunks_keys K compute] at mem
  obtain ⟨chunk,_,inChunk⟩ := List.mem_flatMap.mp mem
  exact chunk.sound _ inChunk

private def quarticPlan6654 : Array PlanLiteral :=
  #[{ sourceId := 0, spec := ⟨40,501,17,3051,[]⟩, rule := .orbitExtension, H := 34, t := 538 }]

private def quarticPlan7270 : Array PlanLiteral :=
  #[{ sourceId := 0, spec := ⟨40,497,33,2907,[]⟩, rule := .orbitExtension, H := 34, t := 538 }]

private theorem unmarked_quartic_suffix {K : Type*} [Field K] [CharZero K]
    (compute : ExtendedComputeOK) (p : MixedPath) (plans : Array PlanLiteral) (index : ℕ)
    (ok : OrdinaryArchive.annotatedCheck plans (unmarkedQuarticOverride plans) (fun _ => false)
      [⟨true,index,false,0⟩] p 0 = true) : CorrelatedAchieves K p.state :=
  OrdinaryArchive.annotated_sound plans compute.original (unmarked_quartic_override_sound compute plans)
    (fun _ h => by contradiction) ok


private def directLeftTail6654 : MixedPath :=
  .split ⟨5, 39, 5258, 1386, [], .cone, false, 0⟩ ⟨4641, 1336, 0⟩
    (.split ⟨5, 38, 4641, 1953, [], .cone, false, 0⟩ ⟨4066, 1909, 0⟩
    (.split ⟨5, 37, 4066, 2484, [], .cone, false, 0⟩ ⟨3552, 2364, 0⟩
    (.split ⟨5, 36, 3552, 2878, [], .cone, false, 0⟩ ⟨3051, 2861, 0⟩
    (.split ⟨5, 35, 3051, 3362, [], .cone, false, 0⟩ ⟨2632, 3172, 0⟩
    (.split ⟨5, 34, 2632, 3591, [], .cone, false, 0⟩ ⟨2244, 3419, 0⟩
    (.split ⟨5, 33, 2244, 3807, [], .cone, false, 0⟩ ⟨1881, 3669, 0⟩
    (.split ⟨5, 32, 1881, 4032, [], .cone, false, 0⟩ ⟨1560, 3855, 0⟩
    (.split ⟨5, 31, 1560, 4176, [], .cone, false, 0⟩ ⟨1271, 3992, 0⟩
    (.split ⟨5, 30, 1271, 4281, [], .cone, false, 0⟩ ⟨1011, 4095, 0⟩
    (.split ⟨5, 29, 1011, 4355, [], .cone, false, 0⟩ ⟨783, 4149, 0⟩
    (.split ⟨5, 28, 783, 4377, [], .cone, false, 0⟩ ⟨581, 4168, 0⟩
    (.split ⟨5, 27, 581, 4370, [], .cone, false, 0⟩ ⟨405, 4152, 0⟩
    (.split ⟨5, 26, 405, 4328, [], .cone, false, 0⟩ ⟨260, 4076, 0⟩
    (.split ⟨5, 25, 260, 4221, [], .cone, false, 0⟩ ⟨130, 3991, 0⟩
    (.split ⟨5, 24, 130, 4121, [], .cone, false, 0⟩ ⟨18, 3896, 0⟩
    (.terminal ⟨5, 23, 18, 4008, [], .cone, false, 0⟩ (.paired 3492 0 516)))))))))))))))))

private def directRightTail6654 : MixedPath :=
  .split ⟨41,3,0,3302,[⟨.multi 9, 1⟩],.cone,true,0⟩ ⟨0,301,0⟩
    (.terminal ⟨41,2,0,301,[],.cone,true,0⟩ .cone)

/-- The two checked marked quartic branches of the historical Gr(5,46) record. -/
theorem historical_quartic_root_5_41_6654 (K : Type*) [Field K] [CharZero K]
    (compute : ExtendedComputeOK) : AchievesRoot K ⟨5,41,6654⟩ := by
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have prevLeft : AchievesRoot K ⟨4,37,679⟩ := finishing_rank compute (by decide +kernel)
  have prevRight : AchievesRoot K ⟨4,38,731⟩ := FiniteRoute.sound compute directPredChecked731
  have leftTail := unmarked_quartic_suffix (K := K) compute directLeftTail6654
    quarticPlan6654 3 (by decide +kernel)
  have tail := MixedPath.sound_correlated_full_rectangular_closed (K := K) (p := directRightTail6654)
    compute.original (by decide +kernel) (by decide +kernel)
  have lWitness := direct_quartic_marked_rank (K := K) (s := 9) (m := 16)
    (a := 672) (c := 1) (b := 5258) (R := 108746)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (quartic_product_prefix_of_achieves (by decide) (by decide) (by decide) prevLeft)
    (by decide) (by decide) (by decide)
  have left := quartic_direct_signed_single (K := K) (s := 9) (m := 16)
    (a := 5930) (b := 715) (α := 5258) (β := 714) (r := 135036)
    (by decide) (-1) 0 directLeftTail6654.state
    ⟨135751,[(672,161),(5258,5),(1,41),(1,513)],714,-1⟩
    (by decide) rfl (by decide +kernel) (by decide) lWitness leftTail
  have rWitness := quartic_marked_nonradial (K := K) (s := 9) (m := 24)
    (t := 715) (b := 3343) (r := 109395) (R := 116420) (P := 161)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (quartic_product_prefix_of_achieves (by decide) (by decide) (by decide) prevRight)
    (by decide) (by decide) (by decide) (by decide)
  have right := quartic_marked_signed_single (K := K) (s := 9) (m := 24)
    (a := 715) (b := 5930) (α := 0) (β := 2587) (r := 133135)
    (by decide) (-29) 0 directRightTail6654.state
    ⟨135751,[(715,161),(0,41),(3343,5),(1,1305)],2587,-29⟩
    (by decide) rfl (by decide +kernel) (by decide) rWitness tail
  exact RootStep.sound_correlated (key := ⟨5,41,6654⟩)
    (step := ⟨false,5930,724,[⟨.multi 9, 1⟩],-1,-29⟩) (by decide +kernel) left right


private def directLeftTail7270 : MixedPath :=
  .split ⟨5, 40, 5781, 1458, [], .cone, false, 0⟩ ⟨5108, 1448, 0⟩
    (.split ⟨5, 39, 5108, 2121, [], .cone, false, 0⟩ ⟨4485, 2094, 0⟩
    (.split ⟨5, 38, 4485, 2717, [], .cone, false, 0⟩ ⟨3914, 2657, 0⟩
    (.split ⟨5, 37, 3914, 3228, [], .cone, false, 0⟩ ⟨3404, 3092, 0⟩
    (.split ⟨5, 36, 3404, 3602, [], .cone, false, 0⟩ ⟨2907, 3569, 0⟩
    (.split ⟨5, 35, 2907, 4066, [], .cone, false, 0⟩ ⟨2492, 3860, 0⟩
    (.split ⟨5, 34, 2492, 4275, [], .cone, false, 0⟩ ⟨2091, 4153, 0⟩
    (.split ⟨5, 33, 2091, 4554, [], .cone, false, 0⟩ ⟨1749, 4334, 0⟩
    (.split ⟨5, 32, 1749, 4676, [], .cone, false, 0⟩ ⟨1424, 4514, 0⟩
    (.split ⟨5, 31, 1424, 4839, [], .cone, false, 0⟩ ⟨1147, 4608, 0⟩
    (.split ⟨5, 30, 1147, 4885, [], .cone, false, 0⟩ ⟨891, 4683, 0⟩
    (.split ⟨5, 29, 891, 4939, [], .cone, false, 0⟩ ⟨667, 4717, 0⟩
    (.split ⟨5, 28, 667, 4941, [], .cone, false, 0⟩ ⟨462, 4743, 0⟩
    (.split ⟨5, 27, 462, 4948, [], .cone, false, 0⟩ ⟨297, 4687, 0⟩
    (.split ⟨5, 26, 297, 4852, [], .cone, false, 0⟩ ⟨143, 4634, 0⟩
    (.split ⟨5, 25, 143, 4788, [], .cone, false, 0⟩ ⟨30, 4492, 0⟩
    (.terminal ⟨5, 24, 30, 4605, [], .cone, false, 0⟩ (.paired 4065 0 540)))))))))))))))))


private def localState7270 : MixedState := ⟨42,3,2,3477,[⟨.multi 7,1⟩],.cone,true,0⟩
private def localLeaf7270 : MixedPath := .terminal ⟨42,2,1,287,[],.cone,true,0⟩ .square
private def localPlans7270 : Array PlanLiteral := #[
  { sourceId := 12671, spec := ⟨43,1,1,2892,[⟨.localCube,28,1,16,[7,84,2,12]⟩]⟩,
    rule := .orbitExtension, H := 43, t := 1, extension := [[0,0,1],[1,1],[2,2892]] },
  { sourceId := 12672, spec := ⟨44,1,1,3191,[⟨.localCube,28,1,16,[7,84,2,12]⟩]⟩,
    rule := .peel, x := 299, leftRank := 12057, rightRank := 901, child := some 0 }
]

/-- The two checked marked quartic branches of the historical Gr(5,47) record. -/
theorem historical_quartic_root_5_42_7270 (K : Type*) [Field K] [CharZero K]
    (compute : ExtendedComputeOK) : AchievesRoot K ⟨5,42,7270⟩ := by
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have prevLeft : AchievesRoot K ⟨4,39,786⟩ := finishing_rank compute (by decide +kernel)
  have prevRight : AchievesRoot K ⟨4,39,786⟩ := finishing_rank compute (by decide +kernel)
  have leftTail := unmarked_quartic_suffix (K := K) compute directLeftTail7270
    quarticPlan7270 4 (by decide +kernel)
  have leaf := MixedPath.sound_correlated_full_rectangular_closed (K := K) (p := localLeaf7270)
    compute.original (by decide +kernel) (by decide +kernel)
  have tail : CorrelatedAchieves K localState7270 :=
    supported_local_override_sound compute.original localPlans7270 (step := ⟨1,286,0⟩)
      (right := ⟨13244,[(1,124),(1,42),(3191,4),(1,28)],286,0⟩)
      (link := ⟨false,1,false,1⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) leaf
  have lWitness := direct_quartic_marked_rank (K := K) (s := 7) (m := 23)
    (a := 715) (c := 24) (b := 5781) (R := 119361)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (quartic_product_prefix_of_achieves (by decide) (by decide) (by decide) prevLeft)
    (by decide) (by decide) (by decide)
  have left := quartic_direct_signed_single (K := K) (s := 7) (m := 23)
    (a := 6496) (b := 767) (α := 5781) (β := 743) (r := 148266)
    (by decide) (14) 0 directLeftTail7270.state
    ⟨148995,[(715,165),(5781,5),(24,42),(1,378)],743,14⟩
    (by decide) rfl (by decide +kernel) (by decide) lWitness leftTail
  have rWitness := quartic_marked_nonradial (K := K) (s := 7) (m := 29)
    (t := 767) (b := 3784) (r := 120419) (R := 127626) (P := 165)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (quartic_product_prefix_of_achieves (by decide) (by decide) (by decide) prevRight)
    (by decide) (by decide) (by decide) (by decide)
  have right := quartic_marked_signed_single (K := K) (s := 7) (m := 29)
    (a := 767) (b := 6496) (α := 2) (β := 2712) (r := 146300)
    (by decide) (17) 0 localState7270
    ⟨148995,[(765,165),(2,42),(3784,5),(1,1071)],2712,17⟩
    (by decide) rfl (by decide +kernel) (by decide) rWitness tail
  exact RootStep.sound_correlated (key := ⟨5,42,7270⟩)
    (step := ⟨false,6496,774,[⟨.multi 7, 1⟩],14,17⟩) (by decide +kernel) left right



end
end BDD.GeneralDegree.CubicAlternative
