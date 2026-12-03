module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.PacketData.Types
import Mathlib.Tactic

namespace BDD.GeneralDegree.CubicAlternative.PacketData.Floor57
@[expose] public section
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def floorPlans : Array PlanLiteral := #[
  { sourceId := 9050, spec := ⟨54, 125, 0, 1247, []⟩, rule := .prefix, base := .absorb, H := 54, t := 125, used := 19250, extension := [[4, 1247, 24238, 154, 104]] },
  { sourceId := 9051, spec := ⟨55, 125, 0, 1599, []⟩, rule := .peel, removed := 0, x := 352, quotient := 54, leftRank := 24590, rightRank := 1431, allocation := [], child := some 0 },
  { sourceId := 9052, spec := ⟨53, 120, 3, 1141, []⟩, rule := .prefix, base := .absorb, H := 53, t := 120, used := 18273, extension := [[4, 1141, 22837, 151, 136]] },
  { sourceId := 9053, spec := ⟨54, 120, 3, 1479, []⟩, rule := .peel, removed := 0, x := 338, quotient := 53, leftRank := 23175, rightRank := 1377, allocation := [], child := some 2 },
  { sourceId := 9054, spec := ⟨52, 104, 37, 1050, []⟩, rule := .prefix, base := .absorb, H := 52, t := 104, used := 17242, extension := [[4, 1050, 21442, 148, 214]] },
  { sourceId := 9055, spec := ⟨53, 104, 37, 1375, []⟩, rule := .peel, removed := 0, x := 325, quotient := 52, leftRank := 21767, rightRank := 1324, allocation := [], child := some 4 },
  { sourceId := 9056, spec := ⟨51, 101, 33, 961, []⟩, rule := .prefix, base := .absorb, H := 51, t := 101, used := 16262, extension := [[4, 961, 20106, 145, 284]] },
  { sourceId := 9057, spec := ⟨52, 101, 33, 1274, []⟩, rule := .peel, removed := 0, x := 313, quotient := 51, leftRank := 20419, rightRank := 1275, allocation := [], child := some 6 },
  { sourceId := 9058, spec := ⟨51, 94, 41, 1180, []⟩, rule := .prefix, base := .absorb, H := 51, t := 94, used := 15639, extension := [[4, 1180, 20359, 145, 31]] },
  { sourceId := 9059, spec := ⟨50, 99, 14, 1081, []⟩, rule := .prefix, base := .absorb, H := 50, t := 99, used := 14730, extension := [[4, 1081, 19054, 142, 120]] },
  { sourceId := 9060, spec := ⟨49, 69, 90, 1012, []⟩, rule := .prefix, base := .seed, seed := some 29, H := 49, t := 69, used := 13821, extension := [[4, 1012, 17869, 139, 138]] },
  { sourceId := 9061, spec := ⟨48, 82, 40, 930, []⟩, rule := .prefix, base := .absorb, H := 48, t := 82, used := 12992, extension := [[4, 930, 16712, 136, 176]] },
  { sourceId := 9062, spec := ⟨47, 61, 90, 869, []⟩, rule := .prefix, base := .seed, seed := some 28, H := 47, t := 61, used := 12163, extension := [[4, 869, 15639, 133, 177]] },
  { sourceId := 9063, spec := ⟨46, 52, 105, 817, []⟩, rule := .prefix, base := .seed, seed := some 28, H := 46, t := 52, used := 11380, extension := [[4, 817, 14648, 130, 142]] },
  { sourceId := 9064, spec := ⟨45, 82, 6, 735, []⟩, rule := .prefix, base := .absorb, H := 45, t := 82, used := 10672, extension := [[4, 735, 13612, 127, 197]] },
  { sourceId := 9065, spec := ⟨44, 79, 4, 656, []⟩, rule := .prefix, base := .absorb, H := 44, t := 79, used := 9964, extension := [[4, 656, 12588, 124, 284]] },
  { sourceId := 9066, spec := ⟨43, 46, 90, 610, []⟩, rule := .prefix, base := .seed, seed := some 24, H := 43, t := 46, used := 9256, extension := [[4, 610, 11696, 121, 282]] },
  { sourceId := 9067, spec := ⟨42, 64, 27, 546, []⟩, rule := .prefix, base := .absorb, H := 42, t := 64, used := 8632, extension := [[4, 546, 10816, 118, 310]] },
  { sourceId := 9068, spec := ⟨41, 52, 52, 494, []⟩, rule := .prefix, base := .seed, seed := some 20, H := 41, t := 52, used := 8008, extension := [[4, 494, 9984, 115, 331]] },
  { sourceId := 9069, spec := ⟨40, 50, 48, 444, []⟩, rule := .prefix, base := .seed, seed := some 20, H := 40, t := 50, used := 7424, extension := [[4, 444, 9200, 112, 344]] },
  { sourceId := 9070, spec := ⟨39, 57, 18, 387, []⟩, rule := .prefix, base := .absorb, H := 39, t := 57, used := 6879, extension := [[4, 387, 8427, 109, 385]] },
  { sourceId := 9071, spec := ⟨38, 37, 67, 350, []⟩, rule := .prefix, base := .seed, seed := some 18, H := 38, t := 37, used := 6334, extension := [[4, 350, 7734, 106, 384]] },
  { sourceId := 9072, spec := ⟨37, 27, 87, 323, []⟩, rule := .prefix, base := .seed, seed := some 18, H := 37, t := 27, used := 5826, extension := [[4, 323, 7118, 103, 343]] },
  { sourceId := 9073, spec := ⟨36, 48, 17, 275, []⟩, rule := .prefix, base := .absorb, H := 36, t := 48, used := 5378, extension := [[4, 275, 6478, 100, 362]] },
  { sourceId := 9074, spec := ⟨35, 43, 23, 232, []⟩, rule := .prefix, base := .absorb, H := 35, t := 43, used := 4930, extension := [[4, 232, 5858, 97, 396]] },
  { sourceId := 9075, spec := ⟨34, 46, 6, 186, []⟩, rule := .prefix, base := .absorb, H := 34, t := 46, used := 4516, extension := [[4, 186, 5260, 94, 442]] },
  { sourceId := 9076, spec := ⟨33, 36, 27, 150, []⟩, rule := .prefix, base := .seed, seed := some 17, H := 33, t := 36, used := 4113, extension := [[4, 150, 4713, 91, 470]] },
  { sourceId := 9077, spec := ⟨32, 34, 25, 116, []⟩, rule := .prefix, base := .seed, seed := some 17, H := 32, t := 34, used := 3742, extension := [[4, 116, 4206, 88, 490]] },
  { sourceId := 9078, spec := ⟨31, 39, 3, 77, []⟩, rule := .prefix, base := .absorb, H := 31, t := 39, used := 3402, extension := [[4, 77, 3710, 85, 530]] },
  { sourceId := 9079, spec := ⟨30, 32, 16, 45, []⟩, rule := .prefix, base := .absorb, H := 30, t := 32, used := 3072, extension := [[4, 45, 3252, 82, 562]] },
  { sourceId := 9080, spec := ⟨29, 32, 9, 13, []⟩, rule := .prefix, base := .absorb, H := 29, t := 32, used := 2771, extension := [[4, 13, 2823, 79, 594]] },
  { sourceId := 9081, spec := ⟨28, 13, 57, 0, []⟩, rule := .prefix, base := .seed, seed := some 13, H := 28, t := 13, used := 2470, extension := [] },
  { sourceId := 9082, spec := ⟨54, 130, 0, 1012, []⟩, rule := .prefix, base := .absorb, H := 54, t := 130, used := 20020, extension := [[4, 1012, 24068, 154, 274]] },
  { sourceId := 9083, spec := ⟨55, 130, 0, 1359, []⟩, rule := .peel, removed := 0, x := 347, quotient := 54, leftRank := 24415, rightRank := 1431, allocation := [], child := some 32 }
]

theorem floorPlans_size : floorPlans.size = 34 := by decide +kernel

def floorSeedIds : List Nat := [13, 17, 18, 20, 24, 28, 29]

def root_4_53_1854 : RootLiteral where
  key := ⟨4, 53, 1854⟩
  step := ⟨false, 1724, 130, [], (-84), (-24)⟩
  leftPath :=
    .split (⟨4, 52, 1724, 130, [], .enhanced, false, (-84)⟩) (⟨1599, 130, (0)⟩) $
    .split (⟨4, 51, 1599, 255, [], .cone, false, (0)⟩) (⟨1479, 252, (0)⟩) $
    .split (⟨4, 50, 1479, 372, [], .cone, false, (0)⟩) (⟨1375, 335, (0)⟩) $
    .split (⟨4, 49, 1375, 439, [], .cone, false, (0)⟩) (⟨1274, 406, (0)⟩) $
    .split (⟨4, 48, 1274, 507, [], .cone, false, (0)⟩) (⟨1180, 466, (0)⟩) $
    .split (⟨4, 47, 1180, 560, [], .cone, false, (0)⟩) (⟨1081, 546, (0)⟩) $
    .split (⟨4, 46, 1081, 645, [], .cone, false, (0)⟩) (⟨1012, 555, (0)⟩) $
    .split (⟨4, 45, 1012, 624, [], .cone, false, (0)⟩) (⟨930, 584, (0)⟩) $
    .split (⟨4, 44, 930, 666, [], .cone, false, (0)⟩) (⟨869, 576, (0)⟩) $
    .split (⟨4, 43, 869, 637, [], .cone, false, (0)⟩) (⟨817, 532, (0)⟩) $
    .split (⟨4, 42, 817, 584, [], .cone, false, (0)⟩) (⟨735, 578, (0)⟩) $
    .split (⟨4, 41, 735, 660, [], .cone, false, (0)⟩) (⟨656, 656, (0)⟩) $
    .split (⟨4, 40, 656, 735, [], .cone, false, (0)⟩) (⟨610, 645, (0)⟩) $
    .split (⟨4, 39, 610, 691, [], .cone, false, (0)⟩) (⟨546, 664, (0)⟩) $
    .split (⟨4, 38, 546, 728, [], .cone, false, (0)⟩) (⟨494, 676, (0)⟩) $
    .split (⟨4, 37, 494, 728, [], .cone, false, (0)⟩) (⟨444, 680, (0)⟩) $
    .split (⟨4, 36, 444, 730, [], .cone, false, (0)⟩) (⟨387, 712, (0)⟩) $
    .split (⟨4, 35, 387, 769, [], .cone, false, (0)⟩) (⟨350, 702, (0)⟩) $
    .split (⟨4, 34, 350, 739, [], .cone, false, (0)⟩) (⟨323, 652, (0)⟩) $
    .split (⟨4, 33, 323, 679, [], .cone, false, (0)⟩) (⟨275, 662, (0)⟩) $
    .split (⟨4, 32, 275, 710, [], .cone, false, (0)⟩) (⟨232, 687, (0)⟩) $
    .split (⟨4, 31, 232, 730, [], .cone, false, (0)⟩) (⟨186, 724, (0)⟩) $
    .split (⟨4, 30, 186, 770, [], .cone, false, (0)⟩) (⟨150, 743, (0)⟩) $
    .split (⟨4, 29, 150, 779, [], .cone, false, (0)⟩) (⟨116, 754, (0)⟩) $
    .split (⟨4, 28, 116, 788, [], .cone, false, (0)⟩) (⟨77, 785, (0)⟩) $
    .split (⟨4, 27, 77, 824, [], .cone, false, (0)⟩) (⟨45, 808, (0)⟩) $
    .split (⟨4, 26, 45, 840, [], .cone, false, (0)⟩) (⟨13, 831, (0)⟩) $
    .terminal (⟨4, 25, 13, 863, [], .cone, false, (0)⟩) (.paired 806 0 57)
  rightPath :=
    .split (⟨53, 3, 130, 1724, [], .tangent, true, (-24)⟩) (⟨0, 365, (0)⟩) $
    .terminal (⟨53, 2, 0, 495, [], .cone, true, (0)⟩) .cone
  target := 394902
  links := [⟨true, 0, false, 1⟩, ⟨true, 1, false, 3⟩, ⟨true, 2, false, 5⟩, ⟨true, 3, false, 7⟩, ⟨true, 4, false, 8⟩, ⟨true, 5, false, 9⟩, ⟨true, 6, false, 10⟩, ⟨true, 7, false, 11⟩, ⟨true, 8, false, 12⟩, ⟨true, 9, false, 13⟩, ⟨true, 10, false, 14⟩, ⟨true, 11, false, 15⟩, ⟨true, 12, false, 16⟩, ⟨true, 13, false, 17⟩, ⟨true, 14, false, 18⟩, ⟨true, 15, false, 19⟩, ⟨true, 16, false, 20⟩, ⟨true, 17, false, 21⟩, ⟨true, 18, false, 22⟩, ⟨true, 19, false, 23⟩, ⟨true, 20, false, 24⟩, ⟨true, 21, false, 25⟩, ⟨true, 22, false, 26⟩, ⟨true, 23, false, 27⟩, ⟨true, 24, false, 28⟩, ⟨true, 25, false, 29⟩, ⟨true, 26, false, 30⟩, ⟨true, 27, true, 31⟩, ⟨false, 0, false, 33⟩]
  quarticNodes := []

end
end BDD.GeneralDegree.CubicAlternative.PacketData.Floor57
