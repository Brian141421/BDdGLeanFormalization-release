module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.PacketData.Types

import Mathlib.Tactic

namespace BDD.GeneralDegree.CubicAlternative.PacketData
@[expose] public section
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

def plans001 : Array PlanLiteral := #[
  { sourceId := 9085, spec := ⟨49, 123, 6, 0, [⟨.localCube, 40, 1, 10, [4, 24, 6, 2]⟩, ⟨.tangentGroup, 139, 1, 3, [1, 0, 2, 0]⟩]⟩, rule := .commonLine, group := some 1, removed := 1, x := 0, quotient := 46, leftRank := 17090, rightRank := 468, allocation := [], child := some 127 },
  { sourceId := 9086, spec := ⟨49, 124, 6, 0, [⟨.localCube, 40, 1, 10, [4, 24, 6, 2]⟩]⟩, rule := .virtual, child := some 128 },
  { sourceId := 9087, spec := ⟨50, 124, 5, 0, [⟨.localCube, 40, 1, 10, [4, 24, 6, 2]⟩, ⟨.tangentGroup, 142, 1, 3, [1, 0, 2, 0]⟩]⟩, rule := .commonLine, group := some 1, removed := 1, x := 0, quotient := 47, leftRank := 17558, rightRank := 472, allocation := [], child := some 129 },
  { sourceId := 9088, spec := ⟨50, 125, 5, 0, [⟨.localCube, 40, 1, 10, [4, 24, 6, 2]⟩]⟩, rule := .virtual, child := some 130 },
  { sourceId := 9089, spec := ⟨51, 125, 4, 202, [⟨.localCube, 40, 1, 10, [4, 24, 6, 2]⟩, ⟨.tangentGroup, 145, 1, 3, [1, 0, 2, 0]⟩]⟩, rule := .commonLine, group := some 1, removed := 1, x := 202, quotient := 48, leftRank := 18232, rightRank := 1082, allocation := [], child := some 131 },
  { sourceId := 9090, spec := ⟨51, 126, 4, 202, [⟨.localCube, 40, 1, 10, [4, 24, 6, 2]⟩]⟩, rule := .virtual, child := some 132 },
  { sourceId := 9091, spec := ⟨52, 126, 3, 467, [⟨.localCube, 40, 1, 10, [4, 24, 6, 2]⟩, ⟨.tangentGroup, 148, 1, 3, [1, 0, 2, 0]⟩]⟩, rule := .commonLine, group := some 1, removed := 1, x := 265, quotient := 49, leftRank := 19579, rightRank := 1275, allocation := [], child := some 133 },
  { sourceId := 9092, spec := ⟨52, 127, 3, 467, [⟨.localCube, 40, 1, 10, [4, 24, 6, 2]⟩]⟩, rule := .virtual, child := some 134 },
  { sourceId := 9093, spec := ⟨53, 127, 2, 747, [⟨.localCube, 40, 1, 10, [4, 24, 6, 2]⟩, ⟨.tangentGroup, 151, 1, 3, [1, 0, 2, 0]⟩]⟩, rule := .commonLine, group := some 1, removed := 1, x := 280, quotient := 50, leftRank := 21134, rightRank := 1324, allocation := [], child := some 135 },
  { sourceId := 9094, spec := ⟨53, 128, 2, 747, [⟨.localCube, 40, 1, 10, [4, 24, 6, 2]⟩]⟩, rule := .virtual, child := some 136 },
  { sourceId := 9095, spec := ⟨54, 128, 1, 1043, [⟨.localCube, 40, 1, 10, [4, 24, 6, 2]⟩, ⟨.tangentGroup, 154, 1, 3, [1, 0, 2, 0]⟩]⟩, rule := .commonLine, group := some 1, removed := 1, x := 296, quotient := 51, leftRank := 22754, rightRank := 1376, allocation := [], child := some 137 },
  { sourceId := 9096, spec := ⟨54, 129, 1, 1043, [⟨.localCube, 40, 1, 10, [4, 24, 6, 2]⟩]⟩, rule := .virtual, child := some 138 },
  { sourceId := 9097, spec := ⟨55, 129, 0, 1356, [⟨.localCube, 40, 1, 10, [4, 24, 6, 2]⟩, ⟨.tangentGroup, 157, 1, 3, [1, 0, 2, 0]⟩]⟩, rule := .commonLine, group := some 1, removed := 1, x := 313, quotient := 52, leftRank := 24443, rightRank := 1431, allocation := [], child := some 139 },
  { sourceId := 9098, spec := ⟨55, 130, 0, 1356, [⟨.localCube, 40, 1, 10, [4, 24, 6, 2]⟩]⟩, rule := .virtual, child := some 140 },
  { sourceId := 9099, spec := ⟨48, 122, 5, 0, []⟩, rule := .prefix, base := .absorb, H := 48, t := 122, used := 16822, extension := [] },
  { sourceId := 9100, spec := ⟨49, 122, 1, 0, [⟨.tangentGroup, 532, 1, 9, [4, 24, 6, 2]⟩]⟩, rule := .commonLine, group := some 0, removed := 4, x := 0, quotient := 40, leftRank := 16822, rightRank := 715, allocation := [], child := some 142 },
  { sourceId := 9101, spec := ⟨50, 122, 1, 21, [⟨.tangentGroup, 544, 1, 9, [4, 24, 6, 2]⟩]⟩, rule := .peel, removed := 0, x := 21, quotient := 49, leftRank := 17558, rightRank := 442, allocation := [0], child := some 143 },
  { sourceId := 9102, spec := ⟨51, 122, 1, 303, [⟨.tangentGroup, 556, 1, 9, [4, 24, 6, 2]⟩]⟩, rule := .peel, removed := 0, x := 282, quotient := 50, leftRank := 18282, rightRank := 1225, allocation := [0], child := some 144 },
  { sourceId := 9103, spec := ⟨52, 122, 1, 601, [⟨.tangentGroup, 568, 1, 9, [4, 24, 6, 2]⟩]⟩, rule := .peel, removed := 0, x := 298, quotient := 51, leftRank := 19805, rightRank := 1273, allocation := [0], child := some 145 },
  { sourceId := 9104, spec := ⟨53, 122, 1, 916, [⟨.tangentGroup, 580, 1, 9, [4, 24, 6, 2]⟩]⟩, rule := .peel, removed := 0, x := 315, quotient := 52, leftRank := 21393, rightRank := 1324, allocation := [0], child := some 146 },
  { sourceId := 9105, spec := ⟨54, 122, 1, 1249, [⟨.tangentGroup, 592, 1, 9, [4, 24, 6, 2]⟩]⟩, rule := .peel, removed := 0, x := 333, quotient := 53, leftRank := 23050, rightRank := 1378, allocation := [0], child := some 147 },
  { sourceId := 9106, spec := ⟨55, 122, 1, 1599, [⟨.tangentGroup, 604, 1, 9, [4, 24, 6, 2]⟩]⟩, rule := .peel, removed := 0, x := 350, quotient := 54, leftRank := 24778, rightRank := 1429, allocation := [0], child := some 148 },
  { sourceId := 9107, spec := ⟨53, 103, 49, 1158, [⟨.radials, 204, 1, 4, [4, 24, 6, 2]⟩]⟩, rule := .frozenPrefix, base := .seed, seed := some 33, H := 53, t := 107, used := 18256, frozen := 12, Pvar := 151, margin := 85, extension := [] },
  { sourceId := 9108, spec := ⟨54, 103, 49, 1496, [⟨.radials, 208, 1, 4, [4, 24, 6, 2]⟩]⟩, rule := .peel, removed := 0, x := 338, quotient := 53, leftRank := 23226, rightRank := 1376, allocation := [], child := some 150 },
  { sourceId := 9109, spec := ⟨52, 71, 134, 1099, []⟩, rule := .prefix, base := .seed, seed := some 35, H := 52, t := 71, used := 17208, extension := [[4, 1099, 21604, 148, 52]] },
  { sourceId := 9110, spec := ⟨53, 71, 134, 1425, []⟩, rule := .peel, removed := 0, x := 326, quotient := 52, leftRank := 21930, rightRank := 1325, allocation := [], child := some 152 },
  { sourceId := 12635, spec := ⟨251, 2547, 209, 162006, [⟨.radials, 4155, 1, 15, [15, 420, 2, 28]⟩]⟩, rule := .frozenPrefix, base := .absorb, H := 251, t := 2562, used := 1953711, frozen := 45, Pvar := 745, margin := 155, extension := [] },
  { sourceId := 12636, spec := ⟨208, 1791, 30, 71545, []⟩, rule := .prefix, base := .absorb, H := 208, t := 1791, used := 1109436, extension := [[4, 71545, 1395616, 616, 80792]] },
  { sourceId := 12637, spec := ⟨198, 1607, 75, 55380, []⟩, rule := .prefix, base := .absorb, H := 198, t := 1607, used := 956402, extension := [[4, 55380, 1177922, 586, 94516]] },
  { sourceId := 12638, spec := ⟨195, 1567, 48, 50736, []⟩, rule := .prefix, base := .absorb, H := 195, t := 1567, used := 913423, extension := [[4, 50736, 1116367, 577, 98767]] },
  { sourceId := 12639, spec := ⟨192, 1512, 68, 46368, []⟩, rule := .prefix, base := .absorb, H := 192, t := 1512, used := 871736, extension := [[4, 46368, 1057208, 568, 102368]] },
  { sourceId := 12640, spec := ⟨191, 1483, 107, 44885, []⟩, rule := .prefix, base := .absorb, H := 191, t := 1483, used := 858118, extension := [[4, 44885, 1037658, 565, 103782]] },
  { sourceId := 12641, spec := ⟨190, 1501, 6, 43384, []⟩, rule := .prefix, base := .absorb, H := 190, t := 1501, used := 844690, extension := [[4, 43384, 1018226, 562, 105268]] },
  { sourceId := 12642, spec := ⟨189, 1441, 138, 41943, []⟩, rule := .prefix, base := .absorb, H := 189, t := 1441, used := 831325, extension := [[4, 41943, 999097, 559, 106640]] },
  { sourceId := 12643, spec := ⟨188, 1428, 130, 40515, []⟩, rule := .prefix, base := .absorb, H := 188, t := 1428, used := 818148, extension := [[4, 40515, 980208, 556, 107960]] },
  { sourceId := 12644, spec := ⟨186, 1418, 67, 37820, []⟩, rule := .prefix, base := .absorb, H := 186, t := 1418, used := 792228, extension := [[4, 37820, 943508, 550, 110082]] },
  { sourceId := 12645, spec := ⟨185, 1420, 15, 36400, []⟩, rule := .prefix, base := .absorb, H := 185, t := 1420, used := 779485, extension := [[4, 36400, 925085, 547, 111494]] },
  { sourceId := 12646, spec := ⟨183, 1379, 46, 33735, []⟩, rule := .prefix, base := .absorb, H := 183, t := 1379, used := 754365, extension := [[4, 33735, 889305, 541, 113803]] },
  { sourceId := 12647, spec := ⟨182, 1336, 129, 32399, []⟩, rule := .prefix, base := .absorb, H := 182, t := 1336, used := 741988, extension := [[4, 32399, 871584, 538, 115062]] },
  { sourceId := 12648, spec := ⟨181, 1338, 78, 31061, []⟩, rule := .prefix, base := .absorb, H := 181, t := 1338, used := 729792, extension := [[4, 31061, 854036, 535, 116329]] },
  { sourceId := 12649, spec := ⟨180, 1325, 72, 29736, []⟩, rule := .prefix, base := .absorb, H := 180, t := 1325, used := 717716, extension := [[4, 29736, 836660, 532, 117604]] },
  { sourceId := 12650, spec := ⟨178, 1256, 189, 27300, []⟩, rule := .prefix, base := .absorb, H := 178, t := 1256, used := 693920, extension := [[4, 27300, 803120, 526, 119478]] },
  { sourceId := 12651, spec := ⟨177, 1258, 139, 26042, []⟩, rule := .prefix, base := .absorb, H := 177, t := 1258, used := 682259, extension := [[4, 26042, 786427, 523, 120604]] },
  { sourceId := 12652, spec := ⟨175, 1219, 168, 23693, []⟩, rule := .prefix, base := .absorb, H := 175, t := 1219, used := 659287, extension := [[4, 23693, 754059, 517, 122365]] },
  { sourceId := 12653, spec := ⟨174, 1235, 77, 22458, []⟩, rule := .prefix, base := .absorb, H := 174, t := 1235, used := 648034, extension := [[4, 22458, 737866, 514, 123516]] },
  { sourceId := 12654, spec := ⟨172, 1224, 24, 20111, []⟩, rule := .prefix, base := .absorb, H := 172, t := 1224, used := 625872, extension := [[4, 20111, 706316, 508, 125500]] },
  { sourceId := 12655, spec := ⟨171, 1197, 62, 18914, []⟩, rule := .prefix, base := .absorb, H := 171, t := 1197, used := 614963, extension := [[4, 18914, 690619, 505, 126671]] },
  { sourceId := 12656, spec := ⟨169, 1103, 258, 16766, []⟩, rule := .prefix, base := .absorb, H := 169, t := 1103, used := 593483, extension := [[4, 16766, 660547, 499, 128200]] },
  { sourceId := 12657, spec := ⟨168, 1146, 88, 15620, []⟩, rule := .prefix, base := .absorb, H := 168, t := 1146, used := 583024, extension := [[4, 15620, 645504, 496, 129224]] },
  { sourceId := 12658, spec := ⟨167, 1065, 288, 14555, []⟩, rule := .prefix, base := .absorb, H := 167, t := 1065, used := 572565, extension := [[4, 14555, 630785, 493, 130091]] },
  { sourceId := 12659, spec := ⟨165, 1082, 155, 12447, []⟩, rule := .prefix, base := .absorb, H := 165, t := 1082, used := 552199, extension := [[4, 12447, 601987, 487, 131682]] },
  { sourceId := 12660, spec := ⟨164, 1016, 311, 11431, []⟩, rule := .prefix, base := .absorb, H := 164, t := 1016, used := 542126, extension := [[4, 11431, 587850, 484, 132462]] },
  { sourceId := 12661, spec := ⟨162, 1059, 102, 9381, []⟩, rule := .prefix, base := .absorb, H := 162, t := 1059, used := 522522, extension := [[4, 9381, 560046, 478, 134040]] },
  { sourceId := 12662, spec := ⟨161, 1007, 217, 8374, []⟩, rule := .prefix, base := .absorb, H := 161, t := 1007, used := 512828, extension := [[4, 8374, 546324, 475, 134891]] },
  { sourceId := 12663, spec := ⟨160, 995, 213, 7379, []⟩, rule := .prefix, base := .absorb, H := 160, t := 995, used := 503294, extension := [[4, 7379, 532810, 472, 135694]] },
  { sourceId := 12664, spec := ⟨159, 1022, 93, 6357, []⟩, rule := .prefix, base := .absorb, H := 159, t := 1022, used := 493919, extension := [[4, 6357, 519347, 469, 136605]] },
  { sourceId := 12665, spec := ⟨158, 932, 322, 5425, []⟩, rule := .prefix, base := .absorb, H := 158, t := 932, used := 484544, extension := [[4, 5425, 506244, 466, 137314]] },
  { sourceId := 12666, spec := ⟨156, 973, 122, 3570, []⟩, rule := .prefix, base := .absorb, H := 156, t := 973, used := 466368, extension := [[4, 3570, 480648, 460, 138592]] },
  { sourceId := 12667, spec := ⟨155, 948, 158, 2622, []⟩, rule := .prefix, base := .absorb, H := 155, t := 948, used := 457410, extension := [[4, 2622, 467898, 457, 139416]] },
  { sourceId := 12668, spec := ⟨154, 961, 81, 1661, []⟩, rule := .prefix, base := .absorb, H := 154, t := 961, used := 448606, extension := [[4, 1661, 455250, 454, 140292]] },
  { sourceId := 12669, spec := ⟨153, 961, 43, 700, []⟩, rule := .prefix, base := .absorb, H := 153, t := 961, used := 439904, extension := [[4, 700, 442704, 451, 141219]] },
  { sourceId := 12670, spec := ⟨251, 2628, 1, 156904, [⟨.tangentGroup, 10755, 1, 31, [15, 420, 2, 28]⟩]⟩, rule := .frozenPrefix, base := .absorb, H := 220, t := 2628, used := 1968864, frozen := 31, Pvar := 745, margin := 5410, extension := [] }
]
end
end BDD.GeneralDegree.CubicAlternative.PacketData
