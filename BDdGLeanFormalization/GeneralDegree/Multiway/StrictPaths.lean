module

public import BDdGLeanFormalization.GeneralDegree.Replay
import Mathlib.Tactic
import all Mathlib.Data.List.Sort

namespace BDD.GeneralDegree.Multiway.Pilots
@[expose] public section
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def path_4_219_114357_left : MixedPath :=
  .split (⟨219, 3, 2051, 112296, [⟨.reverseMulti 10, 1⟩], .enhanced, false, (22)⟩) (⟨1, 5907, (0)⟩) $
  .terminal (⟨219, 2, 1, 7957, [], .cone, false, (0)⟩) .square
theorem path_4_219_114357_left_checked : path_4_219_114357_left.check [] = true := by decide +kernel

def path_4_221_117472_left : MixedPath :=
  .split (⟨221, 3, 2088, 115372, [⟨.reverseMulti 12, 1⟩], .enhanced, false, (8)⟩) (⟨0, 6163, (0)⟩) $
  .terminal (⟨221, 2, 0, 8251, [], .cone, false, (0)⟩) .cone
theorem path_4_221_117472_left_checked : path_4_221_117472_left.check [] = true := by decide +kernel

def path_4_233_137357_left : MixedPath :=
  .split (⟨233, 3, 2318, 135032, [⟨.reverseMulti 7, 1⟩], .enhanced, false, (-100)⟩) (⟨0, 6847, (0)⟩) $
  .terminal (⟨233, 2, 0, 9165, [], .cone, false, (0)⟩) .cone
theorem path_4_233_137357_left_checked : path_4_233_137357_left.check [] = true := by decide +kernel

def path_4_238_146264_left : MixedPath :=
  .split (⟨238, 3, 2417, 143832, [⟨.reverseMulti 15, 1⟩], .enhanced, false, (3)⟩) (⟨0, 7143, (0)⟩) $
  .terminal (⟨238, 2, 0, 9560, [], .cone, false, (0)⟩) .cone
theorem path_4_238_146264_left_checked : path_4_238_146264_left.check [] = true := by decide +kernel

def path_4_250_169193_left : MixedPath :=
  .split (⟨250, 3, 2664, 166524, [⟨.reverseMulti 5, 1⟩], .enhanced, false, (-306)⟩) (⟨0, 7878, (0)⟩) $
  .terminal (⟨250, 2, 0, 10542, [], .cone, false, (0)⟩) .cone
theorem path_4_250_169193_left_checked : path_4_250_169193_left.check [] = true := by decide +kernel

def path_4_256_181506_left : MixedPath :=
  .split (⟨256, 3, 2792, 178701, [⟨.reverseMulti 13, 1⟩], .enhanced, false, (7)⟩) (⟨0, 8259, (0)⟩) $
  .terminal (⟨256, 2, 0, 11051, [], .cone, false, (0)⟩) .cone
theorem path_4_256_181506_left_checked : path_4_256_181506_left.check [] = true := by decide +kernel

def path_4_266_203330_left : MixedPath :=
  .split (⟨266, 3, 3012, 200306, [⟨.reverseMulti 12, 1⟩], .enhanced, false, (30)⟩) (⟨0, 8914, (0)⟩) $
  .terminal (⟨266, 2, 0, 11926, [], .cone, false, (0)⟩) .cone
theorem path_4_266_203330_left_checked : path_4_266_203330_left.check [] = true := by decide +kernel

def path_4_271_214869_left : MixedPath :=
  .split (⟨271, 3, 3125, 211732, [⟨.reverseMulti 12, 1⟩], .enhanced, false, (-34)⟩) (⟨0, 9251, (0)⟩) $
  .terminal (⟨271, 2, 0, 12376, [], .cone, false, (0)⟩) .cone
theorem path_4_271_214869_left_checked : path_4_271_214869_left.check [] = true := by decide +kernel

def path_4_272_217228_left : MixedPath :=
  .split (⟨272, 3, 3148, 214070, [⟨.reverseMulti 10, 1⟩], .enhanced, false, (-9)⟩) (⟨0, 9319, (0)⟩) $
  .terminal (⟨272, 2, 0, 12467, [], .cone, false, (0)⟩) .cone
theorem path_4_272_217228_left_checked : path_4_272_217228_left.check [] = true := by decide +kernel

def path_4_286_252089_left : MixedPath :=
  .split (⟨286, 3, 3477, 248605, [⟨.reverseMulti 7, 1⟩], .enhanced, false, (11)⟩) (⟨0, 10299, (0)⟩) $
  .terminal (⟨286, 2, 0, 13776, [], .cone, false, (0)⟩) .cone
theorem path_4_286_252089_left_checked : path_4_286_252089_left.check [] = true := by decide +kernel

def path_4_288_257354_left : MixedPath :=
  .split (⟨288, 3, 3525, 253818, [⟨.reverseMulti 11, 1⟩], .enhanced, false, (-124)⟩) (⟨1, 10252, (0)⟩) $
  .terminal (⟨288, 2, 1, 13776, [], .cone, false, (0)⟩) .square
theorem path_4_288_257354_left_checked : path_4_288_257354_left.check [] = true := by decide +kernel

def path_4_294_273589_left : MixedPath :=
  .split (⟨294, 3, 3672, 269906, [⟨.reverseMulti 11, 1⟩], .enhanced, false, (-76)⟩) (⟨1, 10686, (0)⟩) $
  .terminal (⟨294, 2, 1, 14357, [], .cone, false, (0)⟩) .square
theorem path_4_294_273589_left_checked : path_4_294_273589_left.check [] = true := by decide +kernel

def path_4_306_308079_left : MixedPath :=
  .split (⟨306, 3, 3975, 304093, [⟨.reverseMulti 11, 1⟩], .enhanced, false, (27)⟩) (⟨1, 11581, (0)⟩) $
  .terminal (⟨306, 2, 1, 15555, [], .cone, false, (0)⟩) .square
theorem path_4_306_308079_left_checked : path_4_306_308079_left.check [] = true := by decide +kernel

def path_4_318_345352_left : MixedPath :=
  .split (⟨318, 3, 4290, 341055, [⟨.reverseMulti 7, 1⟩], .enhanced, false, (2)⟩) (⟨1, 12512, (0)⟩) $
  .terminal (⟨318, 2, 1, 16801, [], .cone, false, (0)⟩) .square
theorem path_4_318_345352_left_checked : path_4_318_345352_left.check [] = true := by decide +kernel

def path_4_374_559267_left : MixedPath :=
  .split (⟨374, 3, 5918, 553340, [⟨.reverseMulti 9, 1⟩], .enhanced, false, (-46)⟩) (⟨0, 17582, (0)⟩) $
  .terminal (⟨374, 2, 0, 23500, [], .cone, false, (0)⟩) .cone
theorem path_4_374_559267_left_checked : path_4_374_559267_left.check [] = true := by decide +kernel

def path_4_381_590981_left : MixedPath :=
  .split (⟨4, 380, 584840, 6137, [⟨.multi 4, 1⟩], .enhanced, false, (9)⟩) (⟨579025, 5264, (0)⟩) $
  .terminal (⟨4, 379, 579025, 11079, [], .cone, false, (0)⟩) .funnel4
theorem path_4_381_590981_left_checked : path_4_381_590981_left.check [] = true := by decide +kernel

def path_4_382_595607_left : MixedPath :=
  .split (⟨4, 381, 589434, 6169, [⟨.multi 4, 1⟩], .enhanced, false, (0)⟩) (⟨583311, 6122, (0)⟩) $
  .terminal (⟨4, 380, 583311, 12245, [], .cone, false, (0)⟩) .funnel4
theorem path_4_382_595607_left_checked : path_4_382_595607_left.check [] = true := by decide +kernel

def path_4_392_643201_left : MixedPath :=
  .split (⟨4, 391, 636704, 6493, [⟨.multi 4, 1⟩], .enhanced, false, (-362)⟩) (⟨630292, 6342, (0)⟩) $
  .terminal (⟨4, 390, 630292, 12754, [], .cone, false, (0)⟩) .funnel4
theorem path_4_392_643201_left_checked : path_4_392_643201_left.check [] = true := by decide +kernel

def path_4_403_698411_left : MixedPath :=
  .split (⟨4, 402, 691547, 6861, [⟨.multi 3, 1⟩], .enhanced, false, (-388)⟩) (⟨684807, 6595, (0)⟩) $
  .terminal (⟨4, 401, 684807, 13335, [], .cone, false, (0)⟩) .funnel4
theorem path_4_403_698411_left_checked : path_4_403_698411_left.check [] = true := by decide +kernel

def path_4_413_751266_left : MixedPath :=
  .split (⟨413, 3, 7206, 744044, [⟨.reverseMulti 16, 1⟩], .enhanced, false, (0)⟩) (⟨0, 21429, (0)⟩) $
  .terminal (⟨413, 2, 0, 28635, [], .cone, false, (0)⟩) .cone
theorem path_4_413_751266_left_checked : path_4_413_751266_left.check [] = true := by decide +kernel

def path_5_46_10169_left : MixedPath :=
  .split (⟨5, 45, 9172, 994, [⟨.multi 3, 1⟩], .enhanced, false, (-14)⟩) (⟨8244, 960, (0)⟩) $
  .split (⟨5, 44, 8244, 1888, [], .cone, false, (0)⟩) (⟨7370, 1862, (0)⟩) $
  .split (⟨5, 43, 7370, 2736, [], .cone, false, (0)⟩) (⟨6579, 2599, (0)⟩) $
  .split (⟨5, 42, 6579, 3390, [], .cone, false, (0)⟩) (⟨5817, 3344, (0)⟩) $
  .split (⟨5, 41, 5817, 4106, [], .cone, false, (0)⟩) (⟨5125, 3982, (0)⟩) $
  .split (⟨5, 40, 5125, 4674, [], .cone, false, (0)⟩) (⟨4458, 4639, (0)⟩) $
  .split (⟨5, 39, 4458, 5306, [], .cone, false, (0)⟩) (⟨3861, 5176, (0)⟩) $
  .split (⟨5, 38, 3861, 5773, [], .cone, false, (0)⟩) (⟨3287, 5723, (0)⟩) $
  .split (⟨5, 37, 3287, 6297, [], .cone, false, (0)⟩) (⟨2775, 6167, (0)⟩) $
  .split (⟨5, 36, 2775, 6679, [], .cone, false, (0)⟩) (⟨2295, 6578, (0)⟩) $
  .split (⟨5, 35, 2295, 7058, [], .cone, false, (0)⟩) (⟨1862, 6920, (0)⟩) $
  .split (⟨5, 34, 1862, 7353, [], .cone, false, (0)⟩) (⟨1462, 7225, (0)⟩) $
  .split (⟨5, 33, 1462, 7625, [], .cone, false, (0)⟩) (⟨1122, 7395, (0)⟩) $
  .split (⟨5, 32, 1122, 7735, [], .cone, false, (0)⟩) (⟨800, 7559, (0)⟩) $
  .split (⟨5, 31, 800, 7881, [], .cone, false, (0)⟩) (⟨527, 7632, (0)⟩) $
  .split (⟨5, 30, 527, 7905, [], .cone, false, (0)⟩) (⟨276, 7681, (0)⟩) $
  .split (⟨5, 29, 276, 7932, [], .cone, false, (0)⟩) (⟨58, 7684, (0)⟩) $
  .terminal (⟨5, 28, 58, 7902, [], .cone, false, (0)⟩) (.paired 7134 0 768)
theorem path_5_46_10169_left_checked : path_5_46_10169_left.check [] = true := by decide +kernel

def path_5_47_11012_left : MixedPath :=
  .split (⟨5, 46, 9953, 1055, [⟨.multi 4, 1⟩], .enhanced, false, (-120)⟩) (⟨8970, 1007, (0)⟩) $
  .split (⟨5, 45, 8970, 1990, [], .cone, false, (0)⟩) (⟨8064, 1866, (0)⟩) $
  .split (⟨5, 44, 8064, 2772, [], .cone, false, (0)⟩) (⟨7194, 2730, (0)⟩) $
  .split (⟨5, 43, 7194, 3600, [], .cone, false, (0)⟩) (⟨6407, 3447, (0)⟩) $
  .split (⟨5, 42, 6407, 4234, [], .cone, false, (0)⟩) (⟨5649, 4172, (0)⟩) $
  .split (⟨5, 41, 5649, 4930, [], .cone, false, (0)⟩) (⟨4961, 4790, (0)⟩) $
  .split (⟨5, 40, 4961, 5478, [], .cone, false, (0)⟩) (⟨4288, 5466, (0)⟩) $
  .split (⟨5, 39, 4288, 6139, [], .cone, false, (0)⟩) (⟨3666, 6106, (0)⟩) $
  .split (⟨5, 38, 3666, 6728, [], .cone, false, (0)⟩) (⟨3097, 6658, (0)⟩) $
  .split (⟨5, 37, 3097, 7227, [], .cone, false, (0)⟩) (⟨2590, 7077, (0)⟩) $
  .split (⟨5, 36, 2590, 7584, [], .cone, false, (0)⟩) (⟨2106, 7498, (0)⟩) $
  .split (⟨5, 35, 2106, 7982, [], .cone, false, (0)⟩) (⟨1687, 7789, (0)⟩) $
  .split (⟨5, 34, 1687, 8208, [], .cone, false, (0)⟩) (⟨1292, 8060, (0)⟩) $
  .split (⟨5, 33, 1292, 8455, [], .cone, false, (0)⟩) (⟨957, 8205, (0)⟩) $
  .split (⟨5, 32, 957, 8540, [], .cone, false, (0)⟩) (⟨632, 8375, (0)⟩) $
  .split (⟨5, 31, 632, 8700, [], .cone, false, (0)⟩) (⟨341, 8520, (0)⟩) $
  .split (⟨5, 30, 341, 8811, [], .cone, false, (0)⟩) (⟨81, 8621, (0)⟩) $
  .terminal (⟨5, 29, 81, 8881, [], .cone, false, (0)⟩) (.paired 8103 0 778)
theorem path_5_47_11012_left_checked : path_5_47_11012_left.check [] = true := by decide +kernel

def path_5_52_16043_left : MixedPath :=
  .split (⟨5, 51, 14635, 1403, [⟨.multi 5, 1⟩], .enhanced, false, (0)⟩) (⟨13311, 1376, (0)⟩) $
  .split (⟨5, 50, 13311, 2700, [], .cone, false, (0)⟩) (⟨12060, 2664, (0)⟩) $
  .split (⟨5, 49, 12060, 3915, [], .cone, false, (0)⟩) (⟨10878, 3881, (0)⟩) $
  .split (⟨5, 48, 10878, 5063, [], .cone, false, (0)⟩) (⟨9756, 5056, (0)⟩) $
  .split (⟨5, 47, 9756, 6178, [], .cone, false, (0)⟩) (⟨8742, 6000, (0)⟩) $
  .split (⟨5, 46, 8742, 7014, [], .cone, false, (0)⟩) (⟨7751, 6988, (0)⟩) $
  .split (⟨5, 45, 7751, 7979, [], .cone, false, (0)⟩) (⟨6849, 7837, (0)⟩) $
  .split (⟨5, 44, 6849, 8739, [], .cone, false, (0)⟩) (⟨5973, 8718, (0)⟩) $
  .split (⟨5, 43, 5973, 9594, [], .cone, false, (0)⟩) (⟨5160, 9540, (0)⟩) $
  .split (⟨5, 42, 5160, 10353, [], .cone, false, (0)⟩) (⟨4389, 10339, (0)⟩) $
  .split (⟨5, 41, 4389, 11110, [], .cone, false, (0)⟩) (⟨3690, 11010, (0)⟩) $
  .split (⟨5, 40, 3690, 11709, [], .cone, false, (0)⟩) (⟨3018, 11690, (0)⟩) $
  .split (⟨5, 39, 3018, 12362, [], .cone, false, (0)⟩) (⟨2418, 12240, (0)⟩) $
  .split (⟨5, 38, 2418, 12840, [], .cone, false, (0)⟩) (⟨1843, 12790, (0)⟩) $
  .split (⟨5, 37, 1843, 13365, [], .cone, false, (0)⟩) (⟨1332, 13227, (0)⟩) $
  .split (⟨5, 36, 1332, 13738, [], .cone, false, (0)⟩) (⟨846, 13656, (0)⟩) $
  .split (⟨5, 35, 846, 14142, [], .cone, false, (0)⟩) (⟨427, 13945, (0)⟩) $
  .split (⟨5, 34, 427, 14364, [], .cone, false, (0)⟩) (⟨34, 14204, (0)⟩) $
  .terminal (⟨5, 33, 34, 14597, [], .cone, false, (0)⟩) (.paired 13175 0 1422)
theorem path_5_52_16043_left_checked : path_5_52_16043_left.check [] = true := by decide +kernel

def path_5_54_18474_left : MixedPath :=
  .split (⟨5, 53, 16908, 1562, [⟨.multi 4, 1⟩], .enhanced, false, (0)⟩) (⟨15476, 1358, (0)⟩) $
  .split (⟨5, 52, 15476, 2790, [], .cone, false, (0)⟩) (⟨14079, 2749, (0)⟩) $
  .split (⟨5, 51, 14079, 4146, [], .cone, false, (0)⟩) (⟨12750, 4132, (0)⟩) $
  .split (⟨5, 50, 12750, 5461, [], .cone, false, (0)⟩) (⟨11510, 5381, (0)⟩) $
  .split (⟨5, 49, 11510, 6621, [], .cone, false, (0)⟩) (⟨10339, 6543, (0)⟩) $
  .split (⟨5, 48, 10339, 7714, [], .cone, false, (0)⟩) (⟨9216, 7710, (0)⟩) $
  .split (⟨5, 47, 9216, 8833, [], .cone, false, (0)⟩) (⟨8178, 8748, (0)⟩) $
  .split (⟨5, 46, 8178, 9786, [], .cone, false, (0)⟩) (⟨7199, 9712, (0)⟩) $
  .split (⟨5, 45, 7199, 10691, [], .cone, false, (0)⟩) (⟨6264, 10677, (0)⟩) $
  .split (⟨5, 44, 6264, 11612, [], .cone, false, (0)⟩) (⟨5390, 11582, (0)⟩) $
  .split (⟨5, 43, 5390, 12456, [], .cone, false, (0)⟩) (⟨4601, 12307, (0)⟩) $
  .split (⟨5, 42, 4601, 13096, [], .cone, false, (0)⟩) (⟨3843, 13030, (0)⟩) $
  .split (⟨5, 41, 3843, 13788, [], .cone, false, (0)⟩) (⟨3157, 13636, (0)⟩) $
  .split (⟨5, 40, 3157, 14322, [], .cone, false, (0)⟩) (⟨2488, 14290, (0)⟩) $
  .split (⟨5, 39, 2488, 14959, [], .cone, false, (0)⟩) (⟨1872, 14898, (0)⟩) $
  .split (⟨5, 38, 1872, 15514, [], .cone, false, (0)⟩) (⟨1311, 15408, (0)⟩) $
  .split (⟨5, 37, 1311, 15969, [], .cone, false, (0)⟩) (⟨814, 15775, (0)⟩) $
  .split (⟨5, 36, 814, 16272, [], .cone, false, (0)⟩) (⟨333, 16169, (0)⟩) $
  .terminal (⟨5, 35, 333, 16650, [], .cone, false, (0)⟩) (.paired 16117 7 519)
theorem path_5_54_18474_left_checked : path_5_54_18474_left.check [] = true := by decide +kernel

def path_5_57_22626_left : MixedPath :=
  .split (⟨5, 56, 20801, 1819, [⟨.multi 6, 1⟩], .enhanced, false, (19)⟩) (⟨19068, 1816, (0)⟩) $
  .split (⟨5, 55, 19068, 3549, [], .cone, false, (0)⟩) (⟨17446, 3442, (0)⟩) $
  .split (⟨5, 54, 17446, 5064, [], .cone, false, (0)⟩) (⟨15903, 4974, (0)⟩) $
  .split (⟨5, 53, 15903, 6517, [], .cone, false, (0)⟩) (⟨14469, 6315, (0)⟩) $
  .split (⟨5, 52, 14469, 7749, [], .cone, false, (0)⟩) (⟨13065, 7734, (0)⟩) $
  .split (⟨5, 51, 13065, 9138, [], .cone, false, (0)⟩) (⟨11781, 8946, (0)⟩) $
  .split (⟨5, 50, 11781, 10230, [], .cone, false, (0)⟩) (⟨10535, 10172, (0)⟩) $
  .split (⟨5, 49, 10535, 11418, [], .cone, false, (0)⟩) (⟨9359, 11358, (0)⟩) $
  .split (⟨5, 48, 9359, 12534, [], .cone, false, (0)⟩) (⟨8244, 12497, (0)⟩) $
  .split (⟨5, 47, 8244, 13612, [], .cone, false, (0)⟩) (⟨7191, 13584, (0)⟩) $
  .split (⟨5, 46, 7191, 14637, [], .cone, false, (0)⟩) (⟨6210, 14569, (0)⟩) $
  .split (⟨5, 45, 6210, 15550, [], .cone, false, (0)⟩) (⟨5274, 15538, (0)⟩) $
  .split (⟨5, 44, 5274, 16474, [], .cone, false, (0)⟩) (⟨4400, 16442, (0)⟩) $
  .split (⟨5, 43, 4400, 17316, [], .cone, false, (0)⟩) (⟨3612, 17161, (0)⟩) $
  .split (⟨5, 42, 3612, 17949, [], .cone, false, (0)⟩) (⟨2856, 17873, (0)⟩) $
  .split (⟨5, 41, 2856, 18629, [], .cone, false, (0)⟩) (⟨2132, 18623, (0)⟩) $
  .split (⟨5, 40, 2132, 19347, [], .cone, false, (0)⟩) (⟨1458, 19332, (0)⟩) $
  .split (⟨5, 39, 1458, 20006, [], .cone, false, (0)⟩) (⟨858, 19880, (0)⟩) $
  .split (⟨5, 38, 858, 20480, [], .cone, false, (0)⟩) (⟨285, 20418, (0)⟩) $
  .terminal (⟨5, 37, 285, 20991, [], .cone, false, (0)⟩) (.paired 19969 0 1022)
theorem path_5_57_22626_left_checked : path_5_57_22626_left.check [] = true := by decide +kernel

def synthetic_multi_3_T_false : MixedPath :=
  .split (⟨55, 4, 0, 90895, [⟨.multi 3, 1⟩], .tangent, false, (0)⟩) (⟨0, 7711, (0)⟩) $
  .split (⟨55, 3, 0, 7711, [⟨.multi 3, 1⟩], .cone, false, (0)⟩) (⟨0, 532, (0)⟩) $
  .terminal (⟨55, 2, 0, 532, [], .cone, false, (0)⟩) .cone
theorem synthetic_multi_3_T_false_checked : synthetic_multi_3_T_false.check [] = true := by decide +kernel

def synthetic_multi_3_T_true : MixedPath :=
  .split (⟨479, 3, 0, 4635764, [⟨.multi 3, 1⟩], .tangent, true, (-2)⟩) (⟨0, 38477, (0)⟩) $
  .terminal (⟨479, 2, 0, 38477, [⟨.multi 3, 1⟩], .cone, true, (0)⟩) (.groupedSquare [0])
theorem synthetic_multi_3_T_true_checked : synthetic_multi_3_T_true.check [] = true := by decide +kernel

def synthetic_reverseMulti_3_A_false : MixedPath :=
  .split (⟨14, 3, 0, 167, [⟨.reverseMulti 3, 1⟩], .cone, false, (0)⟩) (⟨0, 40, (0)⟩) $
  .terminal (⟨14, 2, 0, 40, [], .cone, false, (0)⟩) .cone
theorem synthetic_reverseMulti_3_A_false_checked : synthetic_reverseMulti_3_A_false.check [] = true := by decide +kernel

def synthetic_reverseMulti_3_A_true : MixedPath :=
  .split (⟨14, 3, 0, 167, [⟨.reverseMulti 3, 1⟩], .cone, true, (0)⟩) (⟨0, 40, (0)⟩) $
  .terminal (⟨14, 2, 0, 40, [], .cone, true, (0)⟩) .cone
theorem synthetic_reverseMulti_3_A_true_checked : synthetic_reverseMulti_3_A_true.check [] = true := by decide +kernel

def strictPaths : List MixedPath := [path_4_219_114357_left,
  path_4_221_117472_left,
  path_4_233_137357_left,
  path_4_238_146264_left,
  path_4_250_169193_left,
  path_4_256_181506_left,
  path_4_266_203330_left,
  path_4_271_214869_left,
  path_4_272_217228_left,
  path_4_286_252089_left,
  path_4_288_257354_left,
  path_4_294_273589_left,
  path_4_306_308079_left,
  path_4_318_345352_left,
  path_4_374_559267_left,
  path_4_381_590981_left,
  path_4_382_595607_left,
  path_4_392_643201_left,
  path_4_403_698411_left,
  path_4_413_751266_left,
  path_5_46_10169_left,
  path_5_47_11012_left,
  path_5_52_16043_left,
  path_5_54_18474_left,
  path_5_57_22626_left,
  synthetic_multi_3_T_false,
  synthetic_multi_3_T_true,
  synthetic_reverseMulti_3_A_false,
  synthetic_reverseMulti_3_A_true]
theorem strictPaths_checked : strictPaths.all (fun p => p.check [] ) = true := by decide +kernel

end
end BDD.GeneralDegree.Multiway.Pilots
