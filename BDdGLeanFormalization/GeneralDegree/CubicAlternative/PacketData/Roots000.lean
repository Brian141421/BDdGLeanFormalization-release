module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.PacketData.Types

import Mathlib.Tactic

namespace BDD.GeneralDegree.CubicAlternative.PacketData
@[expose] public section
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

def root_4_381_590981 : RootLiteral where
  key := ⟨4, 381, 590981⟩
  step := ⟨false, 584840, 6141, [⟨(.multi 4), 1⟩], (9), (1056)⟩
  leftPath :=
    .split (⟨4, 380, 584840, 6137, [⟨(.multi 4), 1⟩], .enhanced, false, (9)⟩) (⟨579025, 5264, (0)⟩) $
    .terminal (⟨4, 379, 579025, 11079, [], .cone, false, (0)⟩) .funnel4
  rightPath :=
    .split (⟨381, 3, 6137, 584840, [⟨(.multi 4), 1⟩], .tangent, true, (1056)⟩) (⟨1, 17990, (0)⟩) $
    .terminal (⟨381, 2, 1, 24126, [⟨(.multi 4), 1⟩], .cone, true, (0)⟩) (.groupedSquare [0])
  target := 901244960
  links := [⟨false, 0, false, 0⟩]
  quarticNodes := []

def root_4_386_614352 : RootLiteral where
  key := ⟨4, 386, 614352⟩
  step := ⟨false, 608050, 6302, [⟨(.multi 22), 1⟩], (45), (180)⟩
  leftPath :=
    .split (⟨4, 385, 608050, 6280, [⟨(.multi 22), 1⟩], .enhanced, false, (45)⟩) (⟨602140, 5231, (0)⟩) $
    .terminal (⟨4, 384, 602140, 11141, [], .cone, false, (0)⟩) .funnel4
  rightPath :=
    .split (⟨386, 3, 6280, 608050, [⟨(.multi 22), 1⟩], .tangent, true, (180)⟩) (⟨0, 18724, (0)⟩) $
    .terminal (⟨386, 2, 0, 25004, [⟨(.multi 22), 1⟩], .cone, true, (0)⟩) (.groupedSquare [0])
  target := 949173615
  links := [⟨true, 0, false, 1⟩, ⟨false, 0, false, 2⟩]
  quarticNodes := []

def root_5_44_8628 : RootLiteral where
  key := ⟨5, 44, 8628⟩
  step := ⟨false, 7748, 880, [], (-16), (-80)⟩
  leftPath :=
    .split (⟨5, 43, 7748, 880, [], .enhanced, false, (-16)⟩) (⟨6923, 877, (0)⟩) $
    .split (⟨5, 42, 6923, 1702, [], .cone, false, (0)⟩) (⟨6153, 1688, (0)⟩) $
    .split (⟨5, 41, 6153, 2458, [], .cone, false, (0)⟩) (⟨5453, 2366, (0)⟩) $
    .split (⟨5, 40, 5453, 3066, [], .cone, false, (0)⟩) (⟨4778, 3063, (0)⟩) $
    .split (⟨5, 39, 4778, 3738, [], .cone, false, (0)⟩) (⟨4173, 3640, (0)⟩) $
    .split (⟨5, 38, 4173, 4245, [], .cone, false, (0)⟩) (⟨3610, 4153, (0)⟩) $
    .split (⟨5, 37, 3610, 4716, [], .cone, false, (0)⟩) (⟨3108, 4548, (0)⟩) $
    .split (⟨5, 36, 3108, 5050, [], .cone, false, (0)⟩) (⟨2628, 4950, (0)⟩) $
    .split (⟨5, 35, 2628, 5430, [], .cone, false, (0)⟩) (⟨2212, 5227, (0)⟩) $
    .split (⟨5, 34, 2212, 5643, [], .cone, false, (0)⟩) (⟨1819, 5489, (0)⟩) $
    .split (⟨5, 33, 1819, 5882, [], .cone, false, (0)⟩) (⟨1485, 5630, (0)⟩) $
    .split (⟨5, 32, 1485, 5964, [], .cone, false, (0)⟩) (⟨1160, 5801, (0)⟩) $
    .split (⟨5, 31, 1160, 6126, [], .cone, false, (0)⟩) (⟨868, 5952, (0)⟩) $
    .split (⟨5, 30, 868, 6244, [], .cone, false, (0)⟩) (⟨606, 6064, (0)⟩) $
    .split (⟨5, 29, 606, 6326, [], .cone, false, (0)⟩) (⟨377, 6122, (0)⟩) $
    .split (⟨5, 28, 377, 6351, [], .cone, false, (0)⟩) (⟨175, 6140, (0)⟩) $
    .terminal (⟨5, 27, 175, 6342, [], .cone, false, (0)⟩) (.paired 6118 0 224)
  rightPath :=
    .split (⟨44, 4, 880, 7748, [], .tangent, true, (-80)⟩) (⟨23, 2432, (0)⟩) $
    .terminal (⟨44, 3, 23, 3289, [], .cone, true, (0)⟩) (.paired 322 0 2967)
  target := 1906788
  links := [⟨false, 1, true, 4⟩]
  quarticNodes := []

def root_5_44_8629 : RootLiteral where
  key := ⟨5, 44, 8629⟩
  step := ⟨false, 7748, 881, [], (28), (97)⟩
  leftPath :=
    .split (⟨5, 43, 7748, 881, [], .enhanced, false, (28)⟩) (⟨6923, 877, (0)⟩) $
    .split (⟨5, 42, 6923, 1702, [], .cone, false, (0)⟩) (⟨6153, 1688, (0)⟩) $
    .split (⟨5, 41, 6153, 2458, [], .cone, false, (0)⟩) (⟨5453, 2366, (0)⟩) $
    .split (⟨5, 40, 5453, 3066, [], .cone, false, (0)⟩) (⟨4778, 3063, (0)⟩) $
    .split (⟨5, 39, 4778, 3738, [], .cone, false, (0)⟩) (⟨4173, 3640, (0)⟩) $
    .split (⟨5, 38, 4173, 4245, [], .cone, false, (0)⟩) (⟨3610, 4153, (0)⟩) $
    .split (⟨5, 37, 3610, 4716, [], .cone, false, (0)⟩) (⟨3108, 4548, (0)⟩) $
    .split (⟨5, 36, 3108, 5050, [], .cone, false, (0)⟩) (⟨2628, 4950, (0)⟩) $
    .split (⟨5, 35, 2628, 5430, [], .cone, false, (0)⟩) (⟨2212, 5227, (0)⟩) $
    .split (⟨5, 34, 2212, 5643, [], .cone, false, (0)⟩) (⟨1819, 5489, (0)⟩) $
    .split (⟨5, 33, 1819, 5882, [], .cone, false, (0)⟩) (⟨1485, 5630, (0)⟩) $
    .split (⟨5, 32, 1485, 5964, [], .cone, false, (0)⟩) (⟨1160, 5801, (0)⟩) $
    .split (⟨5, 31, 1160, 6126, [], .cone, false, (0)⟩) (⟨868, 5952, (0)⟩) $
    .split (⟨5, 30, 868, 6244, [], .cone, false, (0)⟩) (⟨606, 6064, (0)⟩) $
    .split (⟨5, 29, 606, 6326, [], .cone, false, (0)⟩) (⟨377, 6122, (0)⟩) $
    .split (⟨5, 28, 377, 6351, [], .cone, false, (0)⟩) (⟨175, 6140, (0)⟩) $
    .terminal (⟨5, 27, 175, 6342, [], .cone, false, (0)⟩) (.paired 6118 0 224)
  rightPath :=
    .split (⟨44, 4, 881, 7748, [], .tangent, true, (97)⟩) (⟨23, 2431, (0)⟩) $
    .terminal (⟨44, 3, 23, 3289, [], .cone, true, (0)⟩) (.paired 322 0 2967)
  target := 1906884
  links := [⟨false, 1, true, 4⟩]
  quarticNodes := []

def root_6_23_3417 : RootLiteral where
  key := ⟨6, 23, 3417⟩
  step := ⟨false, 2710, 707, [], (-49), (-8)⟩
  leftPath :=
    .split (⟨6, 22, 2710, 707, [], .enhanced, false, (-49)⟩) (⟨2112, 665, (0)⟩) $
    .split (⟨6, 21, 2112, 1263, [], .cone, false, (0)⟩) (⟨1603, 1218, (0)⟩) $
    .split (⟨6, 20, 1603, 1727, [], .cone, false, (0)⟩) (⟨1180, 1647, (0)⟩) $
    .split (⟨6, 19, 1180, 2070, [], .cone, false, (0)⟩) (⟨836, 1944, (0)⟩) $
    .split (⟨6, 18, 836, 2288, [], .cone, false, (0)⟩) (⟨561, 2123, (0)⟩) $
    .split (⟨6, 17, 561, 2398, [], .cone, false, (0)⟩) (⟨340, 2228, (0)⟩) $
    .split (⟨6, 16, 340, 2449, [], .cone, false, (0)⟩) (⟨184, 2189, (0)⟩) $
    .split (⟨6, 15, 184, 2345, [], .cone, false, (0)⟩) (⟨57, 2134, (0)⟩) $
    .terminal (⟨6, 14, 57, 2261, [], .cone, false, (0)⟩) (.paired 1881 0 380)
  rightPath :=
    .split (⟨23, 5, 707, 2710, [], .tangent, true, (-8)⟩) (⟨90, 1219, (0)⟩) $
    .split (⟨23, 4, 90, 1836, [], .cone, true, (0)⟩) (⟨12, 362, (0)⟩) $
    .terminal (⟨23, 3, 12, 440, [], .cone, true, (0)⟩) (.paired 88 0 352)
  target := 474963
  links := [⟨false, 2, true, 7⟩]
  quarticNodes := []

def root_4_36_630 : RootLiteral where
  key := ⟨4, 36, 630⟩
  step := ⟨false, 567, 63, [], (-36), (-4)⟩
  leftPath :=
    .split (⟨4, 35, 567, 63, [], .enhanced, false, (-36)⟩) (⟨509, 58, (-22)⟩) $
    .split (⟨4, 34, 509, 116, [], .cone, false, (-22)⟩) (⟨459, 97, (0)⟩) $
    .split (⟨4, 33, 459, 147, [], .cone, false, (0)⟩) (⟨407, 142, (0)⟩) $
    .split (⟨4, 32, 407, 194, [], .cone, false, (0)⟩) (⟨360, 183, (0)⟩) $
    .split (⟨4, 31, 360, 230, [], .cone, false, (0)⟩) (⟨341, 146, (0)⟩) $
    .split (⟨4, 30, 341, 165, [], .cone, false, (0)⟩) (⟨300, 153, (0)⟩) $
    .split (⟨4, 29, 300, 194, [], .cone, false, (0)⟩) (⟨261, 184, (0)⟩) $
    .split (⟨4, 28, 261, 223, [], .cone, false, (0)⟩) (⟨245, 154, (0)⟩) $
    .split (⟨4, 27, 245, 170, [], .cone, false, (0)⟩) (⟨216, 146, (0)⟩) $
    .split (⟨4, 26, 216, 175, [], .cone, false, (0)⟩) (⟨195, 135, (0)⟩) $
    .split (⟨4, 25, 195, 156, [], .cone, false, (0)⟩) (⟨175, 120, (0)⟩) $
    .split (⟨4, 24, 175, 140, [], .cone, false, (0)⟩) (⟨150, 125, (0)⟩) $
    .split (⟨4, 23, 150, 150, [], .cone, false, (0)⟩) (⟨138, 104, (0)⟩) $
    .split (⟨4, 22, 138, 116, [], .cone, false, (0)⟩) (⟨132, 59, (0)⟩) $
    .split (⟨4, 21, 132, 65, [], .cone, false, (0)⟩) (⟨112, 54, (0)⟩) $
    .split (⟨4, 20, 112, 74, [], .cone, false, (0)⟩) (⟨95, 60, (0)⟩) $
    .split (⟨4, 19, 95, 77, [], .cone, false, (0)⟩) (⟨76, 74, (0)⟩) $
    .split (⟨4, 18, 76, 93, [], .cone, false, (0)⟩) (⟨63, 78, (0)⟩) $
    .split (⟨4, 17, 63, 91, [], .cone, false, (0)⟩) (⟨51, 78, (0)⟩) $
    .split (⟨4, 16, 51, 90, [], .cone, false, (0)⟩) (⟨36, 90, (0)⟩) $
    .split (⟨4, 15, 36, 105, [], .cone, false, (0)⟩) (⟨25, 98, (0)⟩) $
    .split (⟨4, 14, 25, 109, [], .cone, false, (0)⟩) (⟨14, 106, (0)⟩) $
    .split (⟨4, 13, 14, 117, [], .cone, false, (0)⟩) (⟨13, 90, (0)⟩) $
    .split (⟨4, 12, 13, 91, [], .cone, false, (0)⟩) (⟨5, 87, (0)⟩) $
    .terminal (⟨4, 11, 5, 95, [], .cone, false, (0)⟩) (.paired 86 0 9)
  rightPath :=
    .split (⟨36, 3, 63, 567, [], .tangent, true, (-4)⟩) (⟨1, 148, (0)⟩) $
    .terminal (⟨36, 2, 1, 210, [], .cone, true, (0)⟩) .square
  target := 91350
  links := [⟨true, 0, false, 10⟩, ⟨true, 1, false, 11⟩, ⟨true, 2, false, 14⟩, ⟨true, 3, false, 16⟩, ⟨true, 4, false, 18⟩, ⟨true, 5, false, 20⟩, ⟨true, 6, false, 22⟩, ⟨true, 7, false, 24⟩, ⟨true, 8, false, 26⟩, ⟨true, 9, false, 29⟩, ⟨true, 10, false, 32⟩, ⟨true, 11, false, 35⟩, ⟨true, 12, false, 38⟩, ⟨true, 13, false, 41⟩, ⟨true, 14, false, 44⟩, ⟨true, 15, false, 47⟩, ⟨true, 16, false, 50⟩, ⟨true, 17, false, 53⟩, ⟨true, 18, false, 56⟩, ⟨true, 19, false, 58⟩, ⟨true, 20, false, 60⟩, ⟨true, 21, false, 62⟩, ⟨true, 22, false, 64⟩, ⟨true, 23, false, 66⟩, ⟨true, 24, true, 67⟩, ⟨false, 0, false, 70⟩]
  quarticNodes := []

def root_4_36_631 : RootLiteral where
  key := ⟨4, 36, 631⟩
  step := ⟨false, 568, 63, [], (105), (0)⟩
  leftPath :=
    .split (⟨4, 35, 568, 63, [], .enhanced, false, (105)⟩) (⟨510, 57, (80)⟩) $
    .split (⟨4, 34, 510, 115, [], .cone, false, (80)⟩) (⟨459, 96, (0)⟩) $
    .split (⟨4, 33, 459, 147, [], .cone, false, (0)⟩) (⟨407, 142, (0)⟩) $
    .split (⟨4, 32, 407, 194, [], .cone, false, (0)⟩) (⟨360, 183, (0)⟩) $
    .split (⟨4, 31, 360, 230, [], .cone, false, (0)⟩) (⟨341, 146, (0)⟩) $
    .split (⟨4, 30, 341, 165, [], .cone, false, (0)⟩) (⟨300, 153, (0)⟩) $
    .split (⟨4, 29, 300, 194, [], .cone, false, (0)⟩) (⟨261, 184, (0)⟩) $
    .split (⟨4, 28, 261, 223, [], .cone, false, (0)⟩) (⟨245, 154, (0)⟩) $
    .split (⟨4, 27, 245, 170, [], .cone, false, (0)⟩) (⟨216, 146, (0)⟩) $
    .split (⟨4, 26, 216, 175, [], .cone, false, (0)⟩) (⟨195, 135, (0)⟩) $
    .split (⟨4, 25, 195, 156, [], .cone, false, (0)⟩) (⟨175, 120, (0)⟩) $
    .split (⟨4, 24, 175, 140, [], .cone, false, (0)⟩) (⟨150, 125, (0)⟩) $
    .split (⟨4, 23, 150, 150, [], .cone, false, (0)⟩) (⟨138, 104, (0)⟩) $
    .split (⟨4, 22, 138, 116, [], .cone, false, (0)⟩) (⟨132, 59, (0)⟩) $
    .split (⟨4, 21, 132, 65, [], .cone, false, (0)⟩) (⟨112, 54, (0)⟩) $
    .split (⟨4, 20, 112, 74, [], .cone, false, (0)⟩) (⟨95, 60, (0)⟩) $
    .split (⟨4, 19, 95, 77, [], .cone, false, (0)⟩) (⟨76, 74, (0)⟩) $
    .split (⟨4, 18, 76, 93, [], .cone, false, (0)⟩) (⟨63, 78, (0)⟩) $
    .split (⟨4, 17, 63, 91, [], .cone, false, (0)⟩) (⟨51, 78, (0)⟩) $
    .split (⟨4, 16, 51, 90, [], .cone, false, (0)⟩) (⟨36, 90, (0)⟩) $
    .split (⟨4, 15, 36, 105, [], .cone, false, (0)⟩) (⟨25, 98, (0)⟩) $
    .split (⟨4, 14, 25, 109, [], .cone, false, (0)⟩) (⟨14, 106, (0)⟩) $
    .split (⟨4, 13, 14, 117, [], .cone, false, (0)⟩) (⟨13, 90, (0)⟩) $
    .split (⟨4, 12, 13, 91, [], .cone, false, (0)⟩) (⟨5, 87, (0)⟩) $
    .terminal (⟨4, 11, 5, 95, [], .cone, false, (0)⟩) (.paired 86 0 9)
  rightPath :=
    .split (⟨36, 3, 63, 568, [], .tangent, true, (0)⟩) (⟨1, 148, (0)⟩) $
    .terminal (⟨36, 2, 1, 210, [], .cone, true, (0)⟩) .square
  target := 91390
  links := [⟨true, 0, false, 73⟩, ⟨true, 1, false, 74⟩, ⟨true, 2, false, 14⟩, ⟨true, 3, false, 16⟩, ⟨true, 4, false, 18⟩, ⟨true, 5, false, 20⟩, ⟨true, 6, false, 22⟩, ⟨true, 7, false, 24⟩, ⟨true, 8, false, 26⟩, ⟨true, 9, false, 29⟩, ⟨true, 10, false, 32⟩, ⟨true, 11, false, 35⟩, ⟨true, 12, false, 38⟩, ⟨true, 13, false, 41⟩, ⟨true, 14, false, 44⟩, ⟨true, 15, false, 47⟩, ⟨true, 16, false, 50⟩, ⟨true, 17, false, 53⟩, ⟨true, 18, false, 56⟩, ⟨true, 19, false, 58⟩, ⟨true, 20, false, 60⟩, ⟨true, 21, false, 62⟩, ⟨true, 22, false, 64⟩, ⟨true, 23, false, 66⟩, ⟨true, 24, true, 67⟩, ⟨false, 0, false, 77⟩]
  quarticNodes := []

def root_4_39_786 : RootLiteral where
  key := ⟨4, 39, 786⟩
  step := ⟨true, 73, 713, [⟨(.reverseMulti 3), 1⟩], (-2), (-6)⟩
  leftPath :=
    .split (⟨39, 3, 73, 710, [⟨(.reverseMulti 3), 1⟩], .enhanced, false, (-2)⟩) (⟨1, 175, (0)⟩) $
    .terminal (⟨39, 2, 1, 247, [], .cone, false, (0)⟩) .square
  rightPath :=
    .split (⟨4, 38, 710, 73, [⟨(.reverseMulti 3), 1⟩], .tangent, true, (-6)⟩) (⟨646, 65, (0)⟩) $
    .split (⟨4, 37, 646, 129, [⟨(.reverseMulti 3), 1⟩], .cone, true, (0)⟩) (⟨592, 96, (0)⟩) $
    .split (⟨4, 36, 592, 150, [], .cone, true, (0)⟩) (⟨531, 144, (0)⟩) $
    .split (⟨4, 35, 531, 205, [], .cone, true, (0)⟩) (⟨490, 150, (0)⟩) $
    .split (⟨4, 34, 490, 191, [], .cone, true, (0)⟩) (⟨459, 116, (0)⟩) $
    .split (⟨4, 33, 459, 147, [], .cone, true, (0)⟩) (⟨407, 142, (0)⟩) $
    .split (⟨4, 32, 407, 194, [], .cone, true, (0)⟩) (⟨360, 183, (0)⟩) $
    .split (⟨4, 31, 360, 230, [], .cone, true, (0)⟩) (⟨341, 146, (0)⟩) $
    .split (⟨4, 30, 341, 165, [], .cone, true, (0)⟩) (⟨300, 153, (0)⟩) $
    .split (⟨4, 29, 300, 194, [], .cone, true, (0)⟩) (⟨261, 184, (0)⟩) $
    .split (⟨4, 28, 261, 223, [], .cone, true, (0)⟩) (⟨245, 154, (0)⟩) $
    .split (⟨4, 27, 245, 170, [], .cone, true, (0)⟩) (⟨216, 146, (0)⟩) $
    .split (⟨4, 26, 216, 175, [], .cone, true, (0)⟩) (⟨195, 135, (0)⟩) $
    .split (⟨4, 25, 195, 156, [], .cone, true, (0)⟩) (⟨175, 120, (0)⟩) $
    .split (⟨4, 24, 175, 140, [], .cone, true, (0)⟩) (⟨150, 125, (0)⟩) $
    .split (⟨4, 23, 150, 150, [], .cone, true, (0)⟩) (⟨138, 104, (0)⟩) $
    .split (⟨4, 22, 138, 116, [], .cone, true, (0)⟩) (⟨132, 59, (0)⟩) $
    .split (⟨4, 21, 132, 65, [], .cone, true, (0)⟩) (⟨112, 54, (0)⟩) $
    .split (⟨4, 20, 112, 74, [], .cone, true, (0)⟩) (⟨95, 60, (0)⟩) $
    .split (⟨4, 19, 95, 77, [], .cone, true, (0)⟩) (⟨76, 74, (0)⟩) $
    .split (⟨4, 18, 76, 93, [], .cone, true, (0)⟩) (⟨63, 78, (0)⟩) $
    .split (⟨4, 17, 63, 91, [], .cone, true, (0)⟩) (⟨51, 78, (0)⟩) $
    .split (⟨4, 16, 51, 90, [], .cone, true, (0)⟩) (⟨36, 90, (0)⟩) $
    .split (⟨4, 15, 36, 105, [], .cone, true, (0)⟩) (⟨25, 98, (0)⟩) $
    .split (⟨4, 14, 25, 109, [], .cone, true, (0)⟩) (⟨14, 106, (0)⟩) $
    .split (⟨4, 13, 14, 117, [], .cone, true, (0)⟩) (⟨13, 90, (0)⟩) $
    .split (⟨4, 12, 13, 91, [], .cone, true, (0)⟩) (⟨5, 87, (0)⟩) $
    .terminal (⟨4, 11, 5, 95, [], .cone, true, (0)⟩) (.paired 86 0 9)
  target := 123402
  links := [⟨true, 0, false, 81⟩, ⟨false, 0, false, 86⟩, ⟨false, 1, false, 89⟩, ⟨false, 2, false, 92⟩, ⟨false, 3, false, 94⟩, ⟨false, 4, false, 80⟩, ⟨false, 5, false, 14⟩, ⟨false, 6, false, 16⟩, ⟨false, 7, false, 18⟩, ⟨false, 8, false, 20⟩, ⟨false, 9, false, 22⟩, ⟨false, 10, false, 24⟩, ⟨false, 11, false, 26⟩, ⟨false, 12, false, 29⟩, ⟨false, 13, false, 32⟩, ⟨false, 14, false, 35⟩, ⟨false, 15, false, 38⟩, ⟨false, 16, false, 41⟩, ⟨false, 17, false, 44⟩, ⟨false, 18, false, 47⟩, ⟨false, 19, false, 50⟩, ⟨false, 20, false, 53⟩, ⟨false, 21, false, 56⟩, ⟨false, 22, false, 58⟩, ⟨false, 23, false, 60⟩, ⟨false, 24, false, 62⟩, ⟨false, 25, false, 64⟩, ⟨false, 26, false, 66⟩, ⟨false, 27, true, 67⟩]
  quarticNodes := []

def roots000 : Array RootLiteral := #[root_4_381_590981, root_4_386_614352, root_5_44_8628, root_5_44_8629, root_6_23_3417, root_4_36_630, root_4_36_631, root_4_39_786]
end
end BDD.GeneralDegree.CubicAlternative.PacketData
