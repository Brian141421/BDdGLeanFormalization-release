module

public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Support

import all Mathlib.Data.List.Sort

namespace BDD.GeneralDegree.DegreeFive.Bridge

@[expose] public section
open UnitTransfer

set_option maxRecDepth 8192

def root_159_1167880 : RootRecord where
  key := ⟨5, 159, 1167880⟩
  split := ⟨false, 1132273, 35607, unitBlocks 584, (448), 0⟩
  left :=
    .split (unitState 5 158 1132273 33855 584 .enhanced false (448)) (InternalStep.mk 1097389 33585 0) $
    .split (unitState 5 157 1097389 68469 584 .cone false (0)) (InternalStep.mk 1063675 67867 0) $
    .split (unitState 5 156 1063675 101581 0 .cone false (0)) (InternalStep.mk 1030029 101492 0) $
    .split (unitState 5 155 1030029 135138 0 .cone false (0)) (InternalStep.mk 996991 135136 0) $
    .split (unitState 5 154 996991 168174 0 .cone false (0)) (InternalStep.mk 964579 168156 0) $
    .split (unitState 5 153 964579 200568 0 .cone false (0)) (InternalStep.mk 932841 200312 0) $
    .split (unitState 5 152 932841 232050 0 .cone false (0)) (InternalStep.mk 901664 231974 0) $
    .split (unitState 5 151 901664 263151 0 .cone false (0)) (InternalStep.mk 871119 262942 0) $
    .split (unitState 5 150 871119 293487 0 .cone false (0)) (InternalStep.mk 841155 293317 0) $
    .split (unitState 5 149 841155 323281 0 .cone false (0)) (InternalStep.mk 811752 323199 0) $
    .split (unitState 5 148 811752 352602 0 .cone false (0)) (InternalStep.mk 782920 352538 0) $
    .split (unitState 5 147 782920 381370 0 .cone false (0)) (InternalStep.mk 754698 381139 0) $
    .split (unitState 5 146 754698 409361 0 .cone false (0)) (InternalStep.mk 727007 409247 0) $
    .split (unitState 5 145 727007 436938 0 .cone false (0)) (InternalStep.mk 699944 436526 0) $
    .split (unitState 5 144 699944 463589 0 .cone false (0)) (InternalStep.mk 673344 463505 0) $
    .split (unitState 5 143 673344 490105 0 .cone false (0)) (InternalStep.mk 647361 489708 0) $
    .split (unitState 5 142 647361 515691 0 .cone false (0)) (InternalStep.mk 621818 515655 0) $
    .split (unitState 5 141 621818 541198 0 .cone false (0)) (InternalStep.mk 596853 540946 0) $
    .split (unitState 5 140 596853 565911 0 .cone false (0)) (InternalStep.mk 572348 565883 0) $
    .split (unitState 5 139 572348 590388 0 .cone false (0)) (InternalStep.mk 548355 590349 0) $
    .split (unitState 5 138 548355 614342 0 .cone false (0)) (InternalStep.mk 524883 614228 0) $
    .split (unitState 5 137 524883 637700 0 .cone false (0)) (InternalStep.mk 501968 637340 0) $
    .split (unitState 5 136 501968 660255 0 .cone false (0)) (InternalStep.mk 479468 660185 0) $
    .split (unitState 5 135 479468 682685 0 .cone false (0)) (InternalStep.mk 457542 682246 0) $
    .split (unitState 5 134 457542 704172 0 .cone false (0)) (InternalStep.mk 436036 703948 0) $
    .split (unitState 5 133 436036 725454 0 .cone false (0)) (InternalStep.mk 414960 725378 0) $
    .split (unitState 5 132 414960 746454 0 .cone false (0)) (InternalStep.mk 394350 746356 0) $
    .split (unitState 5 131 394350 766966 0 .cone false (0)) (InternalStep.mk 374267 766577 0) $
    .split (unitState 5 130 374267 786660 0 .cone false (0)) (InternalStep.mk 354536 786648 0) $
    .split (unitState 5 129 354536 806379 0 .cone false (0)) (InternalStep.mk 335271 806265 0) $
    .split (unitState 5 128 335271 825530 0 .cone false (0)) (InternalStep.mk 316416 825510 0) $
    .split (unitState 5 127 316416 844365 0 .cone false (0)) (InternalStep.mk 298069 844024 0) $
    .split (unitState 5 126 298069 862371 0 .cone false (0)) (InternalStep.mk 280098 862207 0) $
    .split (unitState 5 125 280098 880178 0 .cone false (0)) (InternalStep.mk 262525 880078 0) $
    .split (unitState 5 124 262525 897651 0 .cone false (0)) (InternalStep.mk 245365 897530 0) $
    .split (unitState 5 123 245365 914690 0 .cone false (0)) (InternalStep.mk 228657 914368 0) $
    .split (unitState 5 122 228657 931076 0 .cone false (0)) (InternalStep.mk 212280 931008 0) $
    .split (unitState 5 121 212280 947385 0 .cone false (0)) (InternalStep.mk 196383 946955 0) $
    .split (unitState 5 120 196383 962852 0 .cone false (0)) (InternalStep.mk 180774 962797 0) $
    .split (unitState 5 119 180774 978406 0 .cone false (0)) (InternalStep.mk 165529 978400 0) $
    .split (unitState 5 118 165529 993645 0 .cone false (0)) (InternalStep.mk 150686 993513 0) $
    .split (unitState 5 117 150686 1008356 0 .cone false (0)) (InternalStep.mk 136188 1008300 0) $
    .split (unitState 5 116 136188 1022798 0 .cone false (0)) (InternalStep.mk 122061 1022691 0) $
    .split (unitState 5 115 122061 1036818 0 .cone false (0)) (InternalStep.mk 108353 1036446 0) $
    .split (unitState 5 114 108353 1050154 0 .cone false (0)) (InternalStep.mk 94905 1050124 0) $
    .split (unitState 5 113 94905 1063572 0 .cone false (0)) (InternalStep.mk 81812 1063484 0) $
    .split (unitState 5 112 81812 1076577 0 .cone false (0)) (InternalStep.mk 69048 1076511 0) $
    .split (unitState 5 111 69048 1089275 0 .cone false (0)) (InternalStep.mk 56610 1089220 0) $
    .split (unitState 5 110 56610 1101658 0 .cone false (0)) (InternalStep.mk 44517 1101516 0) $
    .split (unitState 5 109 44517 1113609 0 .cone false (0)) (InternalStep.mk 32809 1113199 0) $
    .split (unitState 5 108 32809 1124907 0 .cone false (0)) (InternalStep.mk 21330 1124825 0) $
    .split (unitState 5 107 21330 1136304 0 .cone false (0)) (InternalStep.mk 10165 1136191 0) $
    .terminal (unitState 5 106 10165 1147356 0 .cone false (0)) (.paired 1144472 0 2884)
  right :=
    .split (unitState 159 4 33855 1132273 584 .tangent true (0)) (InternalStep.mk 2 138036 0) $
    .split (unitState 159 3 2 171889 584 .cone true (0)) (InternalStep.mk 1 4186 0) $
    .terminal (unitState 159 2 1 4187 0 .cone true (0)) .square

def root_160_1196857 : RootRecord where
  key := ⟨5, 160, 1196857⟩
  split := ⟨false, 1160588, 36269, unitBlocks 368, (-576), 0⟩
  left :=
    .split (unitState 5 159 1160588 35165 368 .enhanced false (-576)) (InternalStep.mk 1125084 34764 0) $
    .split (unitState 5 158 1125084 70268 368 .cone false (0)) (InternalStep.mk 1090437 70158 0) $
    .split (unitState 5 157 1090437 104805 0 .cone false (0)) (InternalStep.mk 1056139 104771 0) $
    .split (unitState 5 156 1056139 139069 0 .cone false (0)) (InternalStep.mk 1022502 138943 0) $
    .split (unitState 5 155 1022502 172580 0 .cone false (0)) (InternalStep.mk 989551 172231 0) $
    .split (unitState 5 154 989551 205182 0 .cone false (0)) (InternalStep.mk 957187 204972 0) $
    .split (unitState 5 153 957187 237336 0 .cone false (0)) (InternalStep.mk 925497 236888 0) $
    .split (unitState 5 152 925497 268578 0 .cone false (0)) (InternalStep.mk 894330 268461 0) $
    .split (unitState 5 151 894330 299628 0 .cone false (0)) (InternalStep.mk 863871 299076 0) $
    .split (unitState 5 150 863871 329535 0 .cone false (0)) (InternalStep.mk 833880 329471 0) $
    .split (unitState 5 149 833880 359462 0 .cone false (0)) (InternalStep.mk 804600 358890 0) $
    .split (unitState 5 148 804600 388170 0 .cone false (0)) (InternalStep.mk 775779 388061 0) $
    .split (unitState 5 147 775779 416882 0 .cone false (0)) (InternalStep.mk 747642 416312 0) $
    .split (unitState 5 146 747642 444449 0 .cone false (0)) (InternalStep.mk 719926 444433 0) $
    .split (unitState 5 145 719926 472149 0 .cone false (0)) (InternalStep.mk 692839 471831 0) $
    .split (unitState 5 144 692839 498918 0 .cone false (0)) (InternalStep.mk 666252 498781 0) $
    .split (unitState 5 143 666252 525368 0 .cone false (0)) (InternalStep.mk 640211 525200 0) $
    .split (unitState 5 142 640211 551241 0 .cone false (0)) (InternalStep.mk 614718 551005 0) $
    .split (unitState 5 141 614718 576498 0 .cone false (0)) (InternalStep.mk 589803 576046 0) $
    .split (unitState 5 140 589803 600961 0 .cone false (0)) (InternalStep.mk 565313 600872 0) $
    .split (unitState 5 139 565313 625362 0 .cone false (0)) (InternalStep.mk 541405 624984 0) $
    .split (unitState 5 138 541405 648892 0 .cone false (0)) (InternalStep.mk 517914 648852 0) $
    .split (unitState 5 137 517914 672343 0 .cone false (0)) (InternalStep.mk 494981 672053 0) $
    .split (unitState 5 136 494981 694986 0 .cone false (0)) (InternalStep.mk 472464 694982 0) $
    .split (unitState 5 135 472464 717499 0 .cone false (0)) (InternalStep.mk 450522 717122 0) $
    .split (unitState 5 134 450522 739064 0 .cone false (0)) (InternalStep.mk 429001 738898 0) $
    .split (unitState 5 133 429001 760419 0 .cone false (0)) (InternalStep.mk 407911 760397 0) $
    .split (unitState 5 132 407911 781487 0 .cone false (0)) (InternalStep.mk 387288 781439 0) $
    .split (unitState 5 131 387288 802062 0 .cone false (0)) (InternalStep.mk 367193 801719 0) $
    .split (unitState 5 130 367193 821814 0 .cone false (0)) (InternalStep.mk 347516 821586 0) $
    .split (unitState 5 129 347516 841263 0 .cone false (0)) (InternalStep.mk 328305 840933 0) $
    .split (unitState 5 128 328305 860144 0 .cone false (0)) (InternalStep.mk 309472 860035 0) $
    .split (unitState 5 127 309472 878868 0 .cone false (0)) (InternalStep.mk 291084 878688 0) $
    .split (unitState 5 126 291084 897076 0 .cone false (0)) (InternalStep.mk 273105 896942 0) $
    .split (unitState 5 125 273105 914921 0 .cone false (0)) (InternalStep.mk 255525 914847 0) $
    .split (unitState 5 124 255525 932427 0 .cone false (0)) (InternalStep.mk 238359 932328 0) $
    .split (unitState 5 123 238359 949494 0 .cone false (0)) (InternalStep.mk 221646 949190 0) $
    .split (unitState 5 122 221646 965903 0 .cone false (0)) (InternalStep.mk 205265 965849 0) $
    .split (unitState 5 121 205265 982230 0 .cone false (0)) (InternalStep.mk 189365 981810 0) $
    .split (unitState 5 120 189365 997710 0 .cone false (0)) (InternalStep.mk 173754 997661 0) $
    .split (unitState 5 119 173754 1013272 0 .cone false (0)) (InternalStep.mk 158508 1013268 0) $
    .split (unitState 5 118 158508 1028514 0 .cone false (0)) (InternalStep.mk 143665 1028380 0) $
    .split (unitState 5 117 143665 1043223 0 .cone false (0)) (InternalStep.mk 129168 1043161 0) $
    .split (unitState 5 116 129168 1057658 0 .cone false (0)) (InternalStep.mk 115014 1057656 0) $
    .split (unitState 5 115 115014 1071810 0 .cone false (0)) (InternalStep.mk 101223 1071765 0) $
    .split (unitState 5 114 101223 1085556 0 .cone false (0)) (InternalStep.mk 87780 1085504 0) $
    .split (unitState 5 113 87780 1098947 0 .cone false (0)) (InternalStep.mk 74693 1098833 0) $
    .split (unitState 5 112 74693 1111920 0 .cone false (0)) (InternalStep.mk 61936 1111824 0) $
    .split (unitState 5 111 61936 1124581 0 .cone false (0)) (InternalStep.mk 49506 1124492 0) $
    .split (unitState 5 110 49506 1136922 0 .cone false (0)) (InternalStep.mk 37422 1136742 0) $
    .split (unitState 5 109 37422 1148826 0 .cone false (0)) (InternalStep.mk 25615 1148806 0) $
    .split (unitState 5 108 25615 1160613 0 .cone false (0)) (InternalStep.mk 14121 1160588 0) $
    .split (unitState 5 107 14121 1172082 0 .cone false (0)) (InternalStep.mk 2996 1171808 0) $
    .terminal (unitState 5 106 2996 1182933 0 .cone false (0)) (.paired 1151641 0 31292)
  right :=
    .split (unitState 160 4 35165 1160588 368 .tangent true (0)) (InternalStep.mk 1 140752 0) $
    .split (unitState 160 3 1 175916 368 .cone true (0)) (InternalStep.mk 0 4346 0) $
    .terminal (unitState 160 2 0 4347 0 .cone true (0)) .square

def root_160_1196858 : RootRecord where
  key := ⟨5, 160, 1196858⟩
  split := ⟨false, 1160589, 36269, unitBlocks 373, (225), 0⟩
  left :=
    .split (unitState 5 159 1160589 35150 373 .enhanced false (225)) (InternalStep.mk 1125084 34748 0) $
    .split (unitState 5 158 1125084 70253 373 .cone false (0)) (InternalStep.mk 1090437 70158 0) $
    .split (unitState 5 157 1090437 104805 0 .cone false (0)) (InternalStep.mk 1056139 104771 0) $
    .split (unitState 5 156 1056139 139069 0 .cone false (0)) (InternalStep.mk 1022502 138943 0) $
    .split (unitState 5 155 1022502 172580 0 .cone false (0)) (InternalStep.mk 989551 172231 0) $
    .split (unitState 5 154 989551 205182 0 .cone false (0)) (InternalStep.mk 957187 204972 0) $
    .split (unitState 5 153 957187 237336 0 .cone false (0)) (InternalStep.mk 925497 236888 0) $
    .split (unitState 5 152 925497 268578 0 .cone false (0)) (InternalStep.mk 894330 268461 0) $
    .split (unitState 5 151 894330 299628 0 .cone false (0)) (InternalStep.mk 863871 299076 0) $
    .split (unitState 5 150 863871 329535 0 .cone false (0)) (InternalStep.mk 833880 329471 0) $
    .split (unitState 5 149 833880 359462 0 .cone false (0)) (InternalStep.mk 804600 358890 0) $
    .split (unitState 5 148 804600 388170 0 .cone false (0)) (InternalStep.mk 775779 388061 0) $
    .split (unitState 5 147 775779 416882 0 .cone false (0)) (InternalStep.mk 747642 416312 0) $
    .split (unitState 5 146 747642 444449 0 .cone false (0)) (InternalStep.mk 719926 444433 0) $
    .split (unitState 5 145 719926 472149 0 .cone false (0)) (InternalStep.mk 692839 471831 0) $
    .split (unitState 5 144 692839 498918 0 .cone false (0)) (InternalStep.mk 666252 498781 0) $
    .split (unitState 5 143 666252 525368 0 .cone false (0)) (InternalStep.mk 640211 525200 0) $
    .split (unitState 5 142 640211 551241 0 .cone false (0)) (InternalStep.mk 614718 551005 0) $
    .split (unitState 5 141 614718 576498 0 .cone false (0)) (InternalStep.mk 589803 576046 0) $
    .split (unitState 5 140 589803 600961 0 .cone false (0)) (InternalStep.mk 565313 600872 0) $
    .split (unitState 5 139 565313 625362 0 .cone false (0)) (InternalStep.mk 541405 624984 0) $
    .split (unitState 5 138 541405 648892 0 .cone false (0)) (InternalStep.mk 517914 648852 0) $
    .split (unitState 5 137 517914 672343 0 .cone false (0)) (InternalStep.mk 494981 672053 0) $
    .split (unitState 5 136 494981 694986 0 .cone false (0)) (InternalStep.mk 472464 694982 0) $
    .split (unitState 5 135 472464 717499 0 .cone false (0)) (InternalStep.mk 450522 717122 0) $
    .split (unitState 5 134 450522 739064 0 .cone false (0)) (InternalStep.mk 429001 738898 0) $
    .split (unitState 5 133 429001 760419 0 .cone false (0)) (InternalStep.mk 407911 760397 0) $
    .split (unitState 5 132 407911 781487 0 .cone false (0)) (InternalStep.mk 387288 781439 0) $
    .split (unitState 5 131 387288 802062 0 .cone false (0)) (InternalStep.mk 367193 801719 0) $
    .split (unitState 5 130 367193 821814 0 .cone false (0)) (InternalStep.mk 347516 821586 0) $
    .split (unitState 5 129 347516 841263 0 .cone false (0)) (InternalStep.mk 328305 840933 0) $
    .split (unitState 5 128 328305 860144 0 .cone false (0)) (InternalStep.mk 309472 860035 0) $
    .split (unitState 5 127 309472 878868 0 .cone false (0)) (InternalStep.mk 291084 878688 0) $
    .split (unitState 5 126 291084 897076 0 .cone false (0)) (InternalStep.mk 273105 896942 0) $
    .split (unitState 5 125 273105 914921 0 .cone false (0)) (InternalStep.mk 255525 914847 0) $
    .split (unitState 5 124 255525 932427 0 .cone false (0)) (InternalStep.mk 238359 932328 0) $
    .split (unitState 5 123 238359 949494 0 .cone false (0)) (InternalStep.mk 221646 949190 0) $
    .split (unitState 5 122 221646 965903 0 .cone false (0)) (InternalStep.mk 205265 965849 0) $
    .split (unitState 5 121 205265 982230 0 .cone false (0)) (InternalStep.mk 189365 981810 0) $
    .split (unitState 5 120 189365 997710 0 .cone false (0)) (InternalStep.mk 173754 997661 0) $
    .split (unitState 5 119 173754 1013272 0 .cone false (0)) (InternalStep.mk 158508 1013268 0) $
    .split (unitState 5 118 158508 1028514 0 .cone false (0)) (InternalStep.mk 143665 1028380 0) $
    .split (unitState 5 117 143665 1043223 0 .cone false (0)) (InternalStep.mk 129168 1043161 0) $
    .split (unitState 5 116 129168 1057658 0 .cone false (0)) (InternalStep.mk 115014 1057656 0) $
    .split (unitState 5 115 115014 1071810 0 .cone false (0)) (InternalStep.mk 101223 1071765 0) $
    .split (unitState 5 114 101223 1085556 0 .cone false (0)) (InternalStep.mk 87780 1085504 0) $
    .split (unitState 5 113 87780 1098947 0 .cone false (0)) (InternalStep.mk 74693 1098833 0) $
    .split (unitState 5 112 74693 1111920 0 .cone false (0)) (InternalStep.mk 61936 1111824 0) $
    .split (unitState 5 111 61936 1124581 0 .cone false (0)) (InternalStep.mk 49506 1124492 0) $
    .split (unitState 5 110 49506 1136922 0 .cone false (0)) (InternalStep.mk 37422 1136742 0) $
    .split (unitState 5 109 37422 1148826 0 .cone false (0)) (InternalStep.mk 25615 1148806 0) $
    .split (unitState 5 108 25615 1160613 0 .cone false (0)) (InternalStep.mk 14121 1160588 0) $
    .split (unitState 5 107 14121 1172082 0 .cone false (0)) (InternalStep.mk 2996 1171808 0) $
    .terminal (unitState 5 106 2996 1182933 0 .cone false (0)) (.paired 1151641 0 31292)
  right :=
    .split (unitState 160 4 35150 1160589 373 .tangent true (0)) (InternalStep.mk 1 140752 0) $
    .split (unitState 160 3 1 175901 373 .cone true (0)) (InternalStep.mk 0 4346 0) $
    .terminal (unitState 160 2 0 4347 0 .cone true (0)) .square

def root_161_1226371 : RootRecord where
  key := ⟨5, 161, 1226371⟩
  split := ⟨false, 1189432, 36939, unitBlocks 50, (-772), 0⟩
  left :=
    .split (unitState 5 160 1189432 36789 50 .enhanced false (-772)) (InternalStep.mk 1153192 36680 0) $
    .split (unitState 5 159 1153192 72920 50 .cone false (0)) (InternalStep.mk 1117770 72336 0) $
    .split (unitState 5 158 1117770 107758 0 .cone false (0)) (InternalStep.mk 1082853 107616 0) $
    .split (unitState 5 157 1082853 142533 0 .cone false (0)) (InternalStep.mk 1048603 142307 0) $
    .split (unitState 5 156 1048603 176557 0 .cone false (0)) (InternalStep.mk 1014936 176549 0) $
    .split (unitState 5 155 1014936 210216 0 .cone false (0)) (InternalStep.mk 981956 209981 0) $
    .split (unitState 5 154 981956 242961 0 .cone false (0)) (InternalStep.mk 949564 242861 0) $
    .split (unitState 5 153 949564 275253 0 .cone false (0)) (InternalStep.mk 917847 274911 0) $
    .split (unitState 5 152 917847 306628 0 .cone false (0)) (InternalStep.mk 886654 306613 0) $
    .split (unitState 5 151 886654 337806 0 .cone false (0)) (InternalStep.mk 856170 337352 0) $
    .split (unitState 5 150 856170 367836 0 .cone false (0)) (InternalStep.mk 826230 367568 0) $
    .split (unitState 5 149 826230 397508 0 .cone false (0)) (InternalStep.mk 796852 397324 0) $
    .split (unitState 5 148 796852 426702 0 .cone false (0)) (InternalStep.mk 768009 426679 0) $
    .split (unitState 5 147 768009 455522 0 .cone false (0)) (InternalStep.mk 739851 455034 0) $
    .split (unitState 5 146 739851 483192 0 .cone false (0)) (InternalStep.mk 712188 482964 0) $
    .split (unitState 5 145 712188 510627 0 .cone false (0)) (InternalStep.mk 685154 510097 0) $
    .split (unitState 5 144 685154 537131 0 .cone false (0)) (InternalStep.mk 658548 537068 0) $
    .split (unitState 5 143 658548 563674 0 .cone false (0)) (InternalStep.mk 632489 563576 0) $
    .split (unitState 5 142 632489 589635 0 .cone false (0)) (InternalStep.mk 606979 589465 0) $
    .split (unitState 5 141 606979 614975 0 .cone false (0)) (InternalStep.mk 582048 614585 0) $
    .split (unitState 5 140 582048 639516 0 .cone false (0)) (InternalStep.mk 557543 639485 0) $
    .split (unitState 5 139 557543 663990 0 .cone false (0)) (InternalStep.mk 533621 663666 0) $
    .split (unitState 5 138 533621 687588 0 .cone false (0)) (InternalStep.mk 510186 687324 0) $
    .split (unitState 5 137 510186 710759 0 .cone false (0)) (InternalStep.mk 487309 710245 0) $
    .split (unitState 5 136 487309 733122 0 .cone false (0)) (InternalStep.mk 464814 733029 0) $
    .split (unitState 5 135 464814 755524 0 .cone false (0)) (InternalStep.mk 442827 755324 0) $
    .split (unitState 5 134 442827 777311 0 .cone false (0)) (InternalStep.mk 421296 777183 0) $
    .split (unitState 5 133 421296 798714 0 .cone false (0)) (InternalStep.mk 400330 798198 0) $
    .split (unitState 5 132 400330 819164 0 .cone false (0)) (InternalStep.mk 379698 819150 0) $
    .split (unitState 5 131 379698 839782 0 .cone false (0)) (InternalStep.mk 359595 839469 0) $
    .split (unitState 5 130 359595 859572 0 .cone false (0)) (InternalStep.mk 339911 859370 0) $
    .split (unitState 5 129 339911 879054 0 .cone false (0)) (InternalStep.mk 320694 878746 0) $
    .split (unitState 5 128 320694 897963 0 .cone false (0)) (InternalStep.mk 301856 897872 0) $
    .split (unitState 5 127 301856 916710 0 .cone false (0)) (InternalStep.mk 283464 916544 0) $
    .split (unitState 5 126 283464 934936 0 .cone false (0)) (InternalStep.mk 265482 934812 0) $
    .split (unitState 5 125 265482 952794 0 .cone false (0)) (InternalStep.mk 247900 952726 0) $
    .split (unitState 5 124 247900 970308 0 .cone false (0)) (InternalStep.mk 230733 970211 0) $
    .split (unitState 5 123 230733 987378 0 .cone false (0)) (InternalStep.mk 214020 987072 0) $
    .split (unitState 5 122 214020 1003785 0 .cone false (0)) (InternalStep.mk 197640 1003725 0) $
    .split (unitState 5 121 197640 1020105 0 .cone false (0)) (InternalStep.mk 181742 1019675 0) $
    .split (unitState 5 120 181742 1035573 0 .cone false (0)) (InternalStep.mk 166134 1035510 0) $
    .split (unitState 5 119 166134 1051118 0 .cone false (0)) (InternalStep.mk 150892 1051096 0) $
    .split (unitState 5 118 150892 1066338 0 .cone false (0)) (InternalStep.mk 136054 1066182 0) $
    .split (unitState 5 117 136054 1081020 0 .cone false (0)) (InternalStep.mk 121563 1080932 0) $
    .split (unitState 5 116 121563 1095423 0 .cone false (0)) (InternalStep.mk 107416 1095391 0) $
    .split (unitState 5 115 107416 1109538 0 .cone false (0)) (InternalStep.mk 93633 1109459 0) $
    .split (unitState 5 114 93633 1123242 0 .cone false (0)) (InternalStep.mk 80199 1123152 0) $
    .split (unitState 5 113 80199 1136586 0 .cone false (0)) (InternalStep.mk 67122 1136430 0) $
    .split (unitState 5 112 67122 1149507 0 .cone false (0)) (InternalStep.mk 54348 1149476 0) $
    .split (unitState 5 111 54348 1162250 0 .cone false (0)) (InternalStep.mk 41958 1162000 0) $
    .split (unitState 5 110 41958 1174390 0 .cone false (0)) (InternalStep.mk 29832 1174374 0) $
    .split (unitState 5 109 29832 1186500 0 .cone false (0)) (InternalStep.mk 18094 1186204 0) $
    .split (unitState 5 108 18094 1197942 0 .cone false (0)) (InternalStep.mk 6615 1197855 0) $
    .terminal (unitState 5 107 6615 1209334 0 .cone false (0)) (.paired 1191186 0 18148)
  right :=
    .split (unitState 161 4 36789 1189432 50 .tangent true (0)) (InternalStep.mk 0 143502 0) $
    .split (unitState 161 3 0 180291 50 .cone true (0)) (InternalStep.mk 0 4401 0) $
    .terminal (unitState 161 2 0 4401 0 .cone true (0)) .square

def root_161_1226372 : RootRecord where
  key := ⟨5, 161, 1226372⟩
  split := ⟨false, 1189433, 36939, unitBlocks 55, (34), 0⟩
  left :=
    .split (unitState 5 160 1189433 36774 55 .enhanced false (34)) (InternalStep.mk 1153192 36664 0) $
    .split (unitState 5 159 1153192 72905 55 .cone false (0)) (InternalStep.mk 1117770 72336 0) $
    .split (unitState 5 158 1117770 107758 0 .cone false (0)) (InternalStep.mk 1082853 107616 0) $
    .split (unitState 5 157 1082853 142533 0 .cone false (0)) (InternalStep.mk 1048603 142307 0) $
    .split (unitState 5 156 1048603 176557 0 .cone false (0)) (InternalStep.mk 1014936 176549 0) $
    .split (unitState 5 155 1014936 210216 0 .cone false (0)) (InternalStep.mk 981956 209981 0) $
    .split (unitState 5 154 981956 242961 0 .cone false (0)) (InternalStep.mk 949564 242861 0) $
    .split (unitState 5 153 949564 275253 0 .cone false (0)) (InternalStep.mk 917847 274911 0) $
    .split (unitState 5 152 917847 306628 0 .cone false (0)) (InternalStep.mk 886654 306613 0) $
    .split (unitState 5 151 886654 337806 0 .cone false (0)) (InternalStep.mk 856170 337352 0) $
    .split (unitState 5 150 856170 367836 0 .cone false (0)) (InternalStep.mk 826230 367568 0) $
    .split (unitState 5 149 826230 397508 0 .cone false (0)) (InternalStep.mk 796852 397324 0) $
    .split (unitState 5 148 796852 426702 0 .cone false (0)) (InternalStep.mk 768009 426679 0) $
    .split (unitState 5 147 768009 455522 0 .cone false (0)) (InternalStep.mk 739851 455034 0) $
    .split (unitState 5 146 739851 483192 0 .cone false (0)) (InternalStep.mk 712188 482964 0) $
    .split (unitState 5 145 712188 510627 0 .cone false (0)) (InternalStep.mk 685154 510097 0) $
    .split (unitState 5 144 685154 537131 0 .cone false (0)) (InternalStep.mk 658548 537068 0) $
    .split (unitState 5 143 658548 563674 0 .cone false (0)) (InternalStep.mk 632489 563576 0) $
    .split (unitState 5 142 632489 589635 0 .cone false (0)) (InternalStep.mk 606979 589465 0) $
    .split (unitState 5 141 606979 614975 0 .cone false (0)) (InternalStep.mk 582048 614585 0) $
    .split (unitState 5 140 582048 639516 0 .cone false (0)) (InternalStep.mk 557543 639485 0) $
    .split (unitState 5 139 557543 663990 0 .cone false (0)) (InternalStep.mk 533621 663666 0) $
    .split (unitState 5 138 533621 687588 0 .cone false (0)) (InternalStep.mk 510186 687324 0) $
    .split (unitState 5 137 510186 710759 0 .cone false (0)) (InternalStep.mk 487309 710245 0) $
    .split (unitState 5 136 487309 733122 0 .cone false (0)) (InternalStep.mk 464814 733029 0) $
    .split (unitState 5 135 464814 755524 0 .cone false (0)) (InternalStep.mk 442827 755324 0) $
    .split (unitState 5 134 442827 777311 0 .cone false (0)) (InternalStep.mk 421296 777183 0) $
    .split (unitState 5 133 421296 798714 0 .cone false (0)) (InternalStep.mk 400330 798198 0) $
    .split (unitState 5 132 400330 819164 0 .cone false (0)) (InternalStep.mk 379698 819150 0) $
    .split (unitState 5 131 379698 839782 0 .cone false (0)) (InternalStep.mk 359595 839469 0) $
    .split (unitState 5 130 359595 859572 0 .cone false (0)) (InternalStep.mk 339911 859370 0) $
    .split (unitState 5 129 339911 879054 0 .cone false (0)) (InternalStep.mk 320694 878746 0) $
    .split (unitState 5 128 320694 897963 0 .cone false (0)) (InternalStep.mk 301856 897872 0) $
    .split (unitState 5 127 301856 916710 0 .cone false (0)) (InternalStep.mk 283464 916544 0) $
    .split (unitState 5 126 283464 934936 0 .cone false (0)) (InternalStep.mk 265482 934812 0) $
    .split (unitState 5 125 265482 952794 0 .cone false (0)) (InternalStep.mk 247900 952726 0) $
    .split (unitState 5 124 247900 970308 0 .cone false (0)) (InternalStep.mk 230733 970211 0) $
    .split (unitState 5 123 230733 987378 0 .cone false (0)) (InternalStep.mk 214020 987072 0) $
    .split (unitState 5 122 214020 1003785 0 .cone false (0)) (InternalStep.mk 197640 1003725 0) $
    .split (unitState 5 121 197640 1020105 0 .cone false (0)) (InternalStep.mk 181742 1019675 0) $
    .split (unitState 5 120 181742 1035573 0 .cone false (0)) (InternalStep.mk 166134 1035510 0) $
    .split (unitState 5 119 166134 1051118 0 .cone false (0)) (InternalStep.mk 150892 1051096 0) $
    .split (unitState 5 118 150892 1066338 0 .cone false (0)) (InternalStep.mk 136054 1066182 0) $
    .split (unitState 5 117 136054 1081020 0 .cone false (0)) (InternalStep.mk 121563 1080932 0) $
    .split (unitState 5 116 121563 1095423 0 .cone false (0)) (InternalStep.mk 107416 1095391 0) $
    .split (unitState 5 115 107416 1109538 0 .cone false (0)) (InternalStep.mk 93633 1109459 0) $
    .split (unitState 5 114 93633 1123242 0 .cone false (0)) (InternalStep.mk 80199 1123152 0) $
    .split (unitState 5 113 80199 1136586 0 .cone false (0)) (InternalStep.mk 67122 1136430 0) $
    .split (unitState 5 112 67122 1149507 0 .cone false (0)) (InternalStep.mk 54348 1149476 0) $
    .split (unitState 5 111 54348 1162250 0 .cone false (0)) (InternalStep.mk 41958 1162000 0) $
    .split (unitState 5 110 41958 1174390 0 .cone false (0)) (InternalStep.mk 29832 1174374 0) $
    .split (unitState 5 109 29832 1186500 0 .cone false (0)) (InternalStep.mk 18094 1186204 0) $
    .split (unitState 5 108 18094 1197942 0 .cone false (0)) (InternalStep.mk 6615 1197855 0) $
    .terminal (unitState 5 107 6615 1209334 0 .cone false (0)) (.paired 1191186 0 18148)
  right :=
    .split (unitState 161 4 36774 1189433 55 .tangent true (0)) (InternalStep.mk 0 143502 0) $
    .split (unitState 161 3 0 180276 55 .cone true (0)) (InternalStep.mk 0 4401 0) $
    .terminal (unitState 161 2 0 4401 0 .cone true (0)) .square

def root_162_1256428 : RootRecord where
  key := ⟨5, 162, 1256428⟩
  split := ⟨false, 1218810, 37618, unitBlocks 237, (-585), 0⟩
  left :=
    .split (unitState 5 161 1218810 36907 237 .enhanced false (-585)) (InternalStep.mk 1181901 36792 0) $
    .split (unitState 5 160 1181901 73701 237 .cone false (0)) (InternalStep.mk 1145832 73617 0) $
    .split (unitState 5 159 1145832 109686 0 .cone false (0)) (InternalStep.mk 1110297 109400 0) $
    .split (unitState 5 158 1110297 144935 0 .cone false (0)) (InternalStep.mk 1075348 144919 0) $
    .split (unitState 5 157 1075348 179868 0 .cone false (0)) (InternalStep.mk 1041067 179764 0) $
    .split (unitState 5 156 1041067 214045 0 .cone false (0)) (InternalStep.mk 1007409 214000 0) $
    .split (unitState 5 155 1007409 247658 0 .cone false (0)) (InternalStep.mk 974516 247076 0) $
    .split (unitState 5 154 974516 279969 0 .cone false (0)) (InternalStep.mk 942172 279677 0) $
    .split (unitState 5 153 942172 312021 0 .cone false (0)) (InternalStep.mk 910503 311487 0) $
    .split (unitState 5 152 910503 343156 0 .cone false (0)) (InternalStep.mk 879320 343100 0) $
    .split (unitState 5 151 879320 374283 0 .cone false (0)) (InternalStep.mk 848771 374086 0) $
    .split (unitState 5 150 848771 404635 0 .cone false (0)) (InternalStep.mk 818805 404469 0) $
    .split (unitState 5 149 818805 434435 0 .cone false (0)) (InternalStep.mk 789402 434349 0) $
    .split (unitState 5 148 789402 463752 0 .cone false (0)) (InternalStep.mk 760572 463676 0) $
    .split (unitState 5 147 760572 492506 0 .cone false (0)) (InternalStep.mk 732354 492255 0) $
    .split (unitState 5 146 732354 520473 0 .cone false (0)) (InternalStep.mk 704669 520331 0) $
    .split (unitState 5 145 704669 548016 0 .cone false (0)) (InternalStep.mk 677614 547568 0) $
    .split (unitState 5 144 677614 574623 0 .cone false (0)) (InternalStep.mk 651024 574495 0) $
    .split (unitState 5 143 651024 601085 0 .cone false (0)) (InternalStep.mk 625053 600636 0) $
    .split (unitState 5 142 625053 626607 0 .cone false (0)) (InternalStep.mk 599524 626511 0) $
    .split (unitState 5 141 599524 652040 0 .cone false (0)) (InternalStep.mk 574575 651720 0) $
    .split (unitState 5 140 574575 676669 0 .cone false (0)) (InternalStep.mk 550088 676565 0) $
    .split (unitState 5 139 550088 701052 0 .cone false (0)) (InternalStep.mk 526115 700929 0) $
    .split (unitState 5 138 526115 724902 0 .cone false (0)) (InternalStep.mk 502665 724696 0) $
    .split (unitState 5 137 502665 748146 0 .cone false (0)) (InternalStep.mk 479774 747686 0) $
    .split (unitState 5 136 479774 770577 0 .cone false (0)) (InternalStep.mk 457266 770534 0) $
    .split (unitState 5 135 457266 793042 0 .cone false (0)) (InternalStep.mk 435267 792888 0) $
    .split (unitState 5 134 435267 814887 0 .cone false (0)) (InternalStep.mk 413725 814801 0) $
    .split (unitState 5 133 413725 836343 0 .cone false (0)) (InternalStep.mk 392749 835865 0) $
    .split (unitState 5 132 392749 856841 0 .cone false (0)) (InternalStep.mk 372141 856730 0) $
    .split (unitState 5 131 372141 877338 0 .cone false (0)) (InternalStep.mk 351997 877186 0) $
    .split (unitState 5 130 351997 897330 0 .cone false (0)) (InternalStep.mk 332306 897154 0) $
    .split (unitState 5 129 332306 916845 0 .cone false (0)) (InternalStep.mk 313083 916559 0) $
    .split (unitState 5 128 313083 935782 0 .cone false (0)) (InternalStep.mk 294240 935709 0) $
    .split (unitState 5 127 294240 954552 0 .cone false (0)) (InternalStep.mk 275844 954400 0) $
    .split (unitState 5 126 275844 972796 0 .cone false (0)) (InternalStep.mk 257859 972682 0) $
    .split (unitState 5 125 257859 990667 0 .cone false (0)) (InternalStep.mk 240275 990605 0) $
    .split (unitState 5 124 240275 1008189 0 .cone false (0)) (InternalStep.mk 223107 1008094 0) $
    .split (unitState 5 123 223107 1025262 0 .cone false (0)) (InternalStep.mk 206394 1024954 0) $
    .split (unitState 5 122 206394 1041667 0 .cone false (0)) (InternalStep.mk 190015 1041601 0) $
    .split (unitState 5 121 190015 1057980 0 .cone false (0)) (InternalStep.mk 174119 1057540 0) $
    .split (unitState 5 120 174119 1073436 0 .cone false (0)) (InternalStep.mk 158514 1073359 0) $
    .split (unitState 5 119 158514 1088964 0 .cone false (0)) (InternalStep.mk 143276 1088924 0) $
    .split (unitState 5 118 143276 1104162 0 .cone false (0)) (InternalStep.mk 128443 1103984 0) $
    .split (unitState 5 117 128443 1118817 0 .cone false (0)) (InternalStep.mk 113958 1118703 0) $
    .split (unitState 5 116 113958 1133188 0 .cone false (0)) (InternalStep.mk 99818 1133126 0) $
    .split (unitState 5 115 99818 1147266 0 .cone false (0)) (InternalStep.mk 86043 1147153 0) $
    .split (unitState 5 114 86043 1160928 0 .cone false (0)) (InternalStep.mk 72618 1160800 0) $
    .split (unitState 5 113 72618 1174225 0 .cone false (0)) (InternalStep.mk 59551 1174027 0) $
    .split (unitState 5 112 59551 1187094 0 .cone false (0)) (InternalStep.mk 46788 1187017 0) $
    .split (unitState 5 111 46788 1199780 0 .cone false (0)) (InternalStep.mk 34410 1199480 0) $
    .split (unitState 5 110 34410 1211858 0 .cone false (0)) (InternalStep.mk 22297 1211788 0) $
    .split (unitState 5 109 22297 1223901 0 .cone false (0)) (InternalStep.mk 10573 1223547 0) $
    .terminal (unitState 5 108 10573 1235271 0 .cone false (0)) (.paired 1231591 0 3680)
  right :=
    .split (unitState 162 4 36907 1218810 237 .tangent true (0)) (InternalStep.mk 2 145923 0) $
    .split (unitState 162 3 2 182828 237 .cone true (0)) (InternalStep.mk 1 4346 0) $
    .terminal (unitState 162 2 1 4347 0 .cone true (0)) .square

def root_162_1256429 : RootRecord where
  key := ⟨5, 162, 1256429⟩
  split := ⟨false, 1218811, 37618, unitBlocks 242, (226), 0⟩
  left :=
    .split (unitState 5 161 1218811 36892 242 .enhanced false (226)) (InternalStep.mk 1181901 36776 0) $
    .split (unitState 5 160 1181901 73686 242 .cone false (0)) (InternalStep.mk 1145832 73617 0) $
    .split (unitState 5 159 1145832 109686 0 .cone false (0)) (InternalStep.mk 1110297 109400 0) $
    .split (unitState 5 158 1110297 144935 0 .cone false (0)) (InternalStep.mk 1075348 144919 0) $
    .split (unitState 5 157 1075348 179868 0 .cone false (0)) (InternalStep.mk 1041067 179764 0) $
    .split (unitState 5 156 1041067 214045 0 .cone false (0)) (InternalStep.mk 1007409 214000 0) $
    .split (unitState 5 155 1007409 247658 0 .cone false (0)) (InternalStep.mk 974516 247076 0) $
    .split (unitState 5 154 974516 279969 0 .cone false (0)) (InternalStep.mk 942172 279677 0) $
    .split (unitState 5 153 942172 312021 0 .cone false (0)) (InternalStep.mk 910503 311487 0) $
    .split (unitState 5 152 910503 343156 0 .cone false (0)) (InternalStep.mk 879320 343100 0) $
    .split (unitState 5 151 879320 374283 0 .cone false (0)) (InternalStep.mk 848771 374086 0) $
    .split (unitState 5 150 848771 404635 0 .cone false (0)) (InternalStep.mk 818805 404469 0) $
    .split (unitState 5 149 818805 434435 0 .cone false (0)) (InternalStep.mk 789402 434349 0) $
    .split (unitState 5 148 789402 463752 0 .cone false (0)) (InternalStep.mk 760572 463676 0) $
    .split (unitState 5 147 760572 492506 0 .cone false (0)) (InternalStep.mk 732354 492255 0) $
    .split (unitState 5 146 732354 520473 0 .cone false (0)) (InternalStep.mk 704669 520331 0) $
    .split (unitState 5 145 704669 548016 0 .cone false (0)) (InternalStep.mk 677614 547568 0) $
    .split (unitState 5 144 677614 574623 0 .cone false (0)) (InternalStep.mk 651024 574495 0) $
    .split (unitState 5 143 651024 601085 0 .cone false (0)) (InternalStep.mk 625053 600636 0) $
    .split (unitState 5 142 625053 626607 0 .cone false (0)) (InternalStep.mk 599524 626511 0) $
    .split (unitState 5 141 599524 652040 0 .cone false (0)) (InternalStep.mk 574575 651720 0) $
    .split (unitState 5 140 574575 676669 0 .cone false (0)) (InternalStep.mk 550088 676565 0) $
    .split (unitState 5 139 550088 701052 0 .cone false (0)) (InternalStep.mk 526115 700929 0) $
    .split (unitState 5 138 526115 724902 0 .cone false (0)) (InternalStep.mk 502665 724696 0) $
    .split (unitState 5 137 502665 748146 0 .cone false (0)) (InternalStep.mk 479774 747686 0) $
    .split (unitState 5 136 479774 770577 0 .cone false (0)) (InternalStep.mk 457266 770534 0) $
    .split (unitState 5 135 457266 793042 0 .cone false (0)) (InternalStep.mk 435267 792888 0) $
    .split (unitState 5 134 435267 814887 0 .cone false (0)) (InternalStep.mk 413725 814801 0) $
    .split (unitState 5 133 413725 836343 0 .cone false (0)) (InternalStep.mk 392749 835865 0) $
    .split (unitState 5 132 392749 856841 0 .cone false (0)) (InternalStep.mk 372141 856730 0) $
    .split (unitState 5 131 372141 877338 0 .cone false (0)) (InternalStep.mk 351997 877186 0) $
    .split (unitState 5 130 351997 897330 0 .cone false (0)) (InternalStep.mk 332306 897154 0) $
    .split (unitState 5 129 332306 916845 0 .cone false (0)) (InternalStep.mk 313083 916559 0) $
    .split (unitState 5 128 313083 935782 0 .cone false (0)) (InternalStep.mk 294240 935709 0) $
    .split (unitState 5 127 294240 954552 0 .cone false (0)) (InternalStep.mk 275844 954400 0) $
    .split (unitState 5 126 275844 972796 0 .cone false (0)) (InternalStep.mk 257859 972682 0) $
    .split (unitState 5 125 257859 990667 0 .cone false (0)) (InternalStep.mk 240275 990605 0) $
    .split (unitState 5 124 240275 1008189 0 .cone false (0)) (InternalStep.mk 223107 1008094 0) $
    .split (unitState 5 123 223107 1025262 0 .cone false (0)) (InternalStep.mk 206394 1024954 0) $
    .split (unitState 5 122 206394 1041667 0 .cone false (0)) (InternalStep.mk 190015 1041601 0) $
    .split (unitState 5 121 190015 1057980 0 .cone false (0)) (InternalStep.mk 174119 1057540 0) $
    .split (unitState 5 120 174119 1073436 0 .cone false (0)) (InternalStep.mk 158514 1073359 0) $
    .split (unitState 5 119 158514 1088964 0 .cone false (0)) (InternalStep.mk 143276 1088924 0) $
    .split (unitState 5 118 143276 1104162 0 .cone false (0)) (InternalStep.mk 128443 1103984 0) $
    .split (unitState 5 117 128443 1118817 0 .cone false (0)) (InternalStep.mk 113958 1118703 0) $
    .split (unitState 5 116 113958 1133188 0 .cone false (0)) (InternalStep.mk 99818 1133126 0) $
    .split (unitState 5 115 99818 1147266 0 .cone false (0)) (InternalStep.mk 86043 1147153 0) $
    .split (unitState 5 114 86043 1160928 0 .cone false (0)) (InternalStep.mk 72618 1160800 0) $
    .split (unitState 5 113 72618 1174225 0 .cone false (0)) (InternalStep.mk 59551 1174027 0) $
    .split (unitState 5 112 59551 1187094 0 .cone false (0)) (InternalStep.mk 46788 1187017 0) $
    .split (unitState 5 111 46788 1199780 0 .cone false (0)) (InternalStep.mk 34410 1199480 0) $
    .split (unitState 5 110 34410 1211858 0 .cone false (0)) (InternalStep.mk 22297 1211788 0) $
    .split (unitState 5 109 22297 1223901 0 .cone false (0)) (InternalStep.mk 10573 1223547 0) $
    .terminal (unitState 5 108 10573 1235271 0 .cone false (0)) (.paired 1231591 0 3680)
  right :=
    .split (unitState 162 4 36892 1218811 242 .tangent true (0)) (InternalStep.mk 2 145923 0) $
    .split (unitState 162 3 2 182813 242 .cone true (0)) (InternalStep.mk 1 4346 0) $
    .terminal (unitState 162 2 1 4347 0 .cone true (0)) .square

def root_163_1287034 : RootRecord where
  key := ⟨5, 163, 1287034⟩
  split := ⟨false, 1248729, 38305, unitBlocks 255, (-504), 0⟩
  left :=
    .split (unitState 5 162 1248729 37540 255 .enhanced false (-504)) (InternalStep.mk 1211193 37219 0) $
    .split (unitState 5 161 1211193 74755 255 .cone false (0)) (InternalStep.mk 1174495 74560 0) $
    .split (unitState 5 160 1174495 111258 0 .cone false (0)) (InternalStep.mk 1138232 111233 0) $
    .split (unitState 5 159 1138232 147496 0 .cone false (0)) (InternalStep.mk 1102665 147336 0) $
    .split (unitState 5 158 1102665 182903 0 .cone false (0)) (InternalStep.mk 1067764 182695 0) $
    .split (unitState 5 157 1067764 217596 0 .cone false (0)) (InternalStep.mk 1033531 217300 0) $
    .split (unitState 5 156 1033531 251533 0 .cone false (0)) (InternalStep.mk 999882 251451 0) $
    .split (unitState 5 155 999882 285100 0 .cone false (0)) (InternalStep.mk 966921 284787 0) $
    .split (unitState 5 154 966921 317748 0 .cone false (0)) (InternalStep.mk 934549 317566 0) $
    .split (unitState 5 153 934549 349938 0 .cone false (0)) (InternalStep.mk 902853 349510 0) $
    .split (unitState 5 152 902853 381206 0 .cone false (0)) (InternalStep.mk 871682 381101 0) $
    .split (unitState 5 151 871682 412272 0 .cone false (0)) (InternalStep.mk 841221 411724 0) $
    .split (unitState 5 150 841221 442185 0 .cone false (0)) (InternalStep.mk 811230 442117 0) $
    .split (unitState 5 149 811230 472108 0 .cone false (0)) (InternalStep.mk 781952 471524 0) $
    .split (unitState 5 148 781952 500802 0 .cone false (0)) (InternalStep.mk 753135 500673 0) $
    .split (unitState 5 147 753135 529490 0 .cone false (0)) (InternalStep.mk 724857 529476 0) $
    .split (unitState 5 146 724857 557754 0 .cone false (0)) (InternalStep.mk 697150 557698 0) $
    .split (unitState 5 145 697150 585405 0 .cone false (0)) (InternalStep.mk 670074 585039 0) $
    .split (unitState 5 144 670074 612115 0 .cone false (0)) (InternalStep.mk 643464 612065 0) $
    .split (unitState 5 143 643464 638675 0 .cone false (0)) (InternalStep.mk 617474 638300 0) $
    .split (unitState 5 142 617474 664290 0 .cone false (0)) (InternalStep.mk 591927 664264 0) $
    .split (unitState 5 141 591927 689811 0 .cone false (0)) (InternalStep.mk 566961 689557 0) $
    .split (unitState 5 140 566961 714523 0 .cone false (0)) (InternalStep.mk 542458 714481 0) $
    .split (unitState 5 139 542458 738984 0 .cone false (0)) (InternalStep.mk 518470 738919 0) $
    .split (unitState 5 138 518470 762907 0 .cone false (0)) (InternalStep.mk 495006 762755 0) $
    .split (unitState 5 137 495006 786219 0 .cone false (0)) (InternalStep.mk 472102 785809 0) $
    .split (unitState 5 136 472102 808713 0 .cone false (0)) (InternalStep.mk 449616 808581 0) $
    .split (unitState 5 135 449616 831067 0 .cone false (0)) (InternalStep.mk 427707 830554 0) $
    .split (unitState 5 134 427707 852463 0 .cone false (0)) (InternalStep.mk 406154 852419 0) $
    .split (unitState 5 133 406154 873972 0 .cone false (0)) (InternalStep.mk 385168 873532 0) $
    .split (unitState 5 132 385168 894518 0 .cone false (0)) (InternalStep.mk 364551 894441 0) $
    .split (unitState 5 131 364551 915058 0 .cone false (0)) (InternalStep.mk 344399 914936 0) $
    .split (unitState 5 130 344399 935088 0 .cone false (0)) (InternalStep.mk 324701 934938 0) $
    .split (unitState 5 129 324701 954636 0 .cone false (0)) (InternalStep.mk 305472 954372 0) $
    .split (unitState 5 128 305472 973601 0 .cone false (0)) (InternalStep.mk 286624 973546 0) $
    .split (unitState 5 127 286624 992394 0 .cone false (0)) (InternalStep.mk 268224 992256 0) $
    .split (unitState 5 126 268224 1010656 0 .cone false (0)) (InternalStep.mk 250236 1010552 0) $
    .split (unitState 5 125 250236 1028540 0 .cone false (0)) (InternalStep.mk 232650 1028484 0) $
    .split (unitState 5 124 232650 1046070 0 .cone false (0)) (InternalStep.mk 215481 1045977 0) $
    .split (unitState 5 123 215481 1063146 0 .cone false (0)) (InternalStep.mk 198768 1062836 0) $
    .split (unitState 5 122 198768 1079549 0 .cone false (0)) (InternalStep.mk 182390 1079477 0) $
    .split (unitState 5 121 182390 1095855 0 .cone false (0)) (InternalStep.mk 166496 1095405 0) $
    .split (unitState 5 120 166496 1111299 0 .cone false (0)) (InternalStep.mk 150894 1111208 0) $
    .split (unitState 5 119 150894 1126810 0 .cone false (0)) (InternalStep.mk 135660 1126752 0) $
    .split (unitState 5 118 135660 1141986 0 .cone false (0)) (InternalStep.mk 120832 1141786 0) $
    .split (unitState 5 117 120832 1156614 0 .cone false (0)) (InternalStep.mk 106353 1156474 0) $
    .split (unitState 5 116 106353 1170953 0 .cone false (0)) (InternalStep.mk 92220 1170861 0) $
    .split (unitState 5 115 92220 1184994 0 .cone false (0)) (InternalStep.mk 78453 1184847 0) $
    .split (unitState 5 114 78453 1198614 0 .cone false (0)) (InternalStep.mk 65037 1198448 0) $
    .split (unitState 5 113 65037 1211864 0 .cone false (0)) (InternalStep.mk 51980 1211624 0) $
    .split (unitState 5 112 51980 1224681 0 .cone false (0)) (InternalStep.mk 39200 1224669 0) $
    .split (unitState 5 111 39200 1237449 0 .cone false (0)) (InternalStep.mk 26751 1237428 0) $
    .split (unitState 5 110 26751 1249877 0 .cone false (0)) (InternalStep.mk 14652 1249749 0) $
    .split (unitState 5 109 14652 1261848 0 .cone false (0)) (InternalStep.mk 2943 1261432 0) $
    .terminal (unitState 5 108 2943 1273141 0 .cone false (0)) (.paired 1239221 0 33920)
  right :=
    .split (unitState 163 4 37540 1248729 255 .tangent true (0)) (InternalStep.mk 0 148860 0) $
    .split (unitState 163 3 0 186400 255 .cone true (0)) (InternalStep.mk 0 4510 0) $
    .terminal (unitState 163 2 0 4510 0 .cone true (0)) .square

def records21 : List RootRecord := [root_159_1167880, root_160_1196857, root_160_1196858, root_161_1226371, root_161_1226372, root_162_1256428, root_162_1256429, root_163_1287034]

set_option maxHeartbeats 6000000 in
private theorem records21_checked_impl : records21.all RootRecord.degreeFiveChecked = true := by decide +kernel

theorem records21_checked : records21.all RootRecord.degreeFiveChecked = true := records21_checked_impl

end
end BDD.GeneralDegree.DegreeFive.Bridge
