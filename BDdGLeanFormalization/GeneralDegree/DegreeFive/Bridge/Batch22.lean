module

public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Support

import all Mathlib.Data.List.Sort

namespace BDD.GeneralDegree.DegreeFive.Bridge

@[expose] public section
open UnitTransfer

set_option maxRecDepth 8192

def root_163_1287035 : RootRecord where
  key := ⟨5, 163, 1287035⟩
  split := ⟨false, 1248730, 38305, unitBlocks 260, (312), 0⟩
  left :=
    .split (unitState 5 162 1248730 37525 260 .enhanced false (312)) (InternalStep.mk 1211112 37525 0) $
    .split (unitState 5 161 1211112 75143 260 .cone false (0)) (InternalStep.mk 1174495 74641 0) $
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
    .split (unitState 163 4 37525 1248730 260 .tangent true (0)) (InternalStep.mk 0 148860 0) $
    .split (unitState 163 3 0 186385 260 .cone true (0)) (InternalStep.mk 0 4510 0) $
    .terminal (unitState 163 2 0 4510 0 .cone true (0)) .square

def root_164_1318196 : RootRecord where
  key := ⟨5, 164, 1318196⟩
  split := ⟨false, 1279196, 39000, unitBlocks 70, (-242), 0⟩
  left :=
    .split (unitState 5 163 1279196 38790 70 .enhanced false (-242)) (InternalStep.mk 1240919 38681 0) $
    .split (unitState 5 162 1240919 76958 70 .cone false (0)) (InternalStep.mk 1203417 76706 0) $
    .split (unitState 5 161 1203417 114208 0 .cone false (0)) (InternalStep.mk 1166606 113696 0) $
    .split (unitState 5 160 1166606 150507 0 .cone false (0)) (InternalStep.mk 1130352 150445 0) $
    .split (unitState 5 159 1130352 186699 0 .cone false (0)) (InternalStep.mk 1094874 186184 0) $
    .split (unitState 5 158 1094874 221662 0 .cone false (0)) (InternalStep.mk 1059943 221572 0) $
    .split (unitState 5 157 1059943 256503 0 .cone false (0)) (InternalStep.mk 1025681 256321 0) $
    .split (unitState 5 156 1025681 290583 0 .cone false (0)) (InternalStep.mk 992043 290456 0) $
    .split (unitState 5 155 992043 324094 0 .cone false (0)) (InternalStep.mk 959016 324042 0) $
    .split (unitState 5 154 959016 357069 0 .cone false (0)) (InternalStep.mk 926618 356989 0) $
    .split (unitState 5 153 926618 389387 0 .cone false (0)) (InternalStep.mk 894897 389057 0) $
    .split (unitState 5 152 894897 420778 0 .cone false (0)) (InternalStep.mk 863702 420767 0) $
    .split (unitState 5 151 863702 451962 0 .cone false (0)) (InternalStep.mk 833218 451504 0) $
    .split (unitState 5 150 833218 481988 0 .cone false (0)) (InternalStep.mk 803280 481708 0) $
    .split (unitState 5 149 803280 511646 0 .cone false (0)) (InternalStep.mk 773906 511442 0) $
    .split (unitState 5 148 773906 540816 0 .cone false (0)) (InternalStep.mk 745069 540765 0) $
    .split (unitState 5 147 745069 569602 0 .cone false (0)) (InternalStep.mk 716919 569078 0) $
    .split (unitState 5 146 716919 597228 0 .cone false (0)) (InternalStep.mk 689266 596956 0) $
    .split (unitState 5 145 689266 624609 0 .cone false (0)) (InternalStep.mk 662099 624603 0) $
    .split (unitState 5 144 662099 651770 0 .cone false (0)) (InternalStep.mk 635508 651643 0) $
    .split (unitState 5 143 635508 678234 0 .cone false (0)) (InternalStep.mk 609466 678064 0) $
    .split (unitState 5 142 609466 704106 0 .cone false (0)) (InternalStep.mk 583975 703856 0) $
    .split (unitState 5 141 583975 729347 0 .cone false (0)) (InternalStep.mk 559065 728869 0) $
    .split (unitState 5 140 559065 753779 0 .cone false (0)) (InternalStep.mk 534583 753652 0) $
    .split (unitState 5 139 534583 778134 0 .cone false (0)) (InternalStep.mk 510686 777706 0) $
    .split (unitState 5 138 510686 801603 0 .cone false (0)) (InternalStep.mk 487209 801501 0) $
    .split (unitState 5 137 487209 824978 0 .cone false (0)) (InternalStep.mk 464293 824614 0) $
    .split (unitState 5 136 464293 847530 0 .cone false (0)) (InternalStep.mk 441796 847440 0) $
    .split (unitState 5 135 441796 869937 0 .cone false (0)) (InternalStep.mk 419877 869462 0) $
    .split (unitState 5 134 419877 891381 0 .cone false (0)) (InternalStep.mk 398315 891371 0) $
    .split (unitState 5 133 398315 912933 0 .cone false (0)) (InternalStep.mk 377321 912523 0) $
    .split (unitState 5 132 377321 933517 0 .cone false (0)) (InternalStep.mk 356697 933466 0) $
    .split (unitState 5 131 356697 954090 0 .cone false (0)) (InternalStep.mk 336539 953990 0) $
    .split (unitState 5 130 336539 974148 0 .cone false (0)) (InternalStep.mk 316836 974016 0) $
    .split (unitState 5 129 316836 993719 0 .cone false (0)) (InternalStep.mk 297603 993469 0) $
    .split (unitState 5 128 297603 1012702 0 .cone false (0)) (InternalStep.mk 278752 1012657 0) $
    .split (unitState 5 127 278752 1031508 0 .cone false (0)) (InternalStep.mk 260350 1031376 0) $
    .split (unitState 5 126 260350 1049778 0 .cone false (0)) (InternalStep.mk 242361 1049676 0) $
    .split (unitState 5 125 242361 1067665 0 .cone false (0)) (InternalStep.mk 224775 1067607 0) $
    .split (unitState 5 124 224775 1085193 0 .cone false (0)) (InternalStep.mk 207607 1085094 0) $
    .split (unitState 5 123 207607 1102262 0 .cone false (0)) (InternalStep.mk 190896 1101942 0) $
    .split (unitState 5 122 190896 1118653 0 .cone false (0)) (InternalStep.mk 174521 1118567 0) $
    .split (unitState 5 121 174521 1134942 0 .cone false (0)) (InternalStep.mk 158631 1134474 0) $
    .split (unitState 5 120 158631 1150364 0 .cone false (0)) (InternalStep.mk 143034 1150251 0) $
    .split (unitState 5 119 143034 1165848 0 .cone false (0)) (InternalStep.mk 127806 1165764 0) $
    .split (unitState 5 118 127806 1180992 0 .cone false (0)) (InternalStep.mk 112985 1180762 0) $
    .split (unitState 5 117 112985 1195583 0 .cone false (0)) (InternalStep.mk 98514 1195409 0) $
    .split (unitState 5 116 98514 1209880 0 .cone false (0)) (InternalStep.mk 84361 1209865 0) $
    .split (unitState 5 115 84361 1224018 0 .cone false (0)) (InternalStep.mk 70633 1223714 0) $
    .split (unitState 5 114 70633 1237442 0 .cone false (0)) (InternalStep.mk 57228 1237230 0) $
    .split (unitState 5 113 57228 1250635 0 .cone false (0)) (InternalStep.mk 44183 1250345 0) $
    .split (unitState 5 112 44183 1263390 0 .cone false (0)) (InternalStep.mk 31416 1263324 0) $
    .split (unitState 5 111 31416 1276091 0 .cone false (0)) (InternalStep.mk 18981 1276012 0) $
    .split (unitState 5 110 18981 1288447 0 .cone false (0)) (InternalStep.mk 6897 1288257 0) $
    .terminal (unitState 5 109 6897 1300341 0 .cone false (0)) (.paired 1280851 0 19490)
  right :=
    .split (unitState 164 4 38790 1279196 70 .tangent true (0)) (InternalStep.mk 3 151222 0) $
    .split (unitState 164 3 3 190009 70 .cone true (0)) (InternalStep.mk 0 4562 0) $
    .terminal (unitState 164 2 0 4565 0 .cone true (0)) .square

def root_164_1318197 : RootRecord where
  key := ⟨5, 164, 1318197⟩
  split := ⟨false, 1279197, 39000, unitBlocks 75, (579), 0⟩
  left :=
    .split (unitState 5 163 1279197 38775 75 .enhanced false (579)) (InternalStep.mk 1240919 38665 0) $
    .split (unitState 5 162 1240919 76943 75 .cone false (0)) (InternalStep.mk 1203417 76706 0) $
    .split (unitState 5 161 1203417 114208 0 .cone false (0)) (InternalStep.mk 1166606 113696 0) $
    .split (unitState 5 160 1166606 150507 0 .cone false (0)) (InternalStep.mk 1130352 150445 0) $
    .split (unitState 5 159 1130352 186699 0 .cone false (0)) (InternalStep.mk 1094874 186184 0) $
    .split (unitState 5 158 1094874 221662 0 .cone false (0)) (InternalStep.mk 1059943 221572 0) $
    .split (unitState 5 157 1059943 256503 0 .cone false (0)) (InternalStep.mk 1025681 256321 0) $
    .split (unitState 5 156 1025681 290583 0 .cone false (0)) (InternalStep.mk 992043 290456 0) $
    .split (unitState 5 155 992043 324094 0 .cone false (0)) (InternalStep.mk 959016 324042 0) $
    .split (unitState 5 154 959016 357069 0 .cone false (0)) (InternalStep.mk 926618 356989 0) $
    .split (unitState 5 153 926618 389387 0 .cone false (0)) (InternalStep.mk 894897 389057 0) $
    .split (unitState 5 152 894897 420778 0 .cone false (0)) (InternalStep.mk 863702 420767 0) $
    .split (unitState 5 151 863702 451962 0 .cone false (0)) (InternalStep.mk 833218 451504 0) $
    .split (unitState 5 150 833218 481988 0 .cone false (0)) (InternalStep.mk 803280 481708 0) $
    .split (unitState 5 149 803280 511646 0 .cone false (0)) (InternalStep.mk 773906 511442 0) $
    .split (unitState 5 148 773906 540816 0 .cone false (0)) (InternalStep.mk 745069 540765 0) $
    .split (unitState 5 147 745069 569602 0 .cone false (0)) (InternalStep.mk 716919 569078 0) $
    .split (unitState 5 146 716919 597228 0 .cone false (0)) (InternalStep.mk 689266 596956 0) $
    .split (unitState 5 145 689266 624609 0 .cone false (0)) (InternalStep.mk 662099 624603 0) $
    .split (unitState 5 144 662099 651770 0 .cone false (0)) (InternalStep.mk 635508 651643 0) $
    .split (unitState 5 143 635508 678234 0 .cone false (0)) (InternalStep.mk 609466 678064 0) $
    .split (unitState 5 142 609466 704106 0 .cone false (0)) (InternalStep.mk 583975 703856 0) $
    .split (unitState 5 141 583975 729347 0 .cone false (0)) (InternalStep.mk 559065 728869 0) $
    .split (unitState 5 140 559065 753779 0 .cone false (0)) (InternalStep.mk 534583 753652 0) $
    .split (unitState 5 139 534583 778134 0 .cone false (0)) (InternalStep.mk 510686 777706 0) $
    .split (unitState 5 138 510686 801603 0 .cone false (0)) (InternalStep.mk 487209 801501 0) $
    .split (unitState 5 137 487209 824978 0 .cone false (0)) (InternalStep.mk 464293 824614 0) $
    .split (unitState 5 136 464293 847530 0 .cone false (0)) (InternalStep.mk 441796 847440 0) $
    .split (unitState 5 135 441796 869937 0 .cone false (0)) (InternalStep.mk 419877 869462 0) $
    .split (unitState 5 134 419877 891381 0 .cone false (0)) (InternalStep.mk 398315 891371 0) $
    .split (unitState 5 133 398315 912933 0 .cone false (0)) (InternalStep.mk 377321 912523 0) $
    .split (unitState 5 132 377321 933517 0 .cone false (0)) (InternalStep.mk 356697 933466 0) $
    .split (unitState 5 131 356697 954090 0 .cone false (0)) (InternalStep.mk 336539 953990 0) $
    .split (unitState 5 130 336539 974148 0 .cone false (0)) (InternalStep.mk 316836 974016 0) $
    .split (unitState 5 129 316836 993719 0 .cone false (0)) (InternalStep.mk 297603 993469 0) $
    .split (unitState 5 128 297603 1012702 0 .cone false (0)) (InternalStep.mk 278752 1012657 0) $
    .split (unitState 5 127 278752 1031508 0 .cone false (0)) (InternalStep.mk 260350 1031376 0) $
    .split (unitState 5 126 260350 1049778 0 .cone false (0)) (InternalStep.mk 242361 1049676 0) $
    .split (unitState 5 125 242361 1067665 0 .cone false (0)) (InternalStep.mk 224775 1067607 0) $
    .split (unitState 5 124 224775 1085193 0 .cone false (0)) (InternalStep.mk 207607 1085094 0) $
    .split (unitState 5 123 207607 1102262 0 .cone false (0)) (InternalStep.mk 190896 1101942 0) $
    .split (unitState 5 122 190896 1118653 0 .cone false (0)) (InternalStep.mk 174521 1118567 0) $
    .split (unitState 5 121 174521 1134942 0 .cone false (0)) (InternalStep.mk 158631 1134474 0) $
    .split (unitState 5 120 158631 1150364 0 .cone false (0)) (InternalStep.mk 143034 1150251 0) $
    .split (unitState 5 119 143034 1165848 0 .cone false (0)) (InternalStep.mk 127806 1165764 0) $
    .split (unitState 5 118 127806 1180992 0 .cone false (0)) (InternalStep.mk 112985 1180762 0) $
    .split (unitState 5 117 112985 1195583 0 .cone false (0)) (InternalStep.mk 98514 1195409 0) $
    .split (unitState 5 116 98514 1209880 0 .cone false (0)) (InternalStep.mk 84361 1209865 0) $
    .split (unitState 5 115 84361 1224018 0 .cone false (0)) (InternalStep.mk 70633 1223714 0) $
    .split (unitState 5 114 70633 1237442 0 .cone false (0)) (InternalStep.mk 57228 1237230 0) $
    .split (unitState 5 113 57228 1250635 0 .cone false (0)) (InternalStep.mk 44183 1250345 0) $
    .split (unitState 5 112 44183 1263390 0 .cone false (0)) (InternalStep.mk 31416 1263324 0) $
    .split (unitState 5 111 31416 1276091 0 .cone false (0)) (InternalStep.mk 18981 1276012 0) $
    .split (unitState 5 110 18981 1288447 0 .cone false (0)) (InternalStep.mk 6897 1288257 0) $
    .terminal (unitState 5 109 6897 1300341 0 .cone false (0)) (.paired 1280851 0 19490)
  right :=
    .split (unitState 164 4 38775 1279197 75 .tangent true (0)) (InternalStep.mk 3 151222 0) $
    .split (unitState 164 3 3 189994 75 .cone true (0)) (InternalStep.mk 0 4562 0) $
    .terminal (unitState 164 2 0 4565 0 .cone true (0)) .square

def root_165_1349920 : RootRecord where
  key := ⟨5, 165, 1349920⟩
  split := ⟨false, 1310216, 39704, unitBlocks 298, (-364), 0⟩
  left :=
    .split (unitState 5 164 1310216 38810 298 .enhanced false (-364)) (InternalStep.mk 1271246 38694 0) $
    .split (unitState 5 163 1271246 77664 298 .cone false (0)) (InternalStep.mk 1233258 77297 0) $
    .split (unitState 5 162 1233258 115285 0 .cone false (0)) (InternalStep.mk 1195641 115279 0) $
    .split (unitState 5 161 1195641 152896 0 .cone false (0)) (InternalStep.mk 1158717 152832 0) $
    .split (unitState 5 160 1158717 189756 0 .cone false (0)) (InternalStep.mk 1122472 189657 0) $
    .split (unitState 5 159 1122472 225902 0 .cone false (0)) (InternalStep.mk 1086924 225664 0) $
    .split (unitState 5 158 1086924 261212 0 .cone false (0)) (InternalStep.mk 1052043 260922 0) $
    .split (unitState 5 157 1052043 295803 0 .cone false (0)) (InternalStep.mk 1017831 295421 0) $
    .split (unitState 5 156 1017831 329633 0 .cone false (0)) (InternalStep.mk 984165 329616 0) $
    .split (unitState 5 155 984165 363282 0 .cone false (0)) (InternalStep.mk 951266 362720 0) $
    .split (unitState 5 154 951266 395619 0 .cone false (0)) (InternalStep.mk 918918 395339 0) $
    .split (unitState 5 153 918918 427687 0 .cone false (0)) (InternalStep.mk 887247 427157 0) $
    .split (unitState 5 152 887247 458828 0 .cone false (0)) (InternalStep.mk 856064 458768 0) $
    .split (unitState 5 151 856064 489951 0 .cone false (0)) (InternalStep.mk 825517 489742 0) $
    .split (unitState 5 150 825517 520289 0 .cone false (0)) (InternalStep.mk 795555 520103 0) $
    .split (unitState 5 149 795555 550065 0 .cone false (0)) (InternalStep.mk 766158 549951 0) $
    .split (unitState 5 148 766158 579348 0 .cone false (0)) (InternalStep.mk 737336 579236 0) $
    .split (unitState 5 147 737336 608058 0 .cone false (0)) (InternalStep.mk 709128 607763 0) $
    .split (unitState 5 146 709128 635971 0 .cone false (0)) (InternalStep.mk 681455 635777 0) $
    .split (unitState 5 145 681455 663450 0 .cone false (0)) (InternalStep.mk 654414 662942 0) $
    .split (unitState 5 144 654414 689983 0 .cone false (0)) (InternalStep.mk 627804 689930 0) $
    .split (unitState 5 143 627804 716540 0 .cone false (0)) (InternalStep.mk 601744 716440 0) $
    .split (unitState 5 142 601744 742500 0 .cone false (0)) (InternalStep.mk 576236 742316 0) $
    .split (unitState 5 141 576236 767824 0 .cone false (0)) (InternalStep.mk 551310 767408 0) $
    .split (unitState 5 140 551310 792334 0 .cone false (0)) (InternalStep.mk 526813 792265 0) $
    .split (unitState 5 139 526813 816762 0 .cone false (0)) (InternalStep.mk 502902 816388 0) $
    .split (unitState 5 138 502902 840299 0 .cone false (0)) (InternalStep.mk 479412 840247 0) $
    .split (unitState 5 137 479412 863737 0 .cone false (0)) (InternalStep.mk 456484 863419 0) $
    .split (unitState 5 136 456484 886347 0 .cone false (0)) (InternalStep.mk 433976 886299 0) $
    .split (unitState 5 135 433976 908807 0 .cone false (0)) (InternalStep.mk 412047 908370 0) $
    .split (unitState 5 134 412047 930299 0 .cone false (0)) (InternalStep.mk 390543 930057 0) $
    .split (unitState 5 133 390543 951561 0 .cone false (0)) (InternalStep.mk 369474 951447 0) $
    .split (unitState 5 132 369474 972516 0 .cone false (0)) (InternalStep.mk 348843 972491 0) $
    .split (unitState 5 131 348843 993122 0 .cone false (0)) (InternalStep.mk 328679 993044 0) $
    .split (unitState 5 130 328679 1013208 0 .cone false (0)) (InternalStep.mk 308971 1013094 0) $
    .split (unitState 5 129 308971 1032802 0 .cone false (0)) (InternalStep.mk 289734 1032566 0) $
    .split (unitState 5 128 289734 1051803 0 .cone false (0)) (InternalStep.mk 270880 1051768 0) $
    .split (unitState 5 127 270880 1070622 0 .cone false (0)) (InternalStep.mk 252476 1070496 0) $
    .split (unitState 5 126 252476 1088900 0 .cone false (0)) (InternalStep.mk 234486 1088800 0) $
    .split (unitState 5 125 234486 1106790 0 .cone false (0)) (InternalStep.mk 216900 1106730 0) $
    .split (unitState 5 124 216900 1124316 0 .cone false (0)) (InternalStep.mk 199733 1124211 0) $
    .split (unitState 5 123 199733 1141378 0 .cone false (0)) (InternalStep.mk 183024 1141048 0) $
    .split (unitState 5 122 183024 1157757 0 .cone false (0)) (InternalStep.mk 166652 1157657 0) $
    .split (unitState 5 121 166652 1174029 0 .cone false (0)) (InternalStep.mk 150645 1174023 0) $
    .split (unitState 5 120 150645 1190030 0 .cone false (0)) (InternalStep.mk 135024 1190010 0) $
    .split (unitState 5 119 135024 1205631 0 .cone false (0)) (InternalStep.mk 119833 1205398 0) $
    .split (unitState 5 118 119833 1220589 0 .cone false (0)) (InternalStep.mk 104961 1220559 0) $
    .split (unitState 5 117 104961 1235431 0 .cone false (0)) (InternalStep.mk 90558 1234985 0) $
    .split (unitState 5 116 90558 1249388 0 .cone false (0)) (InternalStep.mk 76415 1249331 0) $
    .split (unitState 5 115 76415 1263474 0 .cone false (0)) (InternalStep.mk 62698 1263124 0) $
    .split (unitState 5 114 62698 1276841 0 .cone false (0)) (InternalStep.mk 49248 1276805 0) $
    .split (unitState 5 113 49248 1290255 0 .cone false (0)) (InternalStep.mk 36160 1290133 0) $
    .split (unitState 5 112 36160 1303221 0 .cone false (0)) (InternalStep.mk 23380 1303204 0) $
    .split (unitState 5 111 23380 1315984 0 .cone false (0)) (InternalStep.mk 10989 1315728 0) $
    .terminal (unitState 5 110 10989 1328119 0 .cone false (0)) (.paired 1323586 22 4489)
  right :=
    .split (unitState 165 4 38810 1310216 298 .tangent true (0)) (InternalStep.mk 1 154227 0) $
    .split (unitState 165 3 1 193036 298 .cone true (0)) (InternalStep.mk 1 4510 0) $
    .terminal (unitState 165 2 1 4510 0 .cone true (0)) .square

def root_165_1349921 : RootRecord where
  key := ⟨5, 165, 1349921⟩
  split := ⟨false, 1310217, 39704, unitBlocks 303, (462), 0⟩
  left :=
    .split (unitState 5 164 1310217 38795 303 .enhanced false (462)) (InternalStep.mk 1271246 38678 0) $
    .split (unitState 5 163 1271246 77649 303 .cone false (0)) (InternalStep.mk 1233258 77297 0) $
    .split (unitState 5 162 1233258 115285 0 .cone false (0)) (InternalStep.mk 1195641 115279 0) $
    .split (unitState 5 161 1195641 152896 0 .cone false (0)) (InternalStep.mk 1158717 152832 0) $
    .split (unitState 5 160 1158717 189756 0 .cone false (0)) (InternalStep.mk 1122472 189657 0) $
    .split (unitState 5 159 1122472 225902 0 .cone false (0)) (InternalStep.mk 1086924 225664 0) $
    .split (unitState 5 158 1086924 261212 0 .cone false (0)) (InternalStep.mk 1052043 260922 0) $
    .split (unitState 5 157 1052043 295803 0 .cone false (0)) (InternalStep.mk 1017831 295421 0) $
    .split (unitState 5 156 1017831 329633 0 .cone false (0)) (InternalStep.mk 984165 329616 0) $
    .split (unitState 5 155 984165 363282 0 .cone false (0)) (InternalStep.mk 951266 362720 0) $
    .split (unitState 5 154 951266 395619 0 .cone false (0)) (InternalStep.mk 918918 395339 0) $
    .split (unitState 5 153 918918 427687 0 .cone false (0)) (InternalStep.mk 887247 427157 0) $
    .split (unitState 5 152 887247 458828 0 .cone false (0)) (InternalStep.mk 856064 458768 0) $
    .split (unitState 5 151 856064 489951 0 .cone false (0)) (InternalStep.mk 825517 489742 0) $
    .split (unitState 5 150 825517 520289 0 .cone false (0)) (InternalStep.mk 795555 520103 0) $
    .split (unitState 5 149 795555 550065 0 .cone false (0)) (InternalStep.mk 766158 549951 0) $
    .split (unitState 5 148 766158 579348 0 .cone false (0)) (InternalStep.mk 737336 579236 0) $
    .split (unitState 5 147 737336 608058 0 .cone false (0)) (InternalStep.mk 709128 607763 0) $
    .split (unitState 5 146 709128 635971 0 .cone false (0)) (InternalStep.mk 681455 635777 0) $
    .split (unitState 5 145 681455 663450 0 .cone false (0)) (InternalStep.mk 654414 662942 0) $
    .split (unitState 5 144 654414 689983 0 .cone false (0)) (InternalStep.mk 627804 689930 0) $
    .split (unitState 5 143 627804 716540 0 .cone false (0)) (InternalStep.mk 601744 716440 0) $
    .split (unitState 5 142 601744 742500 0 .cone false (0)) (InternalStep.mk 576236 742316 0) $
    .split (unitState 5 141 576236 767824 0 .cone false (0)) (InternalStep.mk 551310 767408 0) $
    .split (unitState 5 140 551310 792334 0 .cone false (0)) (InternalStep.mk 526813 792265 0) $
    .split (unitState 5 139 526813 816762 0 .cone false (0)) (InternalStep.mk 502902 816388 0) $
    .split (unitState 5 138 502902 840299 0 .cone false (0)) (InternalStep.mk 479412 840247 0) $
    .split (unitState 5 137 479412 863737 0 .cone false (0)) (InternalStep.mk 456484 863419 0) $
    .split (unitState 5 136 456484 886347 0 .cone false (0)) (InternalStep.mk 433976 886299 0) $
    .split (unitState 5 135 433976 908807 0 .cone false (0)) (InternalStep.mk 412047 908370 0) $
    .split (unitState 5 134 412047 930299 0 .cone false (0)) (InternalStep.mk 390543 930057 0) $
    .split (unitState 5 133 390543 951561 0 .cone false (0)) (InternalStep.mk 369474 951447 0) $
    .split (unitState 5 132 369474 972516 0 .cone false (0)) (InternalStep.mk 348843 972491 0) $
    .split (unitState 5 131 348843 993122 0 .cone false (0)) (InternalStep.mk 328679 993044 0) $
    .split (unitState 5 130 328679 1013208 0 .cone false (0)) (InternalStep.mk 308971 1013094 0) $
    .split (unitState 5 129 308971 1032802 0 .cone false (0)) (InternalStep.mk 289734 1032566 0) $
    .split (unitState 5 128 289734 1051803 0 .cone false (0)) (InternalStep.mk 270880 1051768 0) $
    .split (unitState 5 127 270880 1070622 0 .cone false (0)) (InternalStep.mk 252476 1070496 0) $
    .split (unitState 5 126 252476 1088900 0 .cone false (0)) (InternalStep.mk 234486 1088800 0) $
    .split (unitState 5 125 234486 1106790 0 .cone false (0)) (InternalStep.mk 216900 1106730 0) $
    .split (unitState 5 124 216900 1124316 0 .cone false (0)) (InternalStep.mk 199733 1124211 0) $
    .split (unitState 5 123 199733 1141378 0 .cone false (0)) (InternalStep.mk 183024 1141048 0) $
    .split (unitState 5 122 183024 1157757 0 .cone false (0)) (InternalStep.mk 166652 1157657 0) $
    .split (unitState 5 121 166652 1174029 0 .cone false (0)) (InternalStep.mk 150645 1174023 0) $
    .split (unitState 5 120 150645 1190030 0 .cone false (0)) (InternalStep.mk 135024 1190010 0) $
    .split (unitState 5 119 135024 1205631 0 .cone false (0)) (InternalStep.mk 119833 1205398 0) $
    .split (unitState 5 118 119833 1220589 0 .cone false (0)) (InternalStep.mk 104961 1220559 0) $
    .split (unitState 5 117 104961 1235431 0 .cone false (0)) (InternalStep.mk 90558 1234985 0) $
    .split (unitState 5 116 90558 1249388 0 .cone false (0)) (InternalStep.mk 76415 1249331 0) $
    .split (unitState 5 115 76415 1263474 0 .cone false (0)) (InternalStep.mk 62698 1263124 0) $
    .split (unitState 5 114 62698 1276841 0 .cone false (0)) (InternalStep.mk 49248 1276805 0) $
    .split (unitState 5 113 49248 1290255 0 .cone false (0)) (InternalStep.mk 36160 1290133 0) $
    .split (unitState 5 112 36160 1303221 0 .cone false (0)) (InternalStep.mk 23380 1303204 0) $
    .split (unitState 5 111 23380 1315984 0 .cone false (0)) (InternalStep.mk 10989 1315728 0) $
    .terminal (unitState 5 110 10989 1328119 0 .cone false (0)) (.paired 1323586 22 4489)
  right :=
    .split (unitState 165 4 38795 1310217 303 .tangent true (0)) (InternalStep.mk 1 154227 0) $
    .split (unitState 165 3 1 193021 303 .cone true (0)) (InternalStep.mk 1 4510 0) $
    .terminal (unitState 165 2 1 4510 0 .cone true (0)) .square

def root_166_1382213 : RootRecord where
  key := ⟨5, 166, 1382213⟩
  split := ⟨false, 1341797, 40416, unitBlocks 255, (-651), 0⟩
  left :=
    .split (unitState 5 165 1341797 39651 255 .enhanced false (-651)) (InternalStep.mk 1302213 39180 0) $
    .split (unitState 5 164 1302213 78764 255 .cone false (0)) (InternalStep.mk 1263415 78724 0) $
    .split (unitState 5 163 1263415 117522 0 .cone false (0)) (InternalStep.mk 1225271 116880 0) $
    .split (unitState 5 162 1225271 155024 0 .cone false (0)) (InternalStep.mk 1187703 154822 0) $
    .split (unitState 5 161 1187703 192390 0 .cone false (0)) (InternalStep.mk 1150828 192130 0) $
    .split (unitState 5 160 1150828 229005 0 .cone false (0)) (InternalStep.mk 1114592 228869 0) $
    .split (unitState 5 159 1114592 265105 0 .cone false (0)) (InternalStep.mk 1079133 264512 0) $
    .split (unitState 5 158 1079133 299971 0 .cone false (0)) (InternalStep.mk 1044222 299799 0) $
    .split (unitState 5 157 1044222 334710 0 .cone false (0)) (InternalStep.mk 1009981 334442 0) $
    .split (unitState 5 156 1009981 368683 0 .cone false (0)) (InternalStep.mk 976326 368621 0) $
    .split (unitState 5 155 976326 402276 0 .cone false (0)) (InternalStep.mk 943361 401975 0) $
    .split (unitState 5 154 943361 434940 0 .cone false (0)) (InternalStep.mk 910987 434762 0) $
    .split (unitState 5 153 910987 467136 0 .cone false (0)) (InternalStep.mk 879291 466704 0) $
    .split (unitState 5 152 879291 498400 0 .cone false (0)) (InternalStep.mk 848122 498283 0) $
    .split (unitState 5 151 848122 529452 0 .cone false (0)) (InternalStep.mk 817665 528884 0) $
    .split (unitState 5 150 817665 559341 0 .cone false (0)) (InternalStep.mk 787680 559245 0) $
    .split (unitState 5 149 787680 589230 0 .cone false (0)) (InternalStep.mk 758261 589202 0) $
    .split (unitState 5 148 758261 618621 0 .cone false (0)) (InternalStep.mk 729418 618591 0) $
    .split (unitState 5 147 729418 647434 0 .cone false (0)) (InternalStep.mk 701190 647217 0) $
    .split (unitState 5 146 701190 675445 0 .cone false (0)) (InternalStep.mk 673498 675325 0) $
    .split (unitState 5 145 673498 703017 0 .cone false (0)) (InternalStep.mk 646439 702579 0) $
    .split (unitState 5 144 646439 729638 0 .cone false (0)) (InternalStep.mk 619848 729508 0) $
    .split (unitState 5 143 619848 756099 0 .cone false (0)) (InternalStep.mk 593879 755636 0) $
    .split (unitState 5 142 593879 781605 0 .cone false (0)) (InternalStep.mk 568355 781483 0) $
    .split (unitState 5 141 568355 807007 0 .cone false (0)) (InternalStep.mk 543414 806649 0) $
    .split (unitState 5 140 543414 831590 0 .cone false (0)) (InternalStep.mk 518903 831575 0) $
    .split (unitState 5 139 518903 856086 0 .cone false (0)) (InternalStep.mk 494979 855762 0) $
    .split (unitState 5 138 494979 879686 0 .cone false (0)) (InternalStep.mk 471477 879680 0) $
    .split (unitState 5 137 471477 903182 0 .cone false (0)) (InternalStep.mk 448538 902906 0) $
    .split (unitState 5 136 448538 925845 0 .cone false (0)) (InternalStep.mk 426020 925835 0) $
    .split (unitState 5 135 426020 948353 0 .cone false (0)) (InternalStep.mk 404082 947950 0) $
    .split (unitState 5 134 404082 969888 0 .cone false (0)) (InternalStep.mk 382570 969676 0) $
    .split (unitState 5 133 382570 991188 0 .cone false (0)) (InternalStep.mk 361494 991100 0) $
    .split (unitState 5 132 361494 1012176 0 .cone false (0)) (InternalStep.mk 340857 1012173 0) $
    .split (unitState 5 131 340857 1032810 0 .cone false (0)) (InternalStep.mk 320688 1032750 0) $
    .split (unitState 5 130 320688 1052919 0 .cone false (0)) (InternalStep.mk 300976 1052819 0) $
    .split (unitState 5 129 300976 1072531 0 .cone false (0)) (InternalStep.mk 281736 1072305 0) $
    .split (unitState 5 128 281736 1091545 0 .cone false (0)) (InternalStep.mk 262880 1091516 0) $
    .split (unitState 5 127 262880 1110372 0 .cone false (0)) (InternalStep.mk 244475 1110248 0) $
    .split (unitState 5 126 244475 1128653 0 .cone false (0)) (InternalStep.mk 226485 1128551 0) $
    .split (unitState 5 125 226485 1146541 0 .cone false (0)) (InternalStep.mk 208900 1146475 0) $
    .split (unitState 5 124 208900 1164060 0 .cone false (0)) (InternalStep.mk 191735 1163945 0) $
    .split (unitState 5 123 191735 1181110 0 .cone false (0)) (InternalStep.mk 175029 1180766 0) $
    .split (unitState 5 122 175029 1197472 0 .cone false (0)) (InternalStep.mk 158661 1197354 0) $
    .split (unitState 5 121 158661 1213722 0 .cone false (0)) (InternalStep.mk 142659 1213694 0) $
    .split (unitState 5 120 142659 1229696 0 .cone false (0)) (InternalStep.mk 127044 1229650 0) $
    .split (unitState 5 119 127044 1245265 0 .cone false (0)) (InternalStep.mk 111860 1245002 0) $
    .split (unitState 5 118 111860 1260186 0 .cone false (0)) (InternalStep.mk 96996 1260122 0) $
    .split (unitState 5 117 96996 1274986 0 .cone false (0)) (InternalStep.mk 82485 1274966 0) $
    .split (unitState 5 116 82485 1289477 0 .cone false (0)) (InternalStep.mk 68353 1289374 0) $
    .split (unitState 5 115 68353 1303506 0 .cone false (0)) (InternalStep.mk 54648 1303106 0) $
    .split (unitState 5 114 54648 1316811 0 .cone false (0)) (InternalStep.mk 41211 1316721 0) $
    .split (unitState 5 113 41211 1330158 0 .cone false (0)) (InternalStep.mk 28137 1329978 0) $
    .split (unitState 5 112 28137 1343052 0 .cone false (0)) (InternalStep.mk 15372 1342973 0) $
    .split (unitState 5 111 15372 1355738 0 .cone false (0)) (InternalStep.mk 2997 1355416 0) $
    .terminal (unitState 5 110 2997 1367791 0 .cone false (0)) (.paired 1331578 22 36169)
  right :=
    .split (unitState 166 4 39651 1341797 255 .tangent true (0)) (InternalStep.mk 0 157145 0) $
    .split (unitState 166 3 0 196796 255 .cone true (0)) (InternalStep.mk 0 4676 0) $
    .terminal (unitState 166 2 0 4676 0 .cone true (0)) .square

def root_166_1382214 : RootRecord where
  key := ⟨5, 166, 1382214⟩
  split := ⟨false, 1341798, 40416, unitBlocks 260, (180), 0⟩
  left :=
    .split (unitState 5 165 1341798 39636 260 .enhanced false (180)) (InternalStep.mk 1302213 39164 0) $
    .split (unitState 5 164 1302213 78749 260 .cone false (0)) (InternalStep.mk 1263415 78724 0) $
    .split (unitState 5 163 1263415 117522 0 .cone false (0)) (InternalStep.mk 1225271 116880 0) $
    .split (unitState 5 162 1225271 155024 0 .cone false (0)) (InternalStep.mk 1187703 154822 0) $
    .split (unitState 5 161 1187703 192390 0 .cone false (0)) (InternalStep.mk 1150828 192130 0) $
    .split (unitState 5 160 1150828 229005 0 .cone false (0)) (InternalStep.mk 1114592 228869 0) $
    .split (unitState 5 159 1114592 265105 0 .cone false (0)) (InternalStep.mk 1079133 264512 0) $
    .split (unitState 5 158 1079133 299971 0 .cone false (0)) (InternalStep.mk 1044222 299799 0) $
    .split (unitState 5 157 1044222 334710 0 .cone false (0)) (InternalStep.mk 1009981 334442 0) $
    .split (unitState 5 156 1009981 368683 0 .cone false (0)) (InternalStep.mk 976326 368621 0) $
    .split (unitState 5 155 976326 402276 0 .cone false (0)) (InternalStep.mk 943361 401975 0) $
    .split (unitState 5 154 943361 434940 0 .cone false (0)) (InternalStep.mk 910987 434762 0) $
    .split (unitState 5 153 910987 467136 0 .cone false (0)) (InternalStep.mk 879291 466704 0) $
    .split (unitState 5 152 879291 498400 0 .cone false (0)) (InternalStep.mk 848122 498283 0) $
    .split (unitState 5 151 848122 529452 0 .cone false (0)) (InternalStep.mk 817665 528884 0) $
    .split (unitState 5 150 817665 559341 0 .cone false (0)) (InternalStep.mk 787680 559245 0) $
    .split (unitState 5 149 787680 589230 0 .cone false (0)) (InternalStep.mk 758261 589202 0) $
    .split (unitState 5 148 758261 618621 0 .cone false (0)) (InternalStep.mk 729418 618591 0) $
    .split (unitState 5 147 729418 647434 0 .cone false (0)) (InternalStep.mk 701190 647217 0) $
    .split (unitState 5 146 701190 675445 0 .cone false (0)) (InternalStep.mk 673498 675325 0) $
    .split (unitState 5 145 673498 703017 0 .cone false (0)) (InternalStep.mk 646439 702579 0) $
    .split (unitState 5 144 646439 729638 0 .cone false (0)) (InternalStep.mk 619848 729508 0) $
    .split (unitState 5 143 619848 756099 0 .cone false (0)) (InternalStep.mk 593879 755636 0) $
    .split (unitState 5 142 593879 781605 0 .cone false (0)) (InternalStep.mk 568355 781483 0) $
    .split (unitState 5 141 568355 807007 0 .cone false (0)) (InternalStep.mk 543414 806649 0) $
    .split (unitState 5 140 543414 831590 0 .cone false (0)) (InternalStep.mk 518903 831575 0) $
    .split (unitState 5 139 518903 856086 0 .cone false (0)) (InternalStep.mk 494979 855762 0) $
    .split (unitState 5 138 494979 879686 0 .cone false (0)) (InternalStep.mk 471477 879680 0) $
    .split (unitState 5 137 471477 903182 0 .cone false (0)) (InternalStep.mk 448538 902906 0) $
    .split (unitState 5 136 448538 925845 0 .cone false (0)) (InternalStep.mk 426020 925835 0) $
    .split (unitState 5 135 426020 948353 0 .cone false (0)) (InternalStep.mk 404082 947950 0) $
    .split (unitState 5 134 404082 969888 0 .cone false (0)) (InternalStep.mk 382570 969676 0) $
    .split (unitState 5 133 382570 991188 0 .cone false (0)) (InternalStep.mk 361494 991100 0) $
    .split (unitState 5 132 361494 1012176 0 .cone false (0)) (InternalStep.mk 340857 1012173 0) $
    .split (unitState 5 131 340857 1032810 0 .cone false (0)) (InternalStep.mk 320688 1032750 0) $
    .split (unitState 5 130 320688 1052919 0 .cone false (0)) (InternalStep.mk 300976 1052819 0) $
    .split (unitState 5 129 300976 1072531 0 .cone false (0)) (InternalStep.mk 281736 1072305 0) $
    .split (unitState 5 128 281736 1091545 0 .cone false (0)) (InternalStep.mk 262880 1091516 0) $
    .split (unitState 5 127 262880 1110372 0 .cone false (0)) (InternalStep.mk 244475 1110248 0) $
    .split (unitState 5 126 244475 1128653 0 .cone false (0)) (InternalStep.mk 226485 1128551 0) $
    .split (unitState 5 125 226485 1146541 0 .cone false (0)) (InternalStep.mk 208900 1146475 0) $
    .split (unitState 5 124 208900 1164060 0 .cone false (0)) (InternalStep.mk 191735 1163945 0) $
    .split (unitState 5 123 191735 1181110 0 .cone false (0)) (InternalStep.mk 175029 1180766 0) $
    .split (unitState 5 122 175029 1197472 0 .cone false (0)) (InternalStep.mk 158661 1197354 0) $
    .split (unitState 5 121 158661 1213722 0 .cone false (0)) (InternalStep.mk 142659 1213694 0) $
    .split (unitState 5 120 142659 1229696 0 .cone false (0)) (InternalStep.mk 127044 1229650 0) $
    .split (unitState 5 119 127044 1245265 0 .cone false (0)) (InternalStep.mk 111860 1245002 0) $
    .split (unitState 5 118 111860 1260186 0 .cone false (0)) (InternalStep.mk 96996 1260122 0) $
    .split (unitState 5 117 96996 1274986 0 .cone false (0)) (InternalStep.mk 82485 1274966 0) $
    .split (unitState 5 116 82485 1289477 0 .cone false (0)) (InternalStep.mk 68353 1289374 0) $
    .split (unitState 5 115 68353 1303506 0 .cone false (0)) (InternalStep.mk 54648 1303106 0) $
    .split (unitState 5 114 54648 1316811 0 .cone false (0)) (InternalStep.mk 41211 1316721 0) $
    .split (unitState 5 113 41211 1330158 0 .cone false (0)) (InternalStep.mk 28137 1329978 0) $
    .split (unitState 5 112 28137 1343052 0 .cone false (0)) (InternalStep.mk 15372 1342973 0) $
    .split (unitState 5 111 15372 1355738 0 .cone false (0)) (InternalStep.mk 2997 1355416 0) $
    .terminal (unitState 5 110 2997 1367791 0 .cone false (0)) (.paired 1331578 22 36169)
  right :=
    .split (unitState 166 4 39636 1341798 260 .tangent true (0)) (InternalStep.mk 0 157145 0) $
    .split (unitState 166 3 0 196781 260 .cone true (0)) (InternalStep.mk 0 4676 0) $
    .terminal (unitState 166 2 0 4676 0 .cone true (0)) .square

def root_167_1415083 : RootRecord where
  key := ⟨5, 167, 1415083⟩
  split := ⟨false, 1373946, 41137, unitBlocks 573, (-76), 0⟩
  left :=
    .split (unitState 5 166 1373946 39418 573 .enhanced false (-76)) (InternalStep.mk 1333561 39299 0) $
    .split (unitState 5 165 1333561 79684 573 .cone false (0)) (InternalStep.mk 1294293 79669 0) $
    .split (unitState 5 164 1294293 118937 0 .cone false (0)) (InternalStep.mk 1255297 118918 0) $
    .split (unitState 5 163 1255297 157914 0 .cone false (0)) (InternalStep.mk 1217121 157398 0) $
    .split (unitState 5 162 1217121 195574 0 .cone false (0)) (InternalStep.mk 1179522 195494 0) $
    .split (unitState 5 161 1179522 233093 0 .cone false (0)) (InternalStep.mk 1142617 232951 0) $
    .split (unitState 5 160 1142617 269856 0 .cone false (0)) (InternalStep.mk 1106352 269834 0) $
    .split (unitState 5 159 1106352 306099 0 .cone false (0)) (InternalStep.mk 1070865 305616 0) $
    .split (unitState 5 158 1070865 341103 0 .cone false (0)) (InternalStep.mk 1035927 341037 0) $
    .split (unitState 5 157 1035927 375975 0 .cone false (0)) (InternalStep.mk 1001660 375809 0) $
    .split (unitState 5 156 1001660 410076 0 .cone false (0)) (InternalStep.mk 968019 409957 0) $
    .split (unitState 5 155 968019 443598 0 .cone false (0)) (InternalStep.mk 934991 443546 0) $
    .split (unitState 5 154 934991 476574 0 .cone false (0)) (InternalStep.mk 902594 476486 0) $
    .split (unitState 5 153 902594 508883 0 .cone false (0)) (InternalStep.mk 870876 508537 0) $
    .split (unitState 5 152 870876 540255 0 .cone false (0)) (InternalStep.mk 839686 540220 0) $
    .split (unitState 5 151 839686 571410 0 .cone false (0)) (InternalStep.mk 809209 570920 0) $
    .split (unitState 5 150 809209 601397 0 .cone false (0)) (InternalStep.mk 779205 601375 0) $
    .split (unitState 5 149 779205 631379 0 .cone false (0)) (InternalStep.mk 749917 630829 0) $
    .split (unitState 5 148 749917 660117 0 .cone false (0)) (InternalStep.mk 721093 660010 0) $
    .split (unitState 5 147 721093 688834 0 .cone false (0)) (InternalStep.mk 692811 688830 0) $
    .split (unitState 5 146 692811 717112 0 .cone false (0)) (InternalStep.mk 665103 717054 0) $
    .split (unitState 5 145 665103 744762 0 .cone false (0)) (InternalStep.mk 638029 744382 0) $
    .split (unitState 5 144 638029 771456 0 .cone false (0)) (InternalStep.mk 611424 771380 0) $
    .split (unitState 5 143 611424 797985 0 .cone false (0)) (InternalStep.mk 585442 797572 0) $
    .split (unitState 5 142 585442 823554 0 .cone false (0)) (InternalStep.mk 559906 823478 0) $
    .split (unitState 5 141 559906 849014 0 .cone false (0)) (InternalStep.mk 534954 848698 0) $
    .split (unitState 5 140 534954 873650 0 .cone false (0)) (InternalStep.mk 510468 873534 0) $
    .split (unitState 5 139 510468 898020 0 .cone false (0)) (InternalStep.mk 486500 897869 0) $
    .split (unitState 5 138 486500 921837 0 .cone false (0)) (InternalStep.mk 463059 921587 0) $
    .split (unitState 5 137 463059 945028 0 .cone false (0)) (InternalStep.mk 440181 944508 0) $
    .split (unitState 5 136 440181 967386 0 .cone false (0)) (InternalStep.mk 417690 967267 0) $
    .split (unitState 5 135 417690 989758 0 .cone false (0)) (InternalStep.mk 395712 989512 0) $
    .split (unitState 5 134 395712 1011490 0 .cone false (0)) (InternalStep.mk 374195 1011296 0) $
    .split (unitState 5 133 374195 1032813 0 .cone false (0)) (InternalStep.mk 353115 1032739 0) $
    .split (unitState 5 132 353115 1053819 0 .cone false (0)) (InternalStep.mk 332508 1053695 0) $
    .split (unitState 5 131 332508 1074302 0 .cone false (0)) (InternalStep.mk 312435 1073859 0) $
    .split (unitState 5 130 312435 1093932 0 .cone false (0)) (InternalStep.mk 292721 1093838 0) $
    .split (unitState 5 129 292721 1113552 0 .cone false (0)) (InternalStep.mk 273480 1113328 0) $
    .split (unitState 5 128 273480 1132569 0 .cone false (0)) (InternalStep.mk 254624 1132538 0) $
    .split (unitState 5 127 254624 1151394 0 .cone false (0)) (InternalStep.mk 236220 1151264 0) $
    .split (unitState 5 126 236220 1169668 0 .cone false (0)) (InternalStep.mk 218232 1169556 0) $
    .split (unitState 5 125 218232 1187544 0 .cone false (0)) (InternalStep.mk 200650 1187464 0) $
    .split (unitState 5 124 200650 1205046 0 .cone false (0)) (InternalStep.mk 183458 1205036 0) $
    .split (unitState 5 123 183458 1222228 0 .cone false (0)) (InternalStep.mk 166665 1222227 0) $
    .split (unitState 5 122 166665 1239020 0 .cone false (0)) (InternalStep.mk 150304 1238872 0) $
    .split (unitState 5 121 150304 1255233 0 .cone false (0)) (InternalStep.mk 134310 1255171 0) $
    .split (unitState 5 120 134310 1271165 0 .cone false (0)) (InternalStep.mk 118704 1271081 0) $
    .split (unitState 5 119 118704 1286687 0 .cone false (0)) (InternalStep.mk 103530 1286382 0) $
    .split (unitState 5 118 103530 1301556 0 .cone false (0)) (InternalStep.mk 88677 1301446 0) $
    .split (unitState 5 117 88677 1316299 0 .cone false (0)) (InternalStep.mk 74178 1316229 0) $
    .split (unitState 5 116 74178 1330728 0 .cone false (0)) (InternalStep.mk 60030 1330686 0) $
    .split (unitState 5 115 60030 1344834 0 .cone false (0)) (InternalStep.mk 46253 1344717 0) $
    .split (unitState 5 114 46253 1358494 0 .cone false (0)) (InternalStep.mk 32832 1358338 0) $
    .split (unitState 5 113 32832 1371759 0 .cone false (0)) (InternalStep.mk 19775 1371509 0) $
    .split (unitState 5 112 19775 1384566 0 .cone false (0)) (InternalStep.mk 7000 1384524 0) $
    .terminal (unitState 5 111 7000 1397299 0 .cone false (0)) (.paired 1375668 0 21631)
  right :=
    .split (unitState 167 4 39418 1373946 573 .tangent true (0)) (InternalStep.mk 0 159973 0) $
    .split (unitState 167 3 0 199391 573 .cone true (0)) (InternalStep.mk 0 4732 0) $
    .terminal (unitState 167 2 0 4732 0 .cone true (0)) .square

def records22 : List RootRecord := [root_163_1287035, root_164_1318196, root_164_1318197, root_165_1349920, root_165_1349921, root_166_1382213, root_166_1382214, root_167_1415083]

set_option maxHeartbeats 6000000 in
private theorem records22_checked_impl : records22.all RootRecord.degreeFiveChecked = true := by decide +kernel

theorem records22_checked : records22.all RootRecord.degreeFiveChecked = true := records22_checked_impl

end
end BDD.GeneralDegree.DegreeFive.Bridge
