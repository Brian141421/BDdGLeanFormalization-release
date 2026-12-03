module

public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Support

import all Mathlib.Data.List.Sort

namespace BDD.GeneralDegree.DegreeFive.Bridge

@[expose] public section
open UnitTransfer

set_option maxRecDepth 8192

def root_171_1552457 : RootRecord where
  key := ⟨5, 171, 1552457⟩
  split := ⟨false, 1508353, 44104, unitBlocks 80, (232), 0⟩
  left :=
    .split (unitState 5 170 1508353 43864 80 .enhanced false (232)) (InternalStep.mk 1465009 43842 0) $
    .split (unitState 5 169 1465009 87186 80 .cone false (0)) (InternalStep.mk 1422473 87158 0) $
    .split (unitState 5 168 1422473 129694 0 .cone false (0)) (InternalStep.mk 1380624 129626 0) $
    .split (unitState 5 167 1380624 171475 0 .cone false (0)) (InternalStep.mk 1339507 171394 0) $
    .split (unitState 5 166 1339507 212511 0 .cone false (0)) (InternalStep.mk 1299116 212407 0) $
    .split (unitState 5 165 1299116 252798 0 .cone false (0)) (InternalStep.mk 1259478 252530 0) $
    .split (unitState 5 164 1259478 292168 0 .cone false (0)) (InternalStep.mk 1220488 292120 0) $
    .split (unitState 5 163 1220488 331110 0 .cone false (0)) (InternalStep.mk 1182239 330879 0) $
    .split (unitState 5 162 1182239 369128 0 .cone false (0)) (InternalStep.mk 1144692 368836 0) $
    .split (unitState 5 161 1144692 406383 0 .cone false (0)) (InternalStep.mk 1107841 406021 0) $
    .split (unitState 5 160 1107841 442872 0 .cone false (0)) (InternalStep.mk 1071592 442781 0) $
    .split (unitState 5 159 1071592 479030 0 .cone false (0)) (InternalStep.mk 1036044 478784 0) $
    .split (unitState 5 158 1036044 514332 0 .cone false (0)) (InternalStep.mk 1001088 514332 0) $
    .split (unitState 5 157 1001088 549288 0 .cone false (0)) (InternalStep.mk 966806 549176 0) $
    .split (unitState 5 156 966806 583458 0 .cone false (0)) (InternalStep.mk 933153 583381 0) $
    .split (unitState 5 155 933153 617034 0 .cone false (0)) (InternalStep.mk 900116 617012 0) $
    .split (unitState 5 154 900116 650049 0 .cone false (0)) (InternalStep.mk 867713 649979 0) $
    .split (unitState 5 153 867713 682382 0 .cone false (0)) (InternalStep.mk 835992 682042 0) $
    .split (unitState 5 152 835992 713763 0 .cone false (0)) (InternalStep.mk 804802 713722 0) $
    .split (unitState 5 151 804802 744912 0 .cone false (0)) (InternalStep.mk 774328 744404 0) $
    .split (unitState 5 150 774328 774878 0 .cone false (0)) (InternalStep.mk 744330 774826 0) $
    .split (unitState 5 149 744330 804824 0 .cone false (0)) (InternalStep.mk 714902 804824 0) $
    .split (unitState 5 148 714902 834252 0 .cone false (0)) (InternalStep.mk 686054 834234 0) $
    .split (unitState 5 147 686054 863082 0 .cone false (0)) (InternalStep.mk 657825 862861 0) $
    .split (unitState 5 146 657825 891090 0 .cone false (0)) (InternalStep.mk 630136 890950 0) $
    .split (unitState 5 145 630136 918639 0 .cone false (0)) (InternalStep.mk 603084 918165 0) $
    .split (unitState 5 144 603084 945217 0 .cone false (0)) (InternalStep.mk 576468 945178 0) $
    .split (unitState 5 143 576468 971794 0 .cone false (0)) (InternalStep.mk 550407 971688 0) $
    .split (unitState 5 142 550407 997749 0 .cone false (0)) (InternalStep.mk 524903 997539 0) $
    .split (unitState 5 141 524903 1023043 0 .cone false (0)) (InternalStep.mk 499986 1022581 0) $
    .split (unitState 5 140 499986 1047498 0 .cone false (0)) (InternalStep.mk 475503 1047363 0) $
    .split (unitState 5 139 475503 1071846 0 .cone false (0)) (InternalStep.mk 451611 1071386 0) $
    .split (unitState 5 138 451611 1095278 0 .cone false (0)) (InternalStep.mk 428145 1095120 0) $
    .split (unitState 5 137 428145 1118586 0 .cone false (0)) (InternalStep.mk 405246 1118142 0) $
    .split (unitState 5 136 405246 1141041 0 .cone false (0)) (InternalStep.mk 382738 1140982 0) $
    .split (unitState 5 135 382738 1163490 0 .cone false (0)) (InternalStep.mk 360747 1163288 0) $
    .split (unitState 5 134 360747 1185279 0 .cone false (0)) (InternalStep.mk 339221 1185113 0) $
    .split (unitState 5 133 339221 1206639 0 .cone false (0)) (InternalStep.mk 318136 1206577 0) $
    .split (unitState 5 132 318136 1227662 0 .cone false (0)) (InternalStep.mk 297528 1227534 0) $
    .split (unitState 5 131 297528 1248142 0 .cone false (0)) (InternalStep.mk 277458 1247679 0) $
    .split (unitState 5 130 277458 1267749 0 .cone false (0)) (InternalStep.mk 257751 1267619 0) $
    .split (unitState 5 129 257751 1287326 0 .cone false (0)) (InternalStep.mk 238521 1287050 0) $
    .split (unitState 5 128 238521 1306280 0 .cone false (0)) (InternalStep.mk 219680 1306181 0) $
    .split (unitState 5 127 219680 1325022 0 .cone false (0)) (InternalStep.mk 201295 1324808 0) $
    .split (unitState 5 126 201295 1343193 0 .cone false (0)) (InternalStep.mk 183330 1342981 0) $
    .split (unitState 5 125 183330 1360946 0 .cone false (0)) (InternalStep.mk 165775 1360750 0) $
    .split (unitState 5 124 165775 1378305 0 .cone false (0)) (InternalStep.mk 148583 1378286 0) $
    .split (unitState 5 123 148583 1395478 0 .cone false (0)) (InternalStep.mk 131856 1395206 0) $
    .split (unitState 5 122 131856 1411933 0 .cone false (0)) (InternalStep.mk 115473 1411863 0) $
    .split (unitState 5 121 115473 1428246 0 .cone false (0)) (InternalStep.mk 99462 1428242 0) $
    .split (unitState 5 120 99462 1444253 0 .cone false (0)) (InternalStep.mk 83844 1444207 0) $
    .split (unitState 5 119 83844 1459825 0 .cone false (0)) (InternalStep.mk 68663 1459538 0) $
    .split (unitState 5 118 68663 1474719 0 .cone false (0)) (InternalStep.mk 53808 1474607 0) $
    .split (unitState 5 117 53808 1489462 0 .cone false (0)) (InternalStep.mk 39312 1489370 0) $
    .split (unitState 5 116 39312 1503866 0 .cone false (0)) (InternalStep.mk 25172 1503782 0) $
    .split (unitState 5 115 25172 1517922 0 .cone false (0)) (InternalStep.mk 11408 1517743 0) $
    .terminal (unitState 5 114 11408 1531507 0 .cone false (0)) (.paired 1523359 0 8148)
  right :=
    .split (unitState 171 4 43864 1508353 80 .tangent true (0)) (InternalStep.mk 2 171372 0) $
    .split (unitState 171 3 2 215234 80 .cone true (0)) (InternalStep.mk 1 4844 0) $
    .terminal (unitState 171 2 1 4845 0 .cone true (0)) .square

def root_172_1588308 : RootRecord where
  key := ⟨5, 172, 1588308⟩
  split := ⟨false, 1543440, 44868, unitBlocks 352, (-672), 0⟩
  left :=
    .split (unitState 5 171 1543440 43812 352 .enhanced false (-672)) (InternalStep.mk 1499499 43169 0) $
    .split (unitState 5 170 1499499 87110 352 .cone false (0)) (InternalStep.mk 1456424 87074 0) $
    .split (unitState 5 169 1456424 130149 0 .cone false (0)) (InternalStep.mk 1413854 130015 0) $
    .split (unitState 5 168 1413854 172585 0 .cone false (0)) (InternalStep.mk 1372014 172480 0) $
    .split (unitState 5 167 1372014 214320 0 .cone false (0)) (InternalStep.mk 1330990 213868 0) $
    .split (unitState 5 166 1330990 254892 0 .cone false (0)) (InternalStep.mk 1290650 254584 0) $
    .split (unitState 5 165 1290650 294924 0 .cone false (0)) (InternalStep.mk 1251063 294452 0) $
    .split (unitState 5 164 1251063 334039 0 .cone false (0)) (InternalStep.mk 1212083 333950 0) $
    .split (unitState 5 163 1212083 372930 0 .cone false (0)) (InternalStep.mk 1173926 372332 0) $
    .split (unitState 5 162 1173926 410489 0 .cone false (0)) (InternalStep.mk 1136349 410315 0) $
    .split (unitState 5 161 1136349 447892 0 .cone false (0)) (InternalStep.mk 1099469 447644 0) $
    .split (unitState 5 160 1099469 484524 0 .cone false (0)) (InternalStep.mk 1063232 484384 0) $
    .split (unitState 5 159 1063232 520621 0 .cone false (0)) (InternalStep.mk 1027776 520008 0) $
    .split (unitState 5 158 1027776 555464 0 .cone false (0)) (InternalStep.mk 992872 555256 0) $
    .split (unitState 5 157 992872 590160 0 .cone false (0)) (InternalStep.mk 958642 589840 0) $
    .split (unitState 5 156 958642 624070 0 .cone false (0)) (InternalStep.mk 925002 623940 0) $
    .split (unitState 5 155 925002 657580 0 .cone false (0)) (InternalStep.mk 892056 657195 0) $
    .split (unitState 5 154 892056 690141 0 .cone false (0)) (InternalStep.mk 859705 689863 0) $
    .split (unitState 5 153 859705 722214 0 .cone false (0)) (InternalStep.mk 828036 721666 0) $
    .split (unitState 5 152 828036 753335 0 .cone false (0)) (InternalStep.mk 796860 753237 0) $
    .split (unitState 5 151 796860 784413 0 .cone false (0)) (InternalStep.mk 766325 784146 0) $
    .split (unitState 5 150 766325 814681 0 .cone false (0)) (InternalStep.mk 736380 814417 0) $
    .split (unitState 5 149 736380 844362 0 .cone false (0)) (InternalStep.mk 707005 844150 0) $
    .split (unitState 5 148 707005 873525 0 .cone false (0)) (InternalStep.mk 678173 873442 0) $
    .split (unitState 5 147 678173 902274 0 .cone false (0)) (InternalStep.mk 650034 901694 0) $
    .split (unitState 5 146 650034 929833 0 .cone false (0)) (InternalStep.mk 622325 929771 0) $
    .split (unitState 5 145 622325 957480 0 .cone false (0)) (InternalStep.mk 595254 957080 0) $
    .split (unitState 5 144 595254 984151 0 .cone false (0)) (InternalStep.mk 568656 984039 0) $
    .split (unitState 5 143 568656 1010637 0 .cone false (0)) (InternalStep.mk 542685 1010172 0) $
    .split (unitState 5 142 542685 1036143 0 .cone false (0)) (InternalStep.mk 517164 1035999 0) $
    .split (unitState 5 141 517164 1061520 0 .cone false (0)) (InternalStep.mk 492231 1061120 0) $
    .split (unitState 5 140 492231 1086053 0 .cone false (0)) (InternalStep.mk 467733 1085976 0) $
    .split (unitState 5 139 467733 1110474 0 .cone false (0)) (InternalStep.mk 443827 1110068 0) $
    .split (unitState 5 138 443827 1133974 0 .cone false (0)) (InternalStep.mk 420348 1133866 0) $
    .split (unitState 5 137 420348 1157345 0 .cone false (0)) (InternalStep.mk 397437 1156947 0) $
    .split (unitState 5 136 397437 1179858 0 .cone false (0)) (InternalStep.mk 374918 1179841 0) $
    .split (unitState 5 135 374918 1202360 0 .cone false (0)) (InternalStep.mk 352917 1202196 0) $
    .split (unitState 5 134 352917 1224197 0 .cone false (0)) (InternalStep.mk 331382 1224065 0) $
    .split (unitState 5 133 331382 1245600 0 .cone false (0)) (InternalStep.mk 310289 1245568 0) $
    .split (unitState 5 132 310289 1266661 0 .cone false (0)) (InternalStep.mk 289674 1266559 0) $
    .split (unitState 5 131 289674 1287174 0 .cone false (0)) (InternalStep.mk 269598 1286733 0) $
    .split (unitState 5 130 269598 1306809 0 .cone false (0)) (InternalStep.mk 249886 1306697 0) $
    .split (unitState 5 129 249886 1326409 0 .cone false (0)) (InternalStep.mk 230652 1326147 0) $
    .split (unitState 5 128 230652 1345381 0 .cone false (0)) (InternalStep.mk 211808 1345292 0) $
    .split (unitState 5 127 211808 1364136 0 .cone false (0)) (InternalStep.mk 193421 1363928 0) $
    .split (unitState 5 126 193421 1382315 0 .cone false (0)) (InternalStep.mk 175455 1382105 0) $
    .split (unitState 5 125 175455 1400071 0 .cone false (0)) (InternalStep.mk 157900 1399873 0) $
    .split (unitState 5 124 157900 1417428 0 .cone false (0)) (InternalStep.mk 140709 1417403 0) $
    .split (unitState 5 123 140709 1434594 0 .cone false (0)) (InternalStep.mk 123984 1434312 0) $
    .split (unitState 5 122 123984 1451037 0 .cone false (0)) (InternalStep.mk 107604 1450953 0) $
    .split (unitState 5 121 107604 1467333 0 .cone false (0)) (InternalStep.mk 91597 1467311 0) $
    .split (unitState 5 120 91597 1483318 0 .cone false (0)) (InternalStep.mk 75984 1483250 0) $
    .split (unitState 5 119 75984 1498863 0 .cone false (0)) (InternalStep.mk 60809 1498550 0) $
    .split (unitState 5 118 60809 1513725 0 .cone false (0)) (InternalStep.mk 45961 1513583 0) $
    .split (unitState 5 117 45961 1528431 0 .cone false (0)) (InternalStep.mk 31473 1528305 0) $
    .split (unitState 5 116 31473 1542793 0 .cone false (0)) (InternalStep.mk 17313 1542786 0) $
    .split (unitState 5 115 17313 1556946 0 .cone false (0)) (InternalStep.mk 3588 1556610 0) $
    .terminal (unitState 5 114 3588 1570335 0 .cone false (0)) (.paired 1531179 0 39156)
  right :=
    .split (unitState 172 4 43812 1543440 352 .tangent true (0)) (InternalStep.mk 3 174241 0) $
    .split (unitState 172 3 3 218050 352 .cone true (0)) (InternalStep.mk 0 5014 0) $
    .terminal (unitState 172 2 0 5017 0 .cone true (0)) .square

def root_172_1588309 : RootRecord where
  key := ⟨5, 172, 1588309⟩
  split := ⟨false, 1543441, 44868, unitBlocks 357, (189), 0⟩
  left :=
    .split (unitState 5 171 1543441 43797 357 .enhanced false (189)) (InternalStep.mk 1499499 43153 0) $
    .split (unitState 5 170 1499499 87095 357 .cone false (0)) (InternalStep.mk 1456424 87074 0) $
    .split (unitState 5 169 1456424 130149 0 .cone false (0)) (InternalStep.mk 1413854 130015 0) $
    .split (unitState 5 168 1413854 172585 0 .cone false (0)) (InternalStep.mk 1372014 172480 0) $
    .split (unitState 5 167 1372014 214320 0 .cone false (0)) (InternalStep.mk 1330990 213868 0) $
    .split (unitState 5 166 1330990 254892 0 .cone false (0)) (InternalStep.mk 1290650 254584 0) $
    .split (unitState 5 165 1290650 294924 0 .cone false (0)) (InternalStep.mk 1251063 294452 0) $
    .split (unitState 5 164 1251063 334039 0 .cone false (0)) (InternalStep.mk 1212083 333950 0) $
    .split (unitState 5 163 1212083 372930 0 .cone false (0)) (InternalStep.mk 1173926 372332 0) $
    .split (unitState 5 162 1173926 410489 0 .cone false (0)) (InternalStep.mk 1136349 410315 0) $
    .split (unitState 5 161 1136349 447892 0 .cone false (0)) (InternalStep.mk 1099469 447644 0) $
    .split (unitState 5 160 1099469 484524 0 .cone false (0)) (InternalStep.mk 1063232 484384 0) $
    .split (unitState 5 159 1063232 520621 0 .cone false (0)) (InternalStep.mk 1027776 520008 0) $
    .split (unitState 5 158 1027776 555464 0 .cone false (0)) (InternalStep.mk 992872 555256 0) $
    .split (unitState 5 157 992872 590160 0 .cone false (0)) (InternalStep.mk 958642 589840 0) $
    .split (unitState 5 156 958642 624070 0 .cone false (0)) (InternalStep.mk 925002 623940 0) $
    .split (unitState 5 155 925002 657580 0 .cone false (0)) (InternalStep.mk 892056 657195 0) $
    .split (unitState 5 154 892056 690141 0 .cone false (0)) (InternalStep.mk 859705 689863 0) $
    .split (unitState 5 153 859705 722214 0 .cone false (0)) (InternalStep.mk 828036 721666 0) $
    .split (unitState 5 152 828036 753335 0 .cone false (0)) (InternalStep.mk 796860 753237 0) $
    .split (unitState 5 151 796860 784413 0 .cone false (0)) (InternalStep.mk 766325 784146 0) $
    .split (unitState 5 150 766325 814681 0 .cone false (0)) (InternalStep.mk 736380 814417 0) $
    .split (unitState 5 149 736380 844362 0 .cone false (0)) (InternalStep.mk 707005 844150 0) $
    .split (unitState 5 148 707005 873525 0 .cone false (0)) (InternalStep.mk 678173 873442 0) $
    .split (unitState 5 147 678173 902274 0 .cone false (0)) (InternalStep.mk 650034 901694 0) $
    .split (unitState 5 146 650034 929833 0 .cone false (0)) (InternalStep.mk 622325 929771 0) $
    .split (unitState 5 145 622325 957480 0 .cone false (0)) (InternalStep.mk 595254 957080 0) $
    .split (unitState 5 144 595254 984151 0 .cone false (0)) (InternalStep.mk 568656 984039 0) $
    .split (unitState 5 143 568656 1010637 0 .cone false (0)) (InternalStep.mk 542685 1010172 0) $
    .split (unitState 5 142 542685 1036143 0 .cone false (0)) (InternalStep.mk 517164 1035999 0) $
    .split (unitState 5 141 517164 1061520 0 .cone false (0)) (InternalStep.mk 492231 1061120 0) $
    .split (unitState 5 140 492231 1086053 0 .cone false (0)) (InternalStep.mk 467733 1085976 0) $
    .split (unitState 5 139 467733 1110474 0 .cone false (0)) (InternalStep.mk 443827 1110068 0) $
    .split (unitState 5 138 443827 1133974 0 .cone false (0)) (InternalStep.mk 420348 1133866 0) $
    .split (unitState 5 137 420348 1157345 0 .cone false (0)) (InternalStep.mk 397437 1156947 0) $
    .split (unitState 5 136 397437 1179858 0 .cone false (0)) (InternalStep.mk 374918 1179841 0) $
    .split (unitState 5 135 374918 1202360 0 .cone false (0)) (InternalStep.mk 352917 1202196 0) $
    .split (unitState 5 134 352917 1224197 0 .cone false (0)) (InternalStep.mk 331382 1224065 0) $
    .split (unitState 5 133 331382 1245600 0 .cone false (0)) (InternalStep.mk 310289 1245568 0) $
    .split (unitState 5 132 310289 1266661 0 .cone false (0)) (InternalStep.mk 289674 1266559 0) $
    .split (unitState 5 131 289674 1287174 0 .cone false (0)) (InternalStep.mk 269598 1286733 0) $
    .split (unitState 5 130 269598 1306809 0 .cone false (0)) (InternalStep.mk 249886 1306697 0) $
    .split (unitState 5 129 249886 1326409 0 .cone false (0)) (InternalStep.mk 230652 1326147 0) $
    .split (unitState 5 128 230652 1345381 0 .cone false (0)) (InternalStep.mk 211808 1345292 0) $
    .split (unitState 5 127 211808 1364136 0 .cone false (0)) (InternalStep.mk 193421 1363928 0) $
    .split (unitState 5 126 193421 1382315 0 .cone false (0)) (InternalStep.mk 175455 1382105 0) $
    .split (unitState 5 125 175455 1400071 0 .cone false (0)) (InternalStep.mk 157900 1399873 0) $
    .split (unitState 5 124 157900 1417428 0 .cone false (0)) (InternalStep.mk 140709 1417403 0) $
    .split (unitState 5 123 140709 1434594 0 .cone false (0)) (InternalStep.mk 123984 1434312 0) $
    .split (unitState 5 122 123984 1451037 0 .cone false (0)) (InternalStep.mk 107604 1450953 0) $
    .split (unitState 5 121 107604 1467333 0 .cone false (0)) (InternalStep.mk 91597 1467311 0) $
    .split (unitState 5 120 91597 1483318 0 .cone false (0)) (InternalStep.mk 75984 1483250 0) $
    .split (unitState 5 119 75984 1498863 0 .cone false (0)) (InternalStep.mk 60809 1498550 0) $
    .split (unitState 5 118 60809 1513725 0 .cone false (0)) (InternalStep.mk 45961 1513583 0) $
    .split (unitState 5 117 45961 1528431 0 .cone false (0)) (InternalStep.mk 31473 1528305 0) $
    .split (unitState 5 116 31473 1542793 0 .cone false (0)) (InternalStep.mk 17313 1542786 0) $
    .split (unitState 5 115 17313 1556946 0 .cone false (0)) (InternalStep.mk 3588 1556610 0) $
    .terminal (unitState 5 114 3588 1570335 0 .cone false (0)) (.paired 1531179 0 39156)
  right :=
    .split (unitState 172 4 43797 1543441 357 .tangent true (0)) (InternalStep.mk 3 174241 0) $
    .split (unitState 172 3 3 218035 357 .cone true (0)) (InternalStep.mk 0 5014 0) $
    .terminal (unitState 172 2 0 5017 0 .cone true (0)) .square

def root_173_1624778 : RootRecord where
  key := ⟨5, 173, 1624778⟩
  split := ⟨false, 1579138, 45640, unitBlocks 110, (-212), 0⟩
  left :=
    .split (unitState 5 172 1579138 45310 110 .enhanced false (-212)) (InternalStep.mk 1534283 45261 0) $
    .split (unitState 5 171 1534283 90116 110 .cone false (0)) (InternalStep.mk 1490265 90102 0) $
    .split (unitState 5 170 1490265 134120 0 .cone false (0)) (InternalStep.mk 1446989 133826 0) $
    .split (unitState 5 169 1446989 177102 0 .cone false (0)) (InternalStep.mk 1404390 177082 0) $
    .split (unitState 5 168 1404390 219681 0 .cone false (0)) (InternalStep.mk 1362564 219519 0) $
    .split (unitState 5 167 1362564 261345 0 .cone false (0)) (InternalStep.mk 1321471 261166 0) $
    .split (unitState 5 166 1321471 302259 0 .cone false (0)) (InternalStep.mk 1281105 302053 0) $
    .split (unitState 5 165 1281105 342419 0 .cone false (0)) (InternalStep.mk 1241493 342045 0) $
    .split (unitState 5 164 1241493 381657 0 .cone false (0)) (InternalStep.mk 1202530 381499 0) $
    .split (unitState 5 163 1202530 420462 0 .cone false (0)) (InternalStep.mk 1164309 420117 0) $
    .split (unitState 5 162 1164309 458338 0 .cone false (0)) (InternalStep.mk 1126710 458250 0) $
    .split (unitState 5 161 1126710 495849 0 .cone false (0)) (InternalStep.mk 1089809 495683 0) $
    .split (unitState 5 160 1089809 532584 0 .cone false (0)) (InternalStep.mk 1053552 532522 0) $
    .split (unitState 5 159 1053552 568779 0 .cone false (0)) (InternalStep.mk 1018077 568240 0) $
    .split (unitState 5 158 1018077 603715 0 .cone false (0)) (InternalStep.mk 983155 603577 0) $
    .split (unitState 5 157 983155 638499 0 .cone false (0)) (InternalStep.mk 948908 638245 0) $
    .split (unitState 5 156 948908 672492 0 .cone false (0)) (InternalStep.mk 915252 672424 0) $
    .split (unitState 5 155 915252 706080 0 .cone false (0)) (InternalStep.mk 882291 705753 0) $
    .split (unitState 5 154 882291 738714 0 .cone false (0)) (InternalStep.mk 849926 738490 0) $
    .split (unitState 5 153 849926 770855 0 .cone false (0)) (InternalStep.mk 818244 770357 0) $
    .split (unitState 5 152 818244 802039 0 .cone false (0)) (InternalStep.mk 787056 801987 0) $
    .split (unitState 5 151 787056 833175 0 .cone false (0)) (InternalStep.mk 756510 832950 0) $
    .split (unitState 5 150 756510 863496 0 .cone false (0)) (InternalStep.mk 726555 863270 0) $
    .split (unitState 5 149 726555 893225 0 .cone false (0)) (InternalStep.mk 697171 893047 0) $
    .split (unitState 5 148 697171 922431 0 .cone false (0)) (InternalStep.mk 668331 922378 0) $
    .split (unitState 5 147 668331 951218 0 .cone false (0)) (InternalStep.mk 640185 950664 0) $
    .split (unitState 5 146 640185 978810 0 .cone false (0)) (InternalStep.mk 612470 978770 0) $
    .split (unitState 5 145 612470 1006485 0 .cone false (0)) (InternalStep.mk 585394 1006103 0) $
    .split (unitState 5 144 585394 1033179 0 .cone false (0)) (InternalStep.mk 558792 1033081 0) $
    .split (unitState 5 143 558792 1059683 0 .cone false (0)) (InternalStep.mk 532818 1059228 0) $
    .split (unitState 5 142 532818 1085202 0 .cone false (0)) (InternalStep.mk 507295 1085064 0) $
    .split (unitState 5 141 507295 1110587 0 .cone false (0)) (InternalStep.mk 482361 1110189 0) $
    .split (unitState 5 140 482361 1135123 0 .cone false (0)) (InternalStep.mk 457863 1135044 0) $
    .split (unitState 5 139 457863 1159542 0 .cone false (0)) (InternalStep.mk 433958 1159130 0) $
    .split (unitState 5 138 433958 1183035 0 .cone false (0)) (InternalStep.mk 410481 1182917 0) $
    .split (unitState 5 137 410481 1206394 0 .cone false (0)) (InternalStep.mk 387573 1205982 0) $
    .split (unitState 5 136 387573 1228890 0 .cone false (0)) (InternalStep.mk 365058 1228855 0) $
    .split (unitState 5 135 365058 1251370 0 .cone false (0)) (InternalStep.mk 343062 1251184 0) $
    .split (unitState 5 134 343062 1273180 0 .cone false (0)) (InternalStep.mk 321533 1273022 0) $
    .split (unitState 5 133 321533 1294551 0 .cone false (0)) (InternalStep.mk 300447 1294489 0) $
    .split (unitState 5 132 300447 1315575 0 .cone false (0)) (InternalStep.mk 279807 1315570 0) $
    .split (unitState 5 131 279807 1336210 0 .cone false (0)) (InternalStep.mk 259642 1336120 0) $
    .split (unitState 5 130 259642 1356285 0 .cone false (0)) (InternalStep.mk 239941 1356127 0) $
    .split (unitState 5 129 239941 1375828 0 .cone false (0)) (InternalStep.mk 220719 1375516 0) $
    .split (unitState 5 128 220719 1394738 0 .cone false (0)) (InternalStep.mk 201856 1394722 0) $
    .split (unitState 5 127 201856 1413585 0 .cone false (0)) (InternalStep.mk 183515 1413192 0) $
    .split (unitState 5 126 183515 1431533 0 .cone false (0)) (InternalStep.mk 165501 1431511 0) $
    .split (unitState 5 125 165501 1449525 0 .cone false (0)) (InternalStep.mk 147900 1449507 0) $
    .split (unitState 5 124 147900 1467108 0 .cone false (0)) (InternalStep.mk 130727 1467009 0) $
    .split (unitState 5 123 130727 1484182 0 .cone false (0)) (InternalStep.mk 114021 1483822 0) $
    .split (unitState 5 122 114021 1500528 0 .cone false (0)) (InternalStep.mk 97661 1500362 0) $
    .split (unitState 5 121 97661 1516722 0 .cone false (0)) (InternalStep.mk 81675 1516614 0) $
    .split (unitState 5 120 81675 1532600 0 .cone false (0)) (InternalStep.mk 66054 1532561 0) $
    .split (unitState 5 119 66054 1548182 0 .cone false (0)) (InternalStep.mk 50813 1548128 0) $
    .split (unitState 5 118 50813 1563369 0 .cone false (0)) (InternalStep.mk 35931 1563359 0) $
    .split (unitState 5 117 35931 1578241 0 .cone false (0)) (InternalStep.mk 21411 1578239 0) $
    .split (unitState 5 116 21411 1592759 0 .cone false (0)) (InternalStep.mk 7250 1592753 0) $
    .terminal (unitState 5 115 7250 1606914 0 .cone false (0)) (.paired 1580900 23 25968)
  right :=
    .split (unitState 173 4 45310 1579138 110 .tangent true (0)) (InternalStep.mk 0 177660 0) $
    .split (unitState 173 3 0 222970 110 .cone true (0)) (InternalStep.mk 0 5075 0) $
    .terminal (unitState 173 2 0 5075 0 .cone true (0)) .square

def root_173_1624779 : RootRecord where
  key := ⟨5, 173, 1624779⟩
  split := ⟨false, 1579139, 45640, unitBlocks 115, (654), 0⟩
  left :=
    .split (unitState 5 172 1579139 45295 115 .enhanced false (654)) (InternalStep.mk 1534283 45245 0) $
    .split (unitState 5 171 1534283 90101 115 .cone false (0)) (InternalStep.mk 1490436 89422 0) $
    .split (unitState 5 170 1490436 133269 0 .cone false (0)) (InternalStep.mk 1447159 132979 0) $
    .split (unitState 5 169 1447159 176256 0 .cone false (0)) (InternalStep.mk 1404559 176240 0) $
    .split (unitState 5 168 1404559 218840 0 .cone false (0)) (InternalStep.mk 1362732 218682 0) $
    .split (unitState 5 167 1362732 260509 0 .cone false (0)) (InternalStep.mk 1321638 260334 0) $
    .split (unitState 5 166 1321638 301428 0 .cone false (0)) (InternalStep.mk 1281271 301226 0) $
    .split (unitState 5 165 1281271 341593 0 .cone false (0)) (InternalStep.mk 1241658 341223 0) $
    .split (unitState 5 164 1241658 380836 0 .cone false (0)) (InternalStep.mk 1202694 380682 0) $
    .split (unitState 5 163 1202694 419646 0 .cone false (0)) (InternalStep.mk 1164472 419305 0) $
    .split (unitState 5 162 1164472 457527 0 .cone false (0)) (InternalStep.mk 1126872 457443 0) $
    .split (unitState 5 161 1126872 495043 0 .cone false (0)) (InternalStep.mk 1089970 494881 0) $
    .split (unitState 5 160 1089970 531783 0 .cone false (0)) (InternalStep.mk 1053712 531725 0) $
    .split (unitState 5 159 1053712 567983 0 .cone false (0)) (InternalStep.mk 1018236 567448 0) $
    .split (unitState 5 158 1018236 602924 0 .cone false (0)) (InternalStep.mk 983313 602790 0) $
    .split (unitState 5 157 983313 637713 0 .cone false (0)) (InternalStep.mk 949065 637463 0) $
    .split (unitState 5 156 949065 671711 0 .cone false (0)) (InternalStep.mk 915408 671647 0) $
    .split (unitState 5 155 915408 705304 0 .cone false (0)) (InternalStep.mk 882446 704981 0) $
    .split (unitState 5 154 882446 737943 0 .cone false (0)) (InternalStep.mk 850080 737723 0) $
    .split (unitState 5 153 850080 770089 0 .cone false (0)) (InternalStep.mk 818397 769595 0) $
    .split (unitState 5 152 818397 801278 0 .cone false (0)) (InternalStep.mk 787208 801230 0) $
    .split (unitState 5 151 787208 832419 0 .cone false (0)) (InternalStep.mk 756661 832198 0) $
    .split (unitState 5 150 756661 862745 0 .cone false (0)) (InternalStep.mk 726705 862523 0) $
    .split (unitState 5 149 726705 892479 0 .cone false (0)) (InternalStep.mk 697320 892305 0) $
    .split (unitState 5 148 697320 921690 0 .cone false (0)) (InternalStep.mk 668479 921641 0) $
    .split (unitState 5 147 668479 950482 0 .cone false (0)) (InternalStep.mk 640332 949932 0) $
    .split (unitState 5 146 640332 978079 0 .cone false (0)) (InternalStep.mk 612616 978043 0) $
    .split (unitState 5 145 612616 1005759 0 .cone false (0)) (InternalStep.mk 585539 1005381 0) $
    .split (unitState 5 144 585539 1032458 0 .cone false (0)) (InternalStep.mk 558936 1032364 0) $
    .split (unitState 5 143 558936 1058967 0 .cone false (0)) (InternalStep.mk 532961 1058516 0) $
    .split (unitState 5 142 532961 1084491 0 .cone false (0)) (InternalStep.mk 507437 1084357 0) $
    .split (unitState 5 141 507437 1109881 0 .cone false (0)) (InternalStep.mk 482502 1109487 0) $
    .split (unitState 5 140 482502 1134422 0 .cone false (0)) (InternalStep.mk 458003 1134347 0) $
    .split (unitState 5 139 458003 1158846 0 .cone false (0)) (InternalStep.mk 434097 1158438 0) $
    .split (unitState 5 138 434097 1182344 0 .cone false (0)) (InternalStep.mk 410619 1182230 0) $
    .split (unitState 5 137 410619 1205708 0 .cone false (0)) (InternalStep.mk 387710 1205300 0) $
    .split (unitState 5 136 387710 1228209 0 .cone false (0)) (InternalStep.mk 365194 1228178 0) $
    .split (unitState 5 135 365194 1250694 0 .cone false (0)) (InternalStep.mk 343197 1250512 0) $
    .split (unitState 5 134 343197 1272509 0 .cone false (0)) (InternalStep.mk 321667 1272355 0) $
    .split (unitState 5 133 321667 1293885 0 .cone false (0)) (InternalStep.mk 300580 1293827 0) $
    .split (unitState 5 132 300580 1314914 0 .cone false (0)) (InternalStep.mk 279939 1314913 0) $
    .split (unitState 5 131 279939 1335554 0 .cone false (0)) (InternalStep.mk 259773 1335468 0) $
    .split (unitState 5 130 259773 1355634 0 .cone false (0)) (InternalStep.mk 240071 1355480 0) $
    .split (unitState 5 129 240071 1375182 0 .cone false (0)) (InternalStep.mk 220848 1374874 0) $
    .split (unitState 5 128 220848 1394097 0 .cone false (0)) (InternalStep.mk 201984 1394085 0) $
    .split (unitState 5 127 201984 1412949 0 .cone false (0)) (InternalStep.mk 183642 1412560 0) $
    .split (unitState 5 126 183642 1430902 0 .cone false (0)) (InternalStep.mk 165627 1430884 0) $
    .split (unitState 5 125 165627 1448899 0 .cone false (0)) (InternalStep.mk 148025 1448885 0) $
    .split (unitState 5 124 148025 1466487 0 .cone false (0)) (InternalStep.mk 130851 1466392 0) $
    .split (unitState 5 123 130851 1483566 0 .cone false (0)) (InternalStep.mk 114144 1483210 0) $
    .split (unitState 5 122 114144 1499917 0 .cone false (0)) (InternalStep.mk 97783 1499755 0) $
    .split (unitState 5 121 97783 1516116 0 .cone false (0)) (InternalStep.mk 81796 1516012 0) $
    .split (unitState 5 120 81796 1531999 0 .cone false (0)) (InternalStep.mk 66174 1531964 0) $
    .split (unitState 5 119 66174 1547586 0 .cone false (0)) (InternalStep.mk 50932 1547536 0) $
    .split (unitState 5 118 50932 1562778 0 .cone false (0)) (InternalStep.mk 36049 1562772 0) $
    .split (unitState 5 117 36049 1577655 0 .cone false (0)) (InternalStep.mk 21645 1577193 0) $
    .split (unitState 5 116 21645 1591597 0 .cone false (0)) (InternalStep.mk 7511 1591484 0) $
    .terminal (unitState 5 115 7511 1605618 0 .cone false (0)) (.paired 1580639 23 24933)
  right :=
    .split (unitState 173 4 45295 1579139 115 .tangent true (0)) (InternalStep.mk 0 177660 0) $
    .split (unitState 173 3 0 222955 115 .cone true (0)) (InternalStep.mk 0 5075 0) $
    .terminal (unitState 173 2 0 5075 0 .cone true (0)) .square

def root_174_1661872 : RootRecord where
  key := ⟨5, 174, 1661872⟩
  split := ⟨false, 1615450, 46422, unitBlocks 684, (-148), 0⟩
  left :=
    .split (unitState 5 173 1615450 44370 684 .enhanced false (-148)) (InternalStep.mk 1569975 43718 0) $
    .split (unitState 5 172 1569975 89193 684 .cone false (0)) (InternalStep.mk 1525640 89125 0) $
    .split (unitState 5 171 1525640 133460 0 .cone false (0)) (InternalStep.mk 1481544 133425 0) $
    .split (unitState 5 170 1481544 177521 0 .cone false (0)) (InternalStep.mk 1438234 177361 0) $
    .split (unitState 5 169 1438234 220671 0 .cone false (0)) (InternalStep.mk 1395771 220109 0) $
    .split (unitState 5 168 1395771 262572 0 .cone false (0)) (InternalStep.mk 1353912 262540 0) $
    .split (unitState 5 167 1353912 304399 0 .cone false (0)) (InternalStep.mk 1312787 304346 0) $
    .split (unitState 5 166 1312787 345471 0 .cone false (0)) (InternalStep.mk 1272390 345387 0) $
    .split (unitState 5 165 1272390 385784 0 .cone false (0)) (InternalStep.mk 1232748 385528 0) $
    .split (unitState 5 164 1232748 425170 0 .cone false (0)) (InternalStep.mk 1193756 425126 0) $
    .split (unitState 5 163 1193756 464118 0 .cone false (0)) (InternalStep.mk 1155507 463883 0) $
    .split (unitState 5 162 1155507 502132 0 .cone false (0)) (InternalStep.mk 1117962 501828 0) $
    .split (unitState 5 161 1117962 539373 0 .cone false (0)) (InternalStep.mk 1081115 538991 0) $
    .split (unitState 5 160 1081115 575838 0 .cone false (0)) (InternalStep.mk 1044872 575719 0) $
    .split (unitState 5 159 1044872 611962 0 .cone false (0)) (InternalStep.mk 1009332 611680 0) $
    .split (unitState 5 158 1009332 647220 0 .cone false (0)) (InternalStep.mk 974386 647176 0) $
    .split (unitState 5 157 974386 682122 0 .cone false (0)) (InternalStep.mk 940116 681958 0) $
    .split (unitState 5 156 940116 716228 0 .cone false (0)) (InternalStep.mk 906477 716091 0) $
    .split (unitState 5 155 906477 749730 0 .cone false (0)) (InternalStep.mk 873456 749640 0) $
    .split (unitState 5 154 873456 782661 0 .cone false (0)) (InternalStep.mk 841071 782515 0) $
    .split (unitState 5 153 841071 814900 0 .cone false (0)) (InternalStep.mk 809370 814476 0) $
    .split (unitState 5 152 809370 846177 0 .cone false (0)) (InternalStep.mk 778202 846044 0) $
    .split (unitState 5 151 778202 877212 0 .cone false (0)) (InternalStep.mk 747601 877204 0) $
    .split (unitState 5 150 747601 907805 0 .cone false (0)) (InternalStep.mk 717630 907641 0) $
    .split (unitState 5 149 717630 937612 0 .cone false (0)) (InternalStep.mk 688231 937492 0) $
    .split (unitState 5 148 688231 966891 0 .cone false (0)) (InternalStep.mk 659414 966745 0) $
    .split (unitState 5 147 659414 995562 0 .cone false (0)) (InternalStep.mk 631218 995205 0) $
    .split (unitState 5 146 631218 1023401 0 .cone false (0)) (InternalStep.mk 603564 1023117 0) $
    .split (unitState 5 145 603564 1050771 0 .cone false (0)) (InternalStep.mk 576404 1050721 0) $
    .split (unitState 5 144 576404 1077881 0 .cone false (0)) (InternalStep.mk 549792 1077821 0) $
    .split (unitState 5 143 549792 1104433 0 .cone false (0)) (InternalStep.mk 523809 1104012 0) $
    .split (unitState 5 142 523809 1129995 0 .cone false (0)) (InternalStep.mk 498278 1129887 0) $
    .split (unitState 5 141 498278 1155418 0 .cone false (0)) (InternalStep.mk 473337 1155046 0) $
    .split (unitState 5 140 473337 1179987 0 .cone false (0)) (InternalStep.mk 448833 1179930 0) $
    .split (unitState 5 139 448833 1204434 0 .cone false (0)) (InternalStep.mk 424923 1204040 0) $
    .split (unitState 5 138 424923 1227950 0 .cone false (0)) (InternalStep.mk 401442 1227846 0) $
    .split (unitState 5 137 401442 1251327 0 .cone false (0)) (InternalStep.mk 378531 1250925 0) $
    .split (unitState 5 136 378531 1273836 0 .cone false (0)) (InternalStep.mk 356014 1273807 0) $
    .split (unitState 5 135 356014 1296324 0 .cone false (0)) (InternalStep.mk 334017 1296140 0) $
    .split (unitState 5 134 334017 1318137 0 .cone false (0)) (InternalStep.mk 312488 1317977 0) $
    .split (unitState 5 133 312488 1339506 0 .cone false (0)) (InternalStep.mk 291403 1339438 0) $
    .split (unitState 5 132 291403 1360523 0 .cone false (0)) (InternalStep.mk 270765 1360508 0) $
    .split (unitState 5 131 270765 1381146 0 .cone false (0)) (InternalStep.mk 250603 1381042 0) $
    .split (unitState 5 130 250603 1401204 0 .cone false (0)) (InternalStep.mk 230906 1401028 0) $
    .split (unitState 5 129 230906 1420725 0 .cone false (0)) (InternalStep.mk 211689 1420391 0) $
    .split (unitState 5 128 211689 1439608 0 .cone false (0)) (InternalStep.mk 192832 1439566 0) $
    .split (unitState 5 127 192832 1458423 0 .cone false (0)) (InternalStep.mk 174498 1458000 0) $
    .split (unitState 5 126 174498 1476334 0 .cone false (0)) (InternalStep.mk 156492 1476278 0) $
    .split (unitState 5 125 156492 1494284 0 .cone false (0)) (InternalStep.mk 138900 1494228 0) $
    .split (unitState 5 124 138900 1511820 0 .cone false (0)) (InternalStep.mk 121706 1511802 0) $
    .split (unitState 5 123 121706 1528996 0 .cone false (0)) (InternalStep.mk 104919 1528955 0) $
    .split (unitState 5 122 104919 1545742 0 .cone false (0)) (InternalStep.mk 88572 1545522 0) $
    .split (unitState 5 121 88572 1561869 0 .cone false (0)) (InternalStep.mk 72600 1561703 0) $
    .split (unitState 5 120 72600 1577675 0 .cone false (0)) (InternalStep.mk 56994 1577574 0) $
    .split (unitState 5 119 56994 1593180 0 .cone false (0)) (InternalStep.mk 41769 1593060 0) $
    .split (unitState 5 118 41769 1608285 0 .cone false (0)) (InternalStep.mk 26904 1608205 0) $
    .split (unitState 5 117 26904 1623070 0 .cone false (0)) (InternalStep.mk 12402 1622994 0) $
    .terminal (unitState 5 116 12402 1637496 0 .cone false (0)) (.paired 1630512 0 6984)
  right :=
    .split (unitState 174 4 44370 1615450 684 .tangent true (0)) (InternalStep.mk 4 180209 0) $
    .split (unitState 174 3 4 224575 684 .cone true (0)) (InternalStep.mk 1 5014 0) $
    .terminal (unitState 174 2 1 5017 0 .cone true (0)) .square

def root_174_1661873 : RootRecord where
  key := ⟨5, 174, 1661873⟩
  split := ⟨false, 1615451, 46422, unitBlocks 689, (723), 0⟩
  left :=
    .split (unitState 5 173 1615451 44355 689 .enhanced false (723)) (InternalStep.mk 1569975 43702 0) $
    .split (unitState 5 172 1569975 89178 689 .cone false (0)) (InternalStep.mk 1525640 89125 0) $
    .split (unitState 5 171 1525640 133460 0 .cone false (0)) (InternalStep.mk 1481544 133425 0) $
    .split (unitState 5 170 1481544 177521 0 .cone false (0)) (InternalStep.mk 1438234 177361 0) $
    .split (unitState 5 169 1438234 220671 0 .cone false (0)) (InternalStep.mk 1395771 220109 0) $
    .split (unitState 5 168 1395771 262572 0 .cone false (0)) (InternalStep.mk 1353912 262540 0) $
    .split (unitState 5 167 1353912 304399 0 .cone false (0)) (InternalStep.mk 1312787 304346 0) $
    .split (unitState 5 166 1312787 345471 0 .cone false (0)) (InternalStep.mk 1272390 345387 0) $
    .split (unitState 5 165 1272390 385784 0 .cone false (0)) (InternalStep.mk 1232748 385528 0) $
    .split (unitState 5 164 1232748 425170 0 .cone false (0)) (InternalStep.mk 1193756 425126 0) $
    .split (unitState 5 163 1193756 464118 0 .cone false (0)) (InternalStep.mk 1155507 463883 0) $
    .split (unitState 5 162 1155507 502132 0 .cone false (0)) (InternalStep.mk 1117962 501828 0) $
    .split (unitState 5 161 1117962 539373 0 .cone false (0)) (InternalStep.mk 1081115 538991 0) $
    .split (unitState 5 160 1081115 575838 0 .cone false (0)) (InternalStep.mk 1044872 575719 0) $
    .split (unitState 5 159 1044872 611962 0 .cone false (0)) (InternalStep.mk 1009332 611680 0) $
    .split (unitState 5 158 1009332 647220 0 .cone false (0)) (InternalStep.mk 974386 647176 0) $
    .split (unitState 5 157 974386 682122 0 .cone false (0)) (InternalStep.mk 940116 681958 0) $
    .split (unitState 5 156 940116 716228 0 .cone false (0)) (InternalStep.mk 906477 716091 0) $
    .split (unitState 5 155 906477 749730 0 .cone false (0)) (InternalStep.mk 873456 749640 0) $
    .split (unitState 5 154 873456 782661 0 .cone false (0)) (InternalStep.mk 841071 782515 0) $
    .split (unitState 5 153 841071 814900 0 .cone false (0)) (InternalStep.mk 809370 814476 0) $
    .split (unitState 5 152 809370 846177 0 .cone false (0)) (InternalStep.mk 778202 846044 0) $
    .split (unitState 5 151 778202 877212 0 .cone false (0)) (InternalStep.mk 747601 877204 0) $
    .split (unitState 5 150 747601 907805 0 .cone false (0)) (InternalStep.mk 717630 907641 0) $
    .split (unitState 5 149 717630 937612 0 .cone false (0)) (InternalStep.mk 688231 937492 0) $
    .split (unitState 5 148 688231 966891 0 .cone false (0)) (InternalStep.mk 659414 966745 0) $
    .split (unitState 5 147 659414 995562 0 .cone false (0)) (InternalStep.mk 631218 995205 0) $
    .split (unitState 5 146 631218 1023401 0 .cone false (0)) (InternalStep.mk 603564 1023117 0) $
    .split (unitState 5 145 603564 1050771 0 .cone false (0)) (InternalStep.mk 576404 1050721 0) $
    .split (unitState 5 144 576404 1077881 0 .cone false (0)) (InternalStep.mk 549792 1077821 0) $
    .split (unitState 5 143 549792 1104433 0 .cone false (0)) (InternalStep.mk 523809 1104012 0) $
    .split (unitState 5 142 523809 1129995 0 .cone false (0)) (InternalStep.mk 498278 1129887 0) $
    .split (unitState 5 141 498278 1155418 0 .cone false (0)) (InternalStep.mk 473337 1155046 0) $
    .split (unitState 5 140 473337 1179987 0 .cone false (0)) (InternalStep.mk 448833 1179930 0) $
    .split (unitState 5 139 448833 1204434 0 .cone false (0)) (InternalStep.mk 424923 1204040 0) $
    .split (unitState 5 138 424923 1227950 0 .cone false (0)) (InternalStep.mk 401442 1227846 0) $
    .split (unitState 5 137 401442 1251327 0 .cone false (0)) (InternalStep.mk 378531 1250925 0) $
    .split (unitState 5 136 378531 1273836 0 .cone false (0)) (InternalStep.mk 356014 1273807 0) $
    .split (unitState 5 135 356014 1296324 0 .cone false (0)) (InternalStep.mk 334017 1296140 0) $
    .split (unitState 5 134 334017 1318137 0 .cone false (0)) (InternalStep.mk 312488 1317977 0) $
    .split (unitState 5 133 312488 1339506 0 .cone false (0)) (InternalStep.mk 291403 1339438 0) $
    .split (unitState 5 132 291403 1360523 0 .cone false (0)) (InternalStep.mk 270765 1360508 0) $
    .split (unitState 5 131 270765 1381146 0 .cone false (0)) (InternalStep.mk 250603 1381042 0) $
    .split (unitState 5 130 250603 1401204 0 .cone false (0)) (InternalStep.mk 230906 1401028 0) $
    .split (unitState 5 129 230906 1420725 0 .cone false (0)) (InternalStep.mk 211689 1420391 0) $
    .split (unitState 5 128 211689 1439608 0 .cone false (0)) (InternalStep.mk 192832 1439566 0) $
    .split (unitState 5 127 192832 1458423 0 .cone false (0)) (InternalStep.mk 174498 1458000 0) $
    .split (unitState 5 126 174498 1476334 0 .cone false (0)) (InternalStep.mk 156492 1476278 0) $
    .split (unitState 5 125 156492 1494284 0 .cone false (0)) (InternalStep.mk 138900 1494228 0) $
    .split (unitState 5 124 138900 1511820 0 .cone false (0)) (InternalStep.mk 121706 1511802 0) $
    .split (unitState 5 123 121706 1528996 0 .cone false (0)) (InternalStep.mk 104919 1528955 0) $
    .split (unitState 5 122 104919 1545742 0 .cone false (0)) (InternalStep.mk 88572 1545522 0) $
    .split (unitState 5 121 88572 1561869 0 .cone false (0)) (InternalStep.mk 72600 1561703 0) $
    .split (unitState 5 120 72600 1577675 0 .cone false (0)) (InternalStep.mk 56994 1577574 0) $
    .split (unitState 5 119 56994 1593180 0 .cone false (0)) (InternalStep.mk 41769 1593060 0) $
    .split (unitState 5 118 41769 1608285 0 .cone false (0)) (InternalStep.mk 26904 1608205 0) $
    .split (unitState 5 117 26904 1623070 0 .cone false (0)) (InternalStep.mk 12402 1622994 0) $
    .terminal (unitState 5 116 12402 1637496 0 .cone false (0)) (.paired 1630512 0 6984)
  right :=
    .split (unitState 174 4 44355 1615451 689 .tangent true (0)) (InternalStep.mk 4 180209 0) $
    .split (unitState 174 3 4 224560 689 .cone true (0)) (InternalStep.mk 1 5014 0) $
    .terminal (unitState 174 2 1 5017 0 .cone true (0)) .square

def root_175_1699597 : RootRecord where
  key := ⟨5, 175, 1699597⟩
  split := ⟨false, 1652385, 47212, unitBlocks 661, (-564), 0⟩
  left :=
    .split (unitState 5 174 1652385 45229 661 .enhanced false (-564)) (InternalStep.mk 1606020 45012 0) $
    .split (unitState 5 173 1606020 91377 661 .cone false (0)) (InternalStep.mk 1560979 90976 0) $
    .split (unitState 5 172 1560979 136017 0 .cone false (0)) (InternalStep.mk 1516137 135912 0) $
    .split (unitState 5 171 1516137 180754 0 .cone false (0)) (InternalStep.mk 1472139 180328 0) $
    .split (unitState 5 170 1472139 224326 0 .cone false (0)) (InternalStep.mk 1428799 224284 0) $
    .split (unitState 5 169 1428799 267624 0 .cone false (0)) (InternalStep.mk 1386307 267176 0) $
    .split (unitState 5 168 1386307 309668 0 .cone false (0)) (InternalStep.mk 1344462 309579 0) $
    .split (unitState 5 167 1344462 351424 0 .cone false (0)) (InternalStep.mk 1303435 350980 0) $
    .split (unitState 5 166 1303435 392007 0 .cone false (0)) (InternalStep.mk 1263094 391699 0) $
    .split (unitState 5 165 1263094 432040 0 .cone false (0)) (InternalStep.mk 1223508 431560 0) $
    .split (unitState 5 164 1223508 471146 0 .cone false (0)) (InternalStep.mk 1184531 471041 0) $
    .split (unitState 5 163 1184531 510018 0 .cone false (0)) (InternalStep.mk 1146379 509396 0) $
    .split (unitState 5 162 1146379 547548 0 .cone false (0)) (InternalStep.mk 1108809 547342 0) $
    .split (unitState 5 161 1108809 584912 0 .cone false (0)) (InternalStep.mk 1071938 584624 0) $
    .split (unitState 5 160 1071938 621495 0 .cone false (0)) (InternalStep.mk 1035672 621466 0) $
    .split (unitState 5 159 1035672 657732 0 .cone false (0)) (InternalStep.mk 1000110 657536 0) $
    .split (unitState 5 158 1000110 693098 0 .cone false (0)) (InternalStep.mk 965222 692822 0) $
    .split (unitState 5 157 965222 727710 0 .cone false (0)) (InternalStep.mk 931010 727314 0) $
    .split (unitState 5 156 931010 761526 0 .cone false (0)) (InternalStep.mk 897351 761467 0) $
    .split (unitState 5 155 897351 795126 0 .cone false (0)) (InternalStep.mk 864311 795110 0) $
    .split (unitState 5 154 864311 828150 0 .cone false (0)) (InternalStep.mk 831908 828074 0) $
    .split (unitState 5 153 831908 860477 0 .cone false (0)) (InternalStep.mk 800190 860119 0) $
    .split (unitState 5 152 800190 891837 0 .cone false (0)) (InternalStep.mk 769006 891766 0) $
    .split (unitState 5 151 769006 922950 0 .cone false (0)) (InternalStep.mk 738541 922400 0) $
    .split (unitState 5 150 738541 952865 0 .cone false (0)) (InternalStep.mk 708555 952759 0) $
    .split (unitState 5 149 708555 982745 0 .cone false (0)) (InternalStep.mk 679142 982679 0) $
    .split (unitState 5 148 679142 1012092 0 .cone false (0)) (InternalStep.mk 650312 1011996 0) $
    .split (unitState 5 147 650312 1040826 0 .cone false (0)) (InternalStep.mk 622104 1040515 0) $
    .split (unitState 5 146 622104 1068723 0 .cone false (0)) (InternalStep.mk 594439 1068481 0) $
    .split (unitState 5 145 594439 1096146 0 .cone false (0)) (InternalStep.mk 567269 1096134 0) $
    .split (unitState 5 144 567269 1123304 0 .cone false (0)) (InternalStep.mk 540648 1123278 0) $
    .split (unitState 5 143 540648 1149899 0 .cone false (0)) (InternalStep.mk 514657 1149508 0) $
    .split (unitState 5 142 514657 1175499 0 .cone false (0)) (InternalStep.mk 489119 1175417 0) $
    .split (unitState 5 141 489119 1200955 0 .cone false (0)) (InternalStep.mk 464172 1200605 0) $
    .split (unitState 5 140 464172 1225552 0 .cone false (0)) (InternalStep.mk 439663 1225513 0) $
    .split (unitState 5 139 439663 1250022 0 .cone false (0)) (InternalStep.mk 415749 1249642 0) $
    .split (unitState 5 138 415749 1273556 0 .cone false (0)) (InternalStep.mk 392265 1273462 0) $
    .split (unitState 5 137 392265 1296946 0 .cone false (0)) (InternalStep.mk 369352 1296550 0) $
    .split (unitState 5 136 369352 1319463 0 .cone false (0)) (InternalStep.mk 346834 1319436 0) $
    .split (unitState 5 135 346834 1341954 0 .cone false (0)) (InternalStep.mk 324837 1341768 0) $
    .split (unitState 5 134 324837 1363765 0 .cone false (0)) (InternalStep.mk 303309 1363599 0) $
    .split (unitState 5 133 303309 1385127 0 .cone false (0)) (InternalStep.mk 282226 1385049 0) $
    .split (unitState 5 132 282226 1406132 0 .cone false (0)) (InternalStep.mk 261591 1406103 0) $
    .split (unitState 5 131 261591 1426738 0 .cone false (0)) (InternalStep.mk 241433 1426616 0) $
    .split (unitState 5 130 241433 1446774 0 .cone false (0)) (InternalStep.mk 221741 1446576 0) $
    .split (unitState 5 129 221741 1466268 0 .cone false (0)) (InternalStep.mk 202530 1465908 0) $
    .split (unitState 5 128 202530 1485119 0 .cone false (0)) (InternalStep.mk 183680 1485047 0) $
    .split (unitState 5 127 183680 1503897 0 .cone false (0)) (InternalStep.mk 165354 1503440 0) $
    .split (unitState 5 126 165354 1521766 0 .cone false (0)) (InternalStep.mk 147357 1521672 0) $
    .split (unitState 5 125 147357 1539669 0 .cone false (0)) (InternalStep.mk 129775 1539571 0) $
    .split (unitState 5 124 129775 1557153 0 .cone false (0)) (InternalStep.mk 112592 1557089 0) $
    .split (unitState 5 123 112592 1574272 0 .cone false (0)) (InternalStep.mk 95817 1574181 0) $
    .split (unitState 5 122 95817 1590956 0 .cone false (0)) (InternalStep.mk 79422 1590924 0) $
    .split (unitState 5 121 79422 1607319 0 .cone false (0)) (InternalStep.mk 63525 1606853 0) $
    .split (unitState 5 120 63525 1622750 0 .cone false (0)) (InternalStep.mk 47904 1622706 0) $
    .split (unitState 5 119 47904 1638327 0 .cone false (0)) (InternalStep.mk 32725 1638022 0) $
    .split (unitState 5 118 32725 1653201 0 .cone false (0)) (InternalStep.mk 17877 1653051 0) $
    .split (unitState 5 117 17877 1667899 0 .cone false (0)) (InternalStep.mk 3393 1667749 0) $
    .terminal (unitState 5 116 3393 1682233 0 .cone false (0)) (.paired 1639521 0 42712)
  right :=
    .split (unitState 175 4 45229 1652385 661 .tangent true (0)) (InternalStep.mk 0 183832 0) $
    .split (unitState 175 3 0 229061 661 .cone true (0)) (InternalStep.mk 0 5192 0) $
    .terminal (unitState 175 2 0 5192 0 .cone true (0)) .square

def records24 : List RootRecord := [root_171_1552457, root_172_1588308, root_172_1588309, root_173_1624778, root_173_1624779, root_174_1661872, root_174_1661873, root_175_1699597]

set_option maxHeartbeats 6000000 in
private theorem records24_checked_impl : records24.all RootRecord.degreeFiveChecked = true := by decide +kernel

theorem records24_checked : records24.all RootRecord.degreeFiveChecked = true := records24_checked_impl

end
end BDD.GeneralDegree.DegreeFive.Bridge
