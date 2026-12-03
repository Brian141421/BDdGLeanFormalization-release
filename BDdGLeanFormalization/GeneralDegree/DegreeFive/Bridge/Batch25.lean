module

public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Support

import all Mathlib.Data.List.Sort

namespace BDD.GeneralDegree.DegreeFive.Bridge

@[expose] public section
open UnitTransfer

set_option maxRecDepth 8192

def root_175_1699598 : RootRecord where
  key := ⟨5, 175, 1699598⟩
  split := ⟨false, 1652386, 47212, unitBlocks 666, (312), 0⟩
  left :=
    .split (unitState 5 174 1652386 45214 666 .enhanced false (312)) (InternalStep.mk 1606020 44996 0) $
    .split (unitState 5 173 1606020 91362 666 .cone false (0)) (InternalStep.mk 1560979 90976 0) $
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
    .split (unitState 175 4 45214 1652386 666 .tangent true (0)) (InternalStep.mk 0 183832 0) $
    .split (unitState 175 3 0 229046 666 .cone true (0)) (InternalStep.mk 0 5192 0) $
    .terminal (unitState 175 2 0 5192 0 .cone true (0)) .square

def root_176_1737961 : RootRecord where
  key := ⟨5, 176, 1737961⟩
  split := ⟨false, 1689951, 48010, unitBlocks 0, (-700), 0⟩
  left :=
    .split (unitState 5 175 1689951 48010 0 .enhanced false (-700)) (InternalStep.mk 1642760 47933 0) $
    .split (unitState 5 174 1642760 95124 0 .cone false (0)) (InternalStep.mk 1596363 95026 0) $
    .split (unitState 5 173 1596363 141423 0 .cone false (0)) (InternalStep.mk 1550772 141225 0) $
    .split (unitState 5 172 1550772 186816 0 .cone false (0)) (InternalStep.mk 1505946 186646 0) $
    .split (unitState 5 171 1505946 231472 0 .cone false (0)) (InternalStep.mk 1461879 231319 0) $
    .split (unitState 5 170 1461879 275386 0 .cone false (0)) (InternalStep.mk 1418599 275104 0) $
    .split (unitState 5 169 1418599 318384 0 .cone false (0)) (InternalStep.mk 1375998 318368 0) $
    .split (unitState 5 168 1375998 360969 0 .cone false (0)) (InternalStep.mk 1334172 360803 0) $
    .split (unitState 5 167 1334172 402629 0 .cone false (0)) (InternalStep.mk 1293081 402438 0) $
    .split (unitState 5 166 1293081 443529 0 .cone false (0)) (InternalStep.mk 1252719 443303 0) $
    .split (unitState 5 165 1252719 483665 0 .cone false (0)) (InternalStep.mk 1213113 483263 0) $
    .split (unitState 5 164 1213113 522869 0 .cone false (0)) (InternalStep.mk 1174117 522838 0) $
    .split (unitState 5 163 1174117 561834 0 .cone false (0)) (InternalStep.mk 1135947 561282 0) $
    .split (unitState 5 162 1135947 599452 0 .cone false (0)) (InternalStep.mk 1098360 599312 0) $
    .split (unitState 5 161 1098360 636899 0 .cone false (0)) (InternalStep.mk 1061473 636673 0) $
    .split (unitState 5 160 1061473 673560 0 .cone false (0)) (InternalStep.mk 1025232 673430 0) $
    .split (unitState 5 159 1025232 709671 0 .cone false (0)) (InternalStep.mk 989775 709056 0) $
    .split (unitState 5 158 989775 744513 0 .cone false (0)) (InternalStep.mk 954873 744291 0) $
    .split (unitState 5 157 954873 779193 0 .cone false (0)) (InternalStep.mk 920648 778847 0) $
    .split (unitState 5 156 920648 813072 0 .cone false (0)) (InternalStep.mk 886977 813059 0) $
    .split (unitState 5 155 886977 846730 0 .cone false (0)) (InternalStep.mk 854081 846140 0) $
    .split (unitState 5 154 854081 879036 0 .cone false (0)) (InternalStep.mk 821667 879002 0) $
    .split (unitState 5 153 821667 911416 0 .cone false (0)) (InternalStep.mk 789939 911096 0) $
    .split (unitState 5 152 789939 942824 0 .cone false (0)) (InternalStep.mk 758746 942787 0) $
    .split (unitState 5 151 758746 973980 0 .cone false (0)) (InternalStep.mk 728273 973460 0) $
    .split (unitState 5 150 728273 1003933 0 .cone false (0)) (InternalStep.mk 698280 1003853 0) $
    .split (unitState 5 149 698280 1033846 0 .cone false (0)) (InternalStep.mk 668861 1033802 0) $
    .split (unitState 5 148 668861 1063221 0 .cone false (0)) (InternalStep.mk 640026 1063143 0) $
    .split (unitState 5 147 640026 1091978 0 .cone false (0)) (InternalStep.mk 611814 1091681 0) $
    .split (unitState 5 146 611814 1119893 0 .cone false (0)) (InternalStep.mk 584146 1119661 0) $
    .split (unitState 5 145 584146 1147329 0 .cone false (0)) (InternalStep.mk 556974 1147323 0) $
    .split (unitState 5 144 556974 1174495 0 .cone false (0)) (InternalStep.mk 530352 1174471 0) $
    .split (unitState 5 143 530352 1201093 0 .cone false (0)) (InternalStep.mk 504361 1200700 0) $
    .split (unitState 5 142 504361 1226691 0 .cone false (0)) (InternalStep.mk 478824 1226603 0) $
    .split (unitState 5 141 478824 1252140 0 .cone false (0)) (InternalStep.mk 453879 1251780 0) $
    .split (unitState 5 140 453879 1276725 0 .cone false (0)) (InternalStep.mk 429373 1276672 0) $
    .split (unitState 5 139 429373 1301178 0 .cone false (0)) (InternalStep.mk 405463 1300780 0) $
    .split (unitState 5 138 405463 1324690 0 .cone false (0)) (InternalStep.mk 381984 1324574 0) $
    .split (unitState 5 137 381984 1348053 0 .cone false (0)) (InternalStep.mk 359077 1347631 0) $
    .split (unitState 5 136 359077 1370538 0 .cone false (0)) (InternalStep.mk 336566 1370481 0) $
    .split (unitState 5 135 336566 1392992 0 .cone false (0)) (InternalStep.mk 314577 1392772 0) $
    .split (unitState 5 134 314577 1414761 0 .cone false (0)) (InternalStep.mk 293058 1414557 0) $
    .split (unitState 5 133 293058 1436076 0 .cone false (0)) (InternalStep.mk 271985 1435956 0) $
    .split (unitState 5 132 271985 1457029 0 .cone false (0)) (InternalStep.mk 251361 1456954 0) $
    .split (unitState 5 131 251361 1477578 0 .cone false (0)) (InternalStep.mk 231215 1477406 0) $
    .split (unitState 5 130 231215 1497552 0 .cone false (0)) (InternalStep.mk 211536 1497300 0) $
    .split (unitState 5 129 211536 1516979 0 .cone false (0)) (InternalStep.mk 192339 1516561 0) $
    .split (unitState 5 128 192339 1535758 0 .cone false (0)) (InternalStep.mk 173472 1535751 0) $
    .split (unitState 5 127 173472 1554618 0 .cone false (0)) (InternalStep.mk 155067 1554472 0) $
    .split (unitState 5 126 155067 1572877 0 .cone false (0)) (InternalStep.mk 137088 1572709 0) $
    .split (unitState 5 125 137088 1590688 0 .cone false (0)) (InternalStep.mk 119525 1590512 0) $
    .split (unitState 5 124 119525 1608075 0 .cone false (0)) (InternalStep.mk 102331 1608052 0) $
    .split (unitState 5 123 102331 1625246 0 .cone false (0)) (InternalStep.mk 85608 1624946 0) $
    .split (unitState 5 122 85608 1641669 0 .cone false (0)) (InternalStep.mk 69235 1641547 0) $
    .split (unitState 5 121 69235 1657920 0 .cone false (0)) (InternalStep.mk 53240 1657840 0) $
    .split (unitState 5 120 53240 1673835 0 .cone false (0)) (InternalStep.mk 37614 1673808 0) $
    .split (unitState 5 119 37614 1689434 0 .cone false (0)) (InternalStep.mk 22372 1689376 0) $
    .split (unitState 5 118 22372 1704618 0 .cone false (0)) (InternalStep.mk 7493 1704588 0) $
    .terminal (unitState 5 117 7493 1719467 0 .cone false (0)) (.paired 1691589 0 27878)
  right :=
    .split (unitState 176 4 48010 1689951 0 .tangent true (0)) (InternalStep.mk 1 186841 0) $
    .split (unitState 176 3 1 234850 0 .cone true (0)) (InternalStep.mk 0 5250 0) $
    .terminal (unitState 176 2 0 5251 0 .cone true (0)) .square

def root_176_1737962 : RootRecord where
  key := ⟨5, 176, 1737962⟩
  split := ⟨false, 1689952, 48010, unitBlocks 5, (181), 0⟩
  left :=
    .split (unitState 5 175 1689952 47995 5 .enhanced false (181)) (InternalStep.mk 1642760 47917 0) $
    .split (unitState 5 174 1642760 95109 5 .cone false (0)) (InternalStep.mk 1596363 95026 0) $
    .split (unitState 5 173 1596363 141423 0 .cone false (0)) (InternalStep.mk 1550772 141225 0) $
    .split (unitState 5 172 1550772 186816 0 .cone false (0)) (InternalStep.mk 1505946 186646 0) $
    .split (unitState 5 171 1505946 231472 0 .cone false (0)) (InternalStep.mk 1461879 231319 0) $
    .split (unitState 5 170 1461879 275386 0 .cone false (0)) (InternalStep.mk 1418599 275104 0) $
    .split (unitState 5 169 1418599 318384 0 .cone false (0)) (InternalStep.mk 1375998 318368 0) $
    .split (unitState 5 168 1375998 360969 0 .cone false (0)) (InternalStep.mk 1334172 360803 0) $
    .split (unitState 5 167 1334172 402629 0 .cone false (0)) (InternalStep.mk 1293081 402438 0) $
    .split (unitState 5 166 1293081 443529 0 .cone false (0)) (InternalStep.mk 1252719 443303 0) $
    .split (unitState 5 165 1252719 483665 0 .cone false (0)) (InternalStep.mk 1213113 483263 0) $
    .split (unitState 5 164 1213113 522869 0 .cone false (0)) (InternalStep.mk 1174117 522838 0) $
    .split (unitState 5 163 1174117 561834 0 .cone false (0)) (InternalStep.mk 1135947 561282 0) $
    .split (unitState 5 162 1135947 599452 0 .cone false (0)) (InternalStep.mk 1098360 599312 0) $
    .split (unitState 5 161 1098360 636899 0 .cone false (0)) (InternalStep.mk 1061473 636673 0) $
    .split (unitState 5 160 1061473 673560 0 .cone false (0)) (InternalStep.mk 1025232 673430 0) $
    .split (unitState 5 159 1025232 709671 0 .cone false (0)) (InternalStep.mk 989775 709056 0) $
    .split (unitState 5 158 989775 744513 0 .cone false (0)) (InternalStep.mk 954873 744291 0) $
    .split (unitState 5 157 954873 779193 0 .cone false (0)) (InternalStep.mk 920648 778847 0) $
    .split (unitState 5 156 920648 813072 0 .cone false (0)) (InternalStep.mk 886977 813059 0) $
    .split (unitState 5 155 886977 846730 0 .cone false (0)) (InternalStep.mk 854081 846140 0) $
    .split (unitState 5 154 854081 879036 0 .cone false (0)) (InternalStep.mk 821667 879002 0) $
    .split (unitState 5 153 821667 911416 0 .cone false (0)) (InternalStep.mk 789939 911096 0) $
    .split (unitState 5 152 789939 942824 0 .cone false (0)) (InternalStep.mk 758746 942787 0) $
    .split (unitState 5 151 758746 973980 0 .cone false (0)) (InternalStep.mk 728273 973460 0) $
    .split (unitState 5 150 728273 1003933 0 .cone false (0)) (InternalStep.mk 698280 1003853 0) $
    .split (unitState 5 149 698280 1033846 0 .cone false (0)) (InternalStep.mk 668861 1033802 0) $
    .split (unitState 5 148 668861 1063221 0 .cone false (0)) (InternalStep.mk 640026 1063143 0) $
    .split (unitState 5 147 640026 1091978 0 .cone false (0)) (InternalStep.mk 611814 1091681 0) $
    .split (unitState 5 146 611814 1119893 0 .cone false (0)) (InternalStep.mk 584146 1119661 0) $
    .split (unitState 5 145 584146 1147329 0 .cone false (0)) (InternalStep.mk 556974 1147323 0) $
    .split (unitState 5 144 556974 1174495 0 .cone false (0)) (InternalStep.mk 530352 1174471 0) $
    .split (unitState 5 143 530352 1201093 0 .cone false (0)) (InternalStep.mk 504361 1200700 0) $
    .split (unitState 5 142 504361 1226691 0 .cone false (0)) (InternalStep.mk 478824 1226603 0) $
    .split (unitState 5 141 478824 1252140 0 .cone false (0)) (InternalStep.mk 453879 1251780 0) $
    .split (unitState 5 140 453879 1276725 0 .cone false (0)) (InternalStep.mk 429373 1276672 0) $
    .split (unitState 5 139 429373 1301178 0 .cone false (0)) (InternalStep.mk 405463 1300780 0) $
    .split (unitState 5 138 405463 1324690 0 .cone false (0)) (InternalStep.mk 381984 1324574 0) $
    .split (unitState 5 137 381984 1348053 0 .cone false (0)) (InternalStep.mk 359077 1347631 0) $
    .split (unitState 5 136 359077 1370538 0 .cone false (0)) (InternalStep.mk 336566 1370481 0) $
    .split (unitState 5 135 336566 1392992 0 .cone false (0)) (InternalStep.mk 314577 1392772 0) $
    .split (unitState 5 134 314577 1414761 0 .cone false (0)) (InternalStep.mk 293058 1414557 0) $
    .split (unitState 5 133 293058 1436076 0 .cone false (0)) (InternalStep.mk 271985 1435956 0) $
    .split (unitState 5 132 271985 1457029 0 .cone false (0)) (InternalStep.mk 251361 1456954 0) $
    .split (unitState 5 131 251361 1477578 0 .cone false (0)) (InternalStep.mk 231215 1477406 0) $
    .split (unitState 5 130 231215 1497552 0 .cone false (0)) (InternalStep.mk 211536 1497300 0) $
    .split (unitState 5 129 211536 1516979 0 .cone false (0)) (InternalStep.mk 192339 1516561 0) $
    .split (unitState 5 128 192339 1535758 0 .cone false (0)) (InternalStep.mk 173472 1535751 0) $
    .split (unitState 5 127 173472 1554618 0 .cone false (0)) (InternalStep.mk 155067 1554472 0) $
    .split (unitState 5 126 155067 1572877 0 .cone false (0)) (InternalStep.mk 137088 1572709 0) $
    .split (unitState 5 125 137088 1590688 0 .cone false (0)) (InternalStep.mk 119525 1590512 0) $
    .split (unitState 5 124 119525 1608075 0 .cone false (0)) (InternalStep.mk 102331 1608052 0) $
    .split (unitState 5 123 102331 1625246 0 .cone false (0)) (InternalStep.mk 85608 1624946 0) $
    .split (unitState 5 122 85608 1641669 0 .cone false (0)) (InternalStep.mk 69235 1641547 0) $
    .split (unitState 5 121 69235 1657920 0 .cone false (0)) (InternalStep.mk 53240 1657840 0) $
    .split (unitState 5 120 53240 1673835 0 .cone false (0)) (InternalStep.mk 37614 1673808 0) $
    .split (unitState 5 119 37614 1689434 0 .cone false (0)) (InternalStep.mk 22372 1689376 0) $
    .split (unitState 5 118 22372 1704618 0 .cone false (0)) (InternalStep.mk 7493 1704588 0) $
    .terminal (unitState 5 117 7493 1719467 0 .cone false (0)) (.paired 1691589 0 27878)
  right :=
    .split (unitState 176 4 47995 1689952 5 .tangent true (0)) (InternalStep.mk 1 186841 0) $
    .split (unitState 176 3 1 234835 5 .cone true (0)) (InternalStep.mk 0 5250 0) $
    .terminal (unitState 176 2 0 5251 0 .cone true (0)) .square

def root_177_1776971 : RootRecord where
  key := ⟨5, 177, 1776971⟩
  split := ⟨false, 1728153, 48818, unitBlocks 62, (-700), 0⟩
  left :=
    .split (unitState 5 176 1728153 48632 62 .enhanced false (-700)) (InternalStep.mk 1680184 48472 0) $
    .split (unitState 5 175 1680184 96441 62 .cone false (0)) (InternalStep.mk 1633135 95980 0) $
    .split (unitState 5 174 1633135 143029 0 .cone false (0)) (InternalStep.mk 1586793 142711 0) $
    .split (unitState 5 173 1586793 189053 0 .cone false (0)) (InternalStep.mk 1541257 188635 0) $
    .split (unitState 5 172 1541257 234171 0 .cone false (0)) (InternalStep.mk 1496400 234123 0) $
    .split (unitState 5 171 1496400 278980 0 .cone false (0)) (InternalStep.mk 1452303 278945 0) $
    .split (unitState 5 170 1452303 323042 0 .cone false (0)) (InternalStep.mk 1408994 322874 0) $
    .split (unitState 5 169 1408994 366183 0 .cone false (0)) (InternalStep.mk 1366534 365605 0) $
    .split (unitState 5 168 1366534 408065 0 .cone false (0)) (InternalStep.mk 1324680 408009 0) $
    .split (unitState 5 167 1324680 449863 0 .cone false (0)) (InternalStep.mk 1283562 449778 0) $
    .split (unitState 5 166 1283562 490896 0 .cone false (0)) (InternalStep.mk 1243174 490772 0) $
    .split (unitState 5 165 1243174 531160 0 .cone false (0)) (InternalStep.mk 1203543 530856 0) $
    .split (unitState 5 164 1203543 570487 0 .cone false (0)) (InternalStep.mk 1164564 570387 0) $
    .split (unitState 5 163 1164564 609366 0 .cone false (0)) (InternalStep.mk 1126330 609067 0) $
    .split (unitState 5 162 1126330 647301 0 .cone false (0)) (InternalStep.mk 1088721 647247 0) $
    .split (unitState 5 161 1088721 684856 0 .cone false (0)) (InternalStep.mk 1051813 684712 0) $
    .split (unitState 5 160 1051813 721620 0 .cone false (0)) (InternalStep.mk 1015552 721568 0) $
    .split (unitState 5 159 1015552 757829 0 .cone false (0)) (InternalStep.mk 980076 757288 0) $
    .split (unitState 5 158 980076 792764 0 .cone false (0)) (InternalStep.mk 945156 792612 0) $
    .split (unitState 5 157 945156 827532 0 .cone false (0)) (InternalStep.mk 910914 827252 0) $
    .split (unitState 5 156 910914 861494 0 .cone false (0)) (InternalStep.mk 877266 861388 0) $
    .split (unitState 5 155 877266 895036 0 .cone false (0)) (InternalStep.mk 844316 894659 0) $
    .split (unitState 5 154 844316 927609 0 .cone false (0)) (InternalStep.mk 811965 927323 0) $
    .split (unitState 5 153 811965 959674 0 .cone false (0)) (InternalStep.mk 780300 959102 0) $
    .split (unitState 5 152 780300 990767 0 .cone false (0)) (InternalStep.mk 749132 990629 0) $
    .split (unitState 5 151 749132 1021797 0 .cone false (0)) (InternalStep.mk 718609 1021474 0) $
    .split (unitState 5 150 718609 1051997 0 .cone false (0)) (InternalStep.mk 688605 1051959 0) $
    .split (unitState 5 149 688605 1081963 0 .cone false (0)) (InternalStep.mk 659176 1081957 0) $
    .split (unitState 5 148 659176 1111386 0 .cone false (0)) (InternalStep.mk 630332 1111342 0) $
    .split (unitState 5 147 630332 1140186 0 .cone false (0)) (InternalStep.mk 602112 1139919 0) $
    .split (unitState 5 146 602112 1168139 0 .cone false (0)) (InternalStep.mk 574437 1167933 0) $
    .split (unitState 5 145 574437 1195608 0 .cone false (0)) (InternalStep.mk 547404 1195048 0) $
    .split (unitState 5 144 547404 1222081 0 .cone false (0)) (InternalStep.mk 520776 1222079 0) $
    .split (unitState 5 143 520776 1248707 0 .cone false (0)) (InternalStep.mk 494780 1248332 0) $
    .split (unitState 5 142 494780 1274328 0 .cone false (0)) (InternalStep.mk 469239 1274254 0) $
    .split (unitState 5 141 469239 1299795 0 .cone false (0)) (InternalStep.mk 444291 1299445 0) $
    .split (unitState 5 140 444291 1324393 0 .cone false (0)) (InternalStep.mk 419783 1324346 0) $
    .split (unitState 5 139 419783 1348854 0 .cone false (0)) (InternalStep.mk 395872 1348458 0) $
    .split (unitState 5 138 395872 1372369 0 .cone false (0)) (InternalStep.mk 372393 1372251 0) $
    .split (unitState 5 137 372393 1395730 0 .cone false (0)) (InternalStep.mk 349487 1395302 0) $
    .split (unitState 5 136 349487 1418208 0 .cone false (0)) (InternalStep.mk 326978 1418141 0) $
    .split (unitState 5 135 326978 1440650 0 .cone false (0)) (InternalStep.mk 304992 1440416 0) $
    .split (unitState 5 134 304992 1462402 0 .cone false (0)) (InternalStep.mk 283477 1462180 0) $
    .split (unitState 5 133 283477 1483695 0 .cone false (0)) (InternalStep.mk 262409 1483553 0) $
    .split (unitState 5 132 262409 1504621 0 .cone false (0)) (InternalStep.mk 241791 1504520 0) $
    .split (unitState 5 131 241791 1525138 0 .cone false (0)) (InternalStep.mk 221652 1524936 0) $
    .split (unitState 5 130 221652 1545075 0 .cone false (0)) (InternalStep.mk 201916 1545047 0) $
    .split (unitState 5 129 201916 1564783 0 .cone false (0)) (InternalStep.mk 182664 1564581 0) $
    .split (unitState 5 128 182664 1583833 0 .cone false (0)) (InternalStep.mk 163808 1583780 0) $
    .split (unitState 5 127 163808 1602636 0 .cone false (0)) (InternalStep.mk 145415 1602440 0) $
    .split (unitState 5 126 145415 1620833 0 .cone false (0)) (InternalStep.mk 127449 1620611 0) $
    .split (unitState 5 125 127449 1638577 0 .cone false (0)) (InternalStep.mk 109900 1638343 0) $
    .split (unitState 5 124 109900 1655892 0 .cone false (0)) (InternalStep.mk 92721 1655807 0) $
    .split (unitState 5 123 92721 1672986 0 .cone false (0)) (InternalStep.mk 76014 1672620 0) $
    .split (unitState 5 122 76014 1689327 0 .cone false (0)) (InternalStep.mk 59658 1689135 0) $
    .split (unitState 5 121 59658 1705491 0 .cone false (0)) (InternalStep.mk 43681 1705337 0) $
    .split (unitState 5 120 43681 1721314 0 .cone false (0)) (InternalStep.mk 28074 1721209 0) $
    .split (unitState 5 119 28074 1736816 0 .cone false (0)) (InternalStep.mk 12852 1736676 0) $
    .terminal (unitState 5 118 12852 1751898 0 .cone false (0)) (.paired 1743826 0 8072)
  right :=
    .split (unitState 177 4 48632 1728153 62 .tangent true (0)) (InternalStep.mk 1 190015 0) $
    .split (unitState 177 3 1 238646 62 .cone true (0)) (InternalStep.mk 1 5192 0) $
    .terminal (unitState 177 2 1 5192 0 .cone true (0)) .square

def root_177_1776972 : RootRecord where
  key := ⟨5, 177, 1776972⟩
  split := ⟨false, 1728154, 48818, unitBlocks 67, (186), 0⟩
  left :=
    .split (unitState 5 176 1728154 48617 67 .enhanced false (186)) (InternalStep.mk 1680184 48456 0) $
    .split (unitState 5 175 1680184 96426 67 .cone false (0)) (InternalStep.mk 1633135 95980 0) $
    .split (unitState 5 174 1633135 143029 0 .cone false (0)) (InternalStep.mk 1586793 142711 0) $
    .split (unitState 5 173 1586793 189053 0 .cone false (0)) (InternalStep.mk 1541257 188635 0) $
    .split (unitState 5 172 1541257 234171 0 .cone false (0)) (InternalStep.mk 1496400 234123 0) $
    .split (unitState 5 171 1496400 278980 0 .cone false (0)) (InternalStep.mk 1452303 278945 0) $
    .split (unitState 5 170 1452303 323042 0 .cone false (0)) (InternalStep.mk 1408994 322874 0) $
    .split (unitState 5 169 1408994 366183 0 .cone false (0)) (InternalStep.mk 1366534 365605 0) $
    .split (unitState 5 168 1366534 408065 0 .cone false (0)) (InternalStep.mk 1324680 408009 0) $
    .split (unitState 5 167 1324680 449863 0 .cone false (0)) (InternalStep.mk 1283562 449778 0) $
    .split (unitState 5 166 1283562 490896 0 .cone false (0)) (InternalStep.mk 1243174 490772 0) $
    .split (unitState 5 165 1243174 531160 0 .cone false (0)) (InternalStep.mk 1203543 530856 0) $
    .split (unitState 5 164 1203543 570487 0 .cone false (0)) (InternalStep.mk 1164564 570387 0) $
    .split (unitState 5 163 1164564 609366 0 .cone false (0)) (InternalStep.mk 1126330 609067 0) $
    .split (unitState 5 162 1126330 647301 0 .cone false (0)) (InternalStep.mk 1088721 647247 0) $
    .split (unitState 5 161 1088721 684856 0 .cone false (0)) (InternalStep.mk 1051813 684712 0) $
    .split (unitState 5 160 1051813 721620 0 .cone false (0)) (InternalStep.mk 1015552 721568 0) $
    .split (unitState 5 159 1015552 757829 0 .cone false (0)) (InternalStep.mk 980076 757288 0) $
    .split (unitState 5 158 980076 792764 0 .cone false (0)) (InternalStep.mk 945156 792612 0) $
    .split (unitState 5 157 945156 827532 0 .cone false (0)) (InternalStep.mk 910914 827252 0) $
    .split (unitState 5 156 910914 861494 0 .cone false (0)) (InternalStep.mk 877266 861388 0) $
    .split (unitState 5 155 877266 895036 0 .cone false (0)) (InternalStep.mk 844316 894659 0) $
    .split (unitState 5 154 844316 927609 0 .cone false (0)) (InternalStep.mk 811965 927323 0) $
    .split (unitState 5 153 811965 959674 0 .cone false (0)) (InternalStep.mk 780300 959102 0) $
    .split (unitState 5 152 780300 990767 0 .cone false (0)) (InternalStep.mk 749132 990629 0) $
    .split (unitState 5 151 749132 1021797 0 .cone false (0)) (InternalStep.mk 718609 1021474 0) $
    .split (unitState 5 150 718609 1051997 0 .cone false (0)) (InternalStep.mk 688605 1051959 0) $
    .split (unitState 5 149 688605 1081963 0 .cone false (0)) (InternalStep.mk 659176 1081957 0) $
    .split (unitState 5 148 659176 1111386 0 .cone false (0)) (InternalStep.mk 630332 1111342 0) $
    .split (unitState 5 147 630332 1140186 0 .cone false (0)) (InternalStep.mk 602112 1139919 0) $
    .split (unitState 5 146 602112 1168139 0 .cone false (0)) (InternalStep.mk 574437 1167933 0) $
    .split (unitState 5 145 574437 1195608 0 .cone false (0)) (InternalStep.mk 547404 1195048 0) $
    .split (unitState 5 144 547404 1222081 0 .cone false (0)) (InternalStep.mk 520776 1222079 0) $
    .split (unitState 5 143 520776 1248707 0 .cone false (0)) (InternalStep.mk 494780 1248332 0) $
    .split (unitState 5 142 494780 1274328 0 .cone false (0)) (InternalStep.mk 469239 1274254 0) $
    .split (unitState 5 141 469239 1299795 0 .cone false (0)) (InternalStep.mk 444291 1299445 0) $
    .split (unitState 5 140 444291 1324393 0 .cone false (0)) (InternalStep.mk 419783 1324346 0) $
    .split (unitState 5 139 419783 1348854 0 .cone false (0)) (InternalStep.mk 395872 1348458 0) $
    .split (unitState 5 138 395872 1372369 0 .cone false (0)) (InternalStep.mk 372393 1372251 0) $
    .split (unitState 5 137 372393 1395730 0 .cone false (0)) (InternalStep.mk 349487 1395302 0) $
    .split (unitState 5 136 349487 1418208 0 .cone false (0)) (InternalStep.mk 326978 1418141 0) $
    .split (unitState 5 135 326978 1440650 0 .cone false (0)) (InternalStep.mk 304992 1440416 0) $
    .split (unitState 5 134 304992 1462402 0 .cone false (0)) (InternalStep.mk 283477 1462180 0) $
    .split (unitState 5 133 283477 1483695 0 .cone false (0)) (InternalStep.mk 262409 1483553 0) $
    .split (unitState 5 132 262409 1504621 0 .cone false (0)) (InternalStep.mk 241791 1504520 0) $
    .split (unitState 5 131 241791 1525138 0 .cone false (0)) (InternalStep.mk 221652 1524936 0) $
    .split (unitState 5 130 221652 1545075 0 .cone false (0)) (InternalStep.mk 201916 1545047 0) $
    .split (unitState 5 129 201916 1564783 0 .cone false (0)) (InternalStep.mk 182664 1564581 0) $
    .split (unitState 5 128 182664 1583833 0 .cone false (0)) (InternalStep.mk 163808 1583780 0) $
    .split (unitState 5 127 163808 1602636 0 .cone false (0)) (InternalStep.mk 145415 1602440 0) $
    .split (unitState 5 126 145415 1620833 0 .cone false (0)) (InternalStep.mk 127449 1620611 0) $
    .split (unitState 5 125 127449 1638577 0 .cone false (0)) (InternalStep.mk 109900 1638343 0) $
    .split (unitState 5 124 109900 1655892 0 .cone false (0)) (InternalStep.mk 92721 1655807 0) $
    .split (unitState 5 123 92721 1672986 0 .cone false (0)) (InternalStep.mk 76014 1672620 0) $
    .split (unitState 5 122 76014 1689327 0 .cone false (0)) (InternalStep.mk 59658 1689135 0) $
    .split (unitState 5 121 59658 1705491 0 .cone false (0)) (InternalStep.mk 43681 1705337 0) $
    .split (unitState 5 120 43681 1721314 0 .cone false (0)) (InternalStep.mk 28074 1721209 0) $
    .split (unitState 5 119 28074 1736816 0 .cone false (0)) (InternalStep.mk 12852 1736676 0) $
    .terminal (unitState 5 118 12852 1751898 0 .cone false (0)) (.paired 1743826 0 8072)
  right :=
    .split (unitState 177 4 48617 1728154 67 .tangent true (0)) (InternalStep.mk 1 190015 0) $
    .split (unitState 177 3 1 238631 67 .cone true (0)) (InternalStep.mk 1 5192 0) $
    .terminal (unitState 177 2 1 5192 0 .cone true (0)) .square

def root_178_1816634 : RootRecord where
  key := ⟨5, 178, 1816634⟩
  split := ⟨false, 1766999, 49635, unitBlocks 115, (-747), 0⟩
  left :=
    .split (unitState 5 177 1766999 49290 115 .enhanced false (-747)) (InternalStep.mk 1718316 48757 0) $
    .split (unitState 5 176 1718316 97440 115 .cone false (0)) (InternalStep.mk 1670416 97345 0) $
    .split (unitState 5 175 1670416 145245 0 .cone false (0)) (InternalStep.mk 1623335 144724 0) $
    .split (unitState 5 174 1623335 191805 0 .cone false (0)) (InternalStep.mk 1576962 191609 0) $
    .split (unitState 5 173 1576962 237982 0 .cone false (0)) (InternalStep.mk 1531396 237682 0) $
    .split (unitState 5 172 1531396 283248 0 .cone false (0)) (InternalStep.mk 1486553 283143 0) $
    .split (unitState 5 171 1486553 327986 0 .cone false (0)) (InternalStep.mk 1442556 327552 0) $
    .split (unitState 5 170 1442556 371549 0 .cone false (0)) (InternalStep.mk 1399219 371491 0) $
    .split (unitState 5 169 1399219 414828 0 .cone false (0)) (InternalStep.mk 1356732 414356 0) $
    .split (unitState 5 168 1356732 456843 0 .cone false (0)) (InternalStep.mk 1314894 456722 0) $
    .split (unitState 5 167 1314894 498560 0 .cone false (0)) (InternalStep.mk 1273876 498076 0) $
    .split (unitState 5 166 1273876 539094 0 .cone false (0)) (InternalStep.mk 1233463 539068 0) $
    .split (unitState 5 165 1233463 579481 0 .cone false (0)) (InternalStep.mk 1193808 579271 0) $
    .split (unitState 5 164 1193808 618926 0 .cone false (0)) (InternalStep.mk 1154806 618916 0) $
    .split (unitState 5 163 1154806 657918 0 .cone false (0)) (InternalStep.mk 1116550 657705 0) $
    .split (unitState 5 162 1116550 695961 0 .cone false (0)) (InternalStep.mk 1079001 695667 0) $
    .split (unitState 5 161 1079001 733216 0 .cone false (0)) (InternalStep.mk 1042153 732832 0) $
    .split (unitState 5 160 1042153 769680 0 .cone false (0)) (InternalStep.mk 1005912 769547 0) $
    .split (unitState 5 159 1005912 805788 0 .cone false (0)) (InternalStep.mk 970377 805480 0) $
    .split (unitState 5 158 970377 841015 0 .cone false (0)) (InternalStep.mk 935439 840933 0) $
    .split (unitState 5 157 935439 875871 0 .cone false (0)) (InternalStep.mk 901180 875657 0) $
    .split (unitState 5 156 901180 909916 0 .cone false (0)) (InternalStep.mk 867516 909872 0) $
    .split (unitState 5 155 867516 943536 0 .cone false (0)) (InternalStep.mk 834551 943217 0) $
    .split (unitState 5 154 834551 976182 0 .cone false (0)) (InternalStep.mk 802186 975950 0) $
    .split (unitState 5 153 802186 1008315 0 .cone false (0)) (InternalStep.mk 770508 1007793 0) $
    .split (unitState 5 152 770508 1039471 0 .cone false (0)) (InternalStep.mk 739328 1039379 0) $
    .split (unitState 5 151 739328 1070559 0 .cone false (0)) (InternalStep.mk 708794 1070278 0) $
    .split (unitState 5 150 708794 1100812 0 .cone false (0)) (InternalStep.mk 678780 1100812 0) $
    .split (unitState 5 149 678780 1130826 0 .cone false (0)) (InternalStep.mk 649491 1130262 0) $
    .split (unitState 5 148 649491 1159551 0 .cone false (0)) (InternalStep.mk 620638 1159541 0) $
    .split (unitState 5 147 620638 1188394 0 .cone false (0)) (InternalStep.mk 592410 1188157 0) $
    .split (unitState 5 146 592410 1216385 0 .cone false (0)) (InternalStep.mk 564728 1216205 0) $
    .split (unitState 5 145 564728 1243887 0 .cone false (0)) (InternalStep.mk 537689 1243349 0) $
    .split (unitState 5 144 537689 1270388 0 .cone false (0)) (InternalStep.mk 511092 1270261 0) $
    .split (unitState 5 143 511092 1296858 0 .cone false (0)) (InternalStep.mk 485056 1296640 0) $
    .split (unitState 5 142 485056 1322676 0 .cone false (0)) (InternalStep.mk 459512 1322612 0) $
    .split (unitState 5 141 459512 1348156 0 .cone false (0)) (InternalStep.mk 434562 1347812 0) $
    .split (unitState 5 140 434562 1372762 0 .cone false (0)) (InternalStep.mk 410053 1372717 0) $
    .split (unitState 5 139 410053 1397226 0 .cone false (0)) (InternalStep.mk 386142 1396828 0) $
    .split (unitState 5 138 386142 1420739 0 .cone false (0)) (InternalStep.mk 362664 1420615 0) $
    .split (unitState 5 137 362664 1444093 0 .cone false (0)) (InternalStep.mk 339760 1443655 0) $
    .split (unitState 5 136 339760 1466559 0 .cone false (0)) (InternalStep.mk 317254 1466478 0) $
    .split (unitState 5 135 317254 1488984 0 .cone false (0)) (InternalStep.mk 295272 1488732 0) $
    .split (unitState 5 134 295272 1510714 0 .cone false (0)) (InternalStep.mk 273762 1510470 0) $
    .split (unitState 5 133 273762 1531980 0 .cone false (0)) (InternalStep.mk 252700 1531812 0) $
    .split (unitState 5 132 252700 1552874 0 .cone false (0)) (InternalStep.mk 232056 1552874 0) $
    .split (unitState 5 131 232056 1573518 0 .cone false (0)) (InternalStep.mk 211958 1573151 0) $
    .split (unitState 5 130 211958 1593249 0 .cone false (0)) (InternalStep.mk 192231 1593183 0) $
    .split (unitState 5 129 192231 1612910 0 .cone false (0)) (InternalStep.mk 172989 1612666 0) $
    .split (unitState 5 128 172989 1631908 0 .cone false (0)) (InternalStep.mk 154144 1631809 0) $
    .split (unitState 5 127 154144 1650654 0 .cone false (0)) (InternalStep.mk 135763 1650408 0) $
    .split (unitState 5 126 135763 1668789 0 .cone false (0)) (InternalStep.mk 117747 1668763 0) $
    .split (unitState 5 125 117747 1686779 0 .cone false (0)) (InternalStep.mk 100150 1686733 0) $
    .split (unitState 5 124 100150 1704330 0 .cone false (0)) (InternalStep.mk 82956 1704302 0) $
    .split (unitState 5 123 82956 1721496 0 .cone false (0)) (InternalStep.mk 66174 1721425 0) $
    .split (unitState 5 122 66174 1738207 0 .cone false (0)) (InternalStep.mk 49776 1738179 0) $
    .split (unitState 5 121 49776 1754577 0 .cone false (0)) (InternalStep.mk 33880 1754099 0) $
    .split (unitState 5 120 33880 1769995 0 .cone false (0)) (InternalStep.mk 18264 1769923 0) $
    .split (unitState 5 119 18264 1785539 0 .cone false (0)) (InternalStep.mk 3094 1785190 0) $
    .terminal (unitState 5 118 3094 1800360 0 .cone false (0)) (.paired 1753584 0 46776)
  right :=
    .split (unitState 178 4 49290 1766999 115 .tangent true (0)) (InternalStep.mk 2 193092 0) $
    .split (unitState 178 3 2 242380 115 .cone true (0)) (InternalStep.mk 0 5368 0) $
    .terminal (unitState 178 2 0 5370 0 .cone true (0)) .square

def root_178_1816635 : RootRecord where
  key := ⟨5, 178, 1816635⟩
  split := ⟨false, 1767000, 49635, unitBlocks 120, (144), 0⟩
  left :=
    .split (unitState 5 177 1767000 49275 120 .enhanced false (144)) (InternalStep.mk 1718316 48741 0) $
    .split (unitState 5 176 1718316 97425 120 .cone false (0)) (InternalStep.mk 1670416 97345 0) $
    .split (unitState 5 175 1670416 145245 0 .cone false (0)) (InternalStep.mk 1623335 144724 0) $
    .split (unitState 5 174 1623335 191805 0 .cone false (0)) (InternalStep.mk 1576962 191609 0) $
    .split (unitState 5 173 1576962 237982 0 .cone false (0)) (InternalStep.mk 1531396 237682 0) $
    .split (unitState 5 172 1531396 283248 0 .cone false (0)) (InternalStep.mk 1486553 283143 0) $
    .split (unitState 5 171 1486553 327986 0 .cone false (0)) (InternalStep.mk 1442556 327552 0) $
    .split (unitState 5 170 1442556 371549 0 .cone false (0)) (InternalStep.mk 1399219 371491 0) $
    .split (unitState 5 169 1399219 414828 0 .cone false (0)) (InternalStep.mk 1356732 414356 0) $
    .split (unitState 5 168 1356732 456843 0 .cone false (0)) (InternalStep.mk 1314894 456722 0) $
    .split (unitState 5 167 1314894 498560 0 .cone false (0)) (InternalStep.mk 1273876 498076 0) $
    .split (unitState 5 166 1273876 539094 0 .cone false (0)) (InternalStep.mk 1233463 539068 0) $
    .split (unitState 5 165 1233463 579481 0 .cone false (0)) (InternalStep.mk 1193808 579271 0) $
    .split (unitState 5 164 1193808 618926 0 .cone false (0)) (InternalStep.mk 1154806 618916 0) $
    .split (unitState 5 163 1154806 657918 0 .cone false (0)) (InternalStep.mk 1116550 657705 0) $
    .split (unitState 5 162 1116550 695961 0 .cone false (0)) (InternalStep.mk 1079001 695667 0) $
    .split (unitState 5 161 1079001 733216 0 .cone false (0)) (InternalStep.mk 1042153 732832 0) $
    .split (unitState 5 160 1042153 769680 0 .cone false (0)) (InternalStep.mk 1005912 769547 0) $
    .split (unitState 5 159 1005912 805788 0 .cone false (0)) (InternalStep.mk 970377 805480 0) $
    .split (unitState 5 158 970377 841015 0 .cone false (0)) (InternalStep.mk 935439 840933 0) $
    .split (unitState 5 157 935439 875871 0 .cone false (0)) (InternalStep.mk 901180 875657 0) $
    .split (unitState 5 156 901180 909916 0 .cone false (0)) (InternalStep.mk 867516 909872 0) $
    .split (unitState 5 155 867516 943536 0 .cone false (0)) (InternalStep.mk 834551 943217 0) $
    .split (unitState 5 154 834551 976182 0 .cone false (0)) (InternalStep.mk 802186 975950 0) $
    .split (unitState 5 153 802186 1008315 0 .cone false (0)) (InternalStep.mk 770508 1007793 0) $
    .split (unitState 5 152 770508 1039471 0 .cone false (0)) (InternalStep.mk 739328 1039379 0) $
    .split (unitState 5 151 739328 1070559 0 .cone false (0)) (InternalStep.mk 708794 1070278 0) $
    .split (unitState 5 150 708794 1100812 0 .cone false (0)) (InternalStep.mk 678780 1100812 0) $
    .split (unitState 5 149 678780 1130826 0 .cone false (0)) (InternalStep.mk 649491 1130262 0) $
    .split (unitState 5 148 649491 1159551 0 .cone false (0)) (InternalStep.mk 620638 1159541 0) $
    .split (unitState 5 147 620638 1188394 0 .cone false (0)) (InternalStep.mk 592410 1188157 0) $
    .split (unitState 5 146 592410 1216385 0 .cone false (0)) (InternalStep.mk 564728 1216205 0) $
    .split (unitState 5 145 564728 1243887 0 .cone false (0)) (InternalStep.mk 537689 1243349 0) $
    .split (unitState 5 144 537689 1270388 0 .cone false (0)) (InternalStep.mk 511092 1270261 0) $
    .split (unitState 5 143 511092 1296858 0 .cone false (0)) (InternalStep.mk 485056 1296640 0) $
    .split (unitState 5 142 485056 1322676 0 .cone false (0)) (InternalStep.mk 459512 1322612 0) $
    .split (unitState 5 141 459512 1348156 0 .cone false (0)) (InternalStep.mk 434562 1347812 0) $
    .split (unitState 5 140 434562 1372762 0 .cone false (0)) (InternalStep.mk 410053 1372717 0) $
    .split (unitState 5 139 410053 1397226 0 .cone false (0)) (InternalStep.mk 386142 1396828 0) $
    .split (unitState 5 138 386142 1420739 0 .cone false (0)) (InternalStep.mk 362664 1420615 0) $
    .split (unitState 5 137 362664 1444093 0 .cone false (0)) (InternalStep.mk 339760 1443655 0) $
    .split (unitState 5 136 339760 1466559 0 .cone false (0)) (InternalStep.mk 317254 1466478 0) $
    .split (unitState 5 135 317254 1488984 0 .cone false (0)) (InternalStep.mk 295272 1488732 0) $
    .split (unitState 5 134 295272 1510714 0 .cone false (0)) (InternalStep.mk 273762 1510470 0) $
    .split (unitState 5 133 273762 1531980 0 .cone false (0)) (InternalStep.mk 252700 1531812 0) $
    .split (unitState 5 132 252700 1552874 0 .cone false (0)) (InternalStep.mk 232056 1552874 0) $
    .split (unitState 5 131 232056 1573518 0 .cone false (0)) (InternalStep.mk 211958 1573151 0) $
    .split (unitState 5 130 211958 1593249 0 .cone false (0)) (InternalStep.mk 192231 1593183 0) $
    .split (unitState 5 129 192231 1612910 0 .cone false (0)) (InternalStep.mk 172989 1612666 0) $
    .split (unitState 5 128 172989 1631908 0 .cone false (0)) (InternalStep.mk 154144 1631809 0) $
    .split (unitState 5 127 154144 1650654 0 .cone false (0)) (InternalStep.mk 135763 1650408 0) $
    .split (unitState 5 126 135763 1668789 0 .cone false (0)) (InternalStep.mk 117747 1668763 0) $
    .split (unitState 5 125 117747 1686779 0 .cone false (0)) (InternalStep.mk 100150 1686733 0) $
    .split (unitState 5 124 100150 1704330 0 .cone false (0)) (InternalStep.mk 82956 1704302 0) $
    .split (unitState 5 123 82956 1721496 0 .cone false (0)) (InternalStep.mk 66174 1721425 0) $
    .split (unitState 5 122 66174 1738207 0 .cone false (0)) (InternalStep.mk 49776 1738179 0) $
    .split (unitState 5 121 49776 1754577 0 .cone false (0)) (InternalStep.mk 33880 1754099 0) $
    .split (unitState 5 120 33880 1769995 0 .cone false (0)) (InternalStep.mk 18264 1769923 0) $
    .split (unitState 5 119 18264 1785539 0 .cone false (0)) (InternalStep.mk 3094 1785190 0) $
    .terminal (unitState 5 118 3094 1800360 0 .cone false (0)) (.paired 1753584 0 46776)
  right :=
    .split (unitState 178 4 49275 1767000 120 .tangent true (0)) (InternalStep.mk 2 193092 0) $
    .split (unitState 178 3 2 242365 120 .cone true (0)) (InternalStep.mk 0 5368 0) $
    .terminal (unitState 178 2 0 5370 0 .cone true (0)) .square

def root_179_1856958 : RootRecord where
  key := ⟨5, 179, 1856958⟩
  split := ⟨false, 1806497, 50461, unitBlocks 127, (-168), 0⟩
  left :=
    .split (unitState 5 178 1806497 50080 127 .enhanced false (-168)) (InternalStep.mk 1756949 49735 0) $
    .split (unitState 5 177 1756949 99283 127 .cone false (0)) (InternalStep.mk 1708227 99280 0) $
    .split (unitState 5 176 1708227 148002 0 .cone false (0)) (InternalStep.mk 1660252 147859 0) $
    .split (unitState 5 175 1660252 195834 0 .cone false (0)) (InternalStep.mk 1613185 195256 0) $
    .split (unitState 5 174 1613185 242323 0 .cone false (0)) (InternalStep.mk 1566783 242241 0) $
    .split (unitState 5 173 1566783 288643 0 .cone false (0)) (InternalStep.mk 1521189 288453 0) $
    .split (unitState 5 172 1521189 334047 0 .cone false (0)) (InternalStep.mk 1476362 333877 0) $
    .split (unitState 5 171 1476362 378704 0 .cone false (0)) (InternalStep.mk 1432296 378543 0) $
    .split (unitState 5 170 1432296 422609 0 .cone false (0)) (InternalStep.mk 1389019 422311 0) $
    .split (unitState 5 169 1389019 465588 0 .cone false (0)) (InternalStep.mk 1346423 465548 0) $
    .split (unitState 5 168 1346423 508144 0 .cone false (0)) (InternalStep.mk 1304562 508113 0) $
    .split (unitState 5 167 1304562 549974 0 .cone false (0)) (InternalStep.mk 1263522 549576 0) $
    .split (unitState 5 166 1263522 590616 0 .cone false (0)) (InternalStep.mk 1223171 590342 0) $
    .split (unitState 5 165 1223171 630693 0 .cone false (0)) (InternalStep.mk 1183578 630235 0) $
    .split (unitState 5 164 1183578 669828 0 .cone false (0)) (InternalStep.mk 1144597 669733 0) $
    .split (unitState 5 163 1144597 708714 0 .cone false (0)) (InternalStep.mk 1106444 708090 0) $
    .split (unitState 5 162 1106444 746243 0 .cone false (0)) (InternalStep.mk 1068876 746023 0) $
    .split (unitState 5 161 1068876 783591 0 .cone false (0)) (InternalStep.mk 1032010 783277 0) $
    .split (unitState 5 160 1032010 820143 0 .cone false (0)) (InternalStep.mk 995752 820076 0) $
    .split (unitState 5 159 995752 856334 0 .cone false (0)) (InternalStep.mk 960201 856088 0) $
    .split (unitState 5 158 960201 891639 0 .cone false (0)) (InternalStep.mk 925248 891615 0) $
    .split (unitState 5 157 925248 926568 0 .cone false (0)) (InternalStep.mk 890975 926408 0) $
    .split (unitState 5 156 890975 960681 0 .cone false (0)) (InternalStep.mk 857337 960532 0) $
    .split (unitState 5 155 857337 994170 0 .cone false (0)) (InternalStep.mk 824321 994052 0) $
    .split (unitState 5 154 824321 1027068 0 .cone false (0)) (InternalStep.mk 791945 1026878 0) $
    .split (unitState 5 153 791945 1059254 0 .cone false (0)) (InternalStep.mk 760257 1058770 0) $
    .split (unitState 5 152 760257 1090458 0 .cone false (0)) (InternalStep.mk 729068 1090400 0) $
    .split (unitState 5 151 729068 1121589 0 .cone false (0)) (InternalStep.mk 698526 1121338 0) $
    .split (unitState 5 150 698526 1151880 0 .cone false (0)) (InternalStep.mk 668580 1151608 0) $
    .split (unitState 5 149 668580 1181554 0 .cone false (0)) (InternalStep.mk 639210 1181310 0) $
    .split (unitState 5 148 639210 1210680 0 .cone false (0)) (InternalStep.mk 610389 1210541 0) $
    .split (unitState 5 147 610389 1239362 0 .cone false (0)) (InternalStep.mk 582120 1239286 0) $
    .split (unitState 5 146 582120 1267555 0 .cone false (0)) (InternalStep.mk 554435 1267385 0) $
    .split (unitState 5 145 554435 1295070 0 .cone false (0)) (InternalStep.mk 527394 1294538 0) $
    .split (unitState 5 144 527394 1321579 0 .cone false (0)) (InternalStep.mk 500796 1321454 0) $
    .split (unitState 5 143 500796 1348052 0 .cone false (0)) (InternalStep.mk 474760 1347832 0) $
    .split (unitState 5 142 474760 1373868 0 .cone false (0)) (InternalStep.mk 449217 1373798 0) $
    .split (unitState 5 141 449217 1399341 0 .cone false (0)) (InternalStep.mk 424269 1398987 0) $
    .split (unitState 5 140 424269 1423935 0 .cone false (0)) (InternalStep.mk 399763 1423876 0) $
    .split (unitState 5 139 399763 1448382 0 .cone false (0)) (InternalStep.mk 375856 1447966 0) $
    .split (unitState 5 138 375856 1471873 0 .cone false (0)) (InternalStep.mk 352383 1471727 0) $
    .split (unitState 5 137 352383 1495200 0 .cone false (0)) (InternalStep.mk 329485 1494736 0) $
    .split (unitState 5 136 329485 1517634 0 .cone false (0)) (InternalStep.mk 306986 1517523 0) $
    .split (unitState 5 135 306986 1540022 0 .cone false (0)) (InternalStep.mk 285012 1539736 0) $
    .split (unitState 5 134 285012 1561710 0 .cone false (0)) (InternalStep.mk 263444 1561694 0) $
    .split (unitState 5 133 263444 1583262 0 .cone false (0)) (InternalStep.mk 242459 1582786 0) $
    .split (unitState 5 132 242459 1603771 0 .cone false (0)) (InternalStep.mk 221826 1603725 0) $
    .split (unitState 5 131 221826 1624358 0 .cone false (0)) (InternalStep.mk 201740 1623941 0) $
    .split (unitState 5 130 201740 1644027 0 .cone false (0)) (InternalStep.mk 182026 1643907 0) $
    .split (unitState 5 129 182026 1663621 0 .cone false (0)) (InternalStep.mk 162798 1663319 0) $
    .split (unitState 5 128 162798 1682547 0 .cone false (0)) (InternalStep.mk 143936 1682513 0) $
    .split (unitState 5 127 143936 1701375 0 .cone false (0)) (InternalStep.mk 125603 1700936 0) $
    .split (unitState 5 126 125603 1719269 0 .cone false (0)) (InternalStep.mk 107604 1719173 0) $
    .split (unitState 5 125 107604 1737172 0 .cone false (0)) (InternalStep.mk 90025 1737052 0) $
    .split (unitState 5 124 90025 1754631 0 .cone false (0)) (InternalStep.mk 72850 1754525 0) $
    .split (unitState 5 123 72850 1771700 0 .cone false (0)) (InternalStep.mk 56088 1771547 0) $
    .split (unitState 5 122 56088 1788309 0 .cone false (0)) (InternalStep.mk 39711 1788195 0) $
    .split (unitState 5 121 39711 1804572 0 .cone false (0)) (InternalStep.mk 23716 1804484 0) $
    .split (unitState 5 120 23716 1820479 0 .cone false (0)) (InternalStep.mk 8094 1820428 0) $
    .terminal (unitState 5 119 8094 1836050 0 .cone false (0)) (.paired 1807632 0 28418)
  right :=
    .split (unitState 179 4 50080 1806497 127 .tangent true (0)) (InternalStep.mk 0 196604 0) $
    .split (unitState 179 3 0 246684 127 .cone true (0)) (InternalStep.mk 0 5430 0) $
    .terminal (unitState 179 2 0 5430 0 .cone true (0)) .square

def records25 : List RootRecord := [root_175_1699598, root_176_1737961, root_176_1737962, root_177_1776971, root_177_1776972, root_178_1816634, root_178_1816635, root_179_1856958]

set_option maxHeartbeats 6000000 in
private theorem records25_checked_impl : records25.all RootRecord.degreeFiveChecked = true := by decide +kernel

theorem records25_checked : records25.all RootRecord.degreeFiveChecked = true := records25_checked_impl

end
end BDD.GeneralDegree.DegreeFive.Bridge
