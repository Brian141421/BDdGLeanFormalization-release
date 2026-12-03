module

public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Support

import all Mathlib.Data.List.Sort

namespace BDD.GeneralDegree.DegreeFive.Bridge

@[expose] public section
open UnitTransfer

set_option maxRecDepth 8192

def root_183_2025001 : RootRecord where
  key := ⟨5, 183, 2025001⟩
  split := ⟨false, 1971144, 53857, unitBlocks 431, (44), 0⟩
  left :=
    .split (unitState 5 182 1971144 52564 431 .enhanced false (44)) (InternalStep.mk 1918189 52411 0) $
    .split (unitState 5 181 1918189 105366 431 .cone false (0)) (InternalStep.mk 1866472 104973 0) $
    .split (unitState 5 180 1866472 156690 0 .cone false (0)) (InternalStep.mk 1815201 156587 0) $
    .split (unitState 5 179 1815201 207858 0 .cone false (0)) (InternalStep.mk 1764761 207770 0) $
    .split (unitState 5 178 1764761 258210 0 .cone false (0)) (InternalStep.mk 1715208 257878 0) $
    .split (unitState 5 177 1715208 307431 0 .cone false (0)) (InternalStep.mk 1666455 307165 0) $
    .split (unitState 5 176 1666455 355918 0 .cone false (0)) (InternalStep.mk 1618452 355881 0) $
    .split (unitState 5 175 1618452 403884 0 .cone false (0)) (InternalStep.mk 1571360 403400 0) $
    .split (unitState 5 174 1571360 450492 0 .cone false (0)) (InternalStep.mk 1524936 450492 0) $
    .split (unitState 5 173 1524936 496916 0 .cone false (0)) (InternalStep.mk 1479323 496796 0) $
    .split (unitState 5 172 1479323 542409 0 .cone false (0)) (InternalStep.mk 1434480 542297 0) $
    .split (unitState 5 171 1434480 587140 0 .cone false (0)) (InternalStep.mk 1390401 587025 0) $
    .split (unitState 5 170 1390401 631104 0 .cone false (0)) (InternalStep.mk 1347114 630840 0) $
    .split (unitState 5 169 1347114 674127 0 .cone false (0)) (InternalStep.mk 1304511 674109 0) $
    .split (unitState 5 168 1304511 716712 0 .cone false (0)) (InternalStep.mk 1262646 716691 0) $
    .split (unitState 5 167 1262646 758556 0 .cone false (0)) (InternalStep.mk 1221605 758156 0) $
    .split (unitState 5 166 1221605 799197 0 .cone false (0)) (InternalStep.mk 1181256 798909 0) $
    .split (unitState 5 165 1181256 839258 0 .cone false (0)) (InternalStep.mk 1141668 838774 0) $
    .split (unitState 5 164 1141668 878362 0 .cone false (0)) (InternalStep.mk 1102695 878229 0) $
    .split (unitState 5 163 1102695 917202 0 .cone false (0)) (InternalStep.mk 1064390 917176 0) $
    .split (unitState 5 162 1064390 955481 0 .cone false (0)) (InternalStep.mk 1026837 955195 0) $
    .split (unitState 5 161 1026837 992748 0 .cone false (0)) (InternalStep.mk 989989 992356 0) $
    .split (unitState 5 160 989989 1029204 0 .cone false (0)) (InternalStep.mk 953752 1029047 0) $
    .split (unitState 5 159 953752 1065284 0 .cone false (0)) (InternalStep.mk 918225 1064936 0) $
    .split (unitState 5 158 918225 1100463 0 .cone false (0)) (InternalStep.mk 883299 1100325 0) $
    .split (unitState 5 157 883299 1135251 0 .cone false (0)) (InternalStep.mk 849056 1134965 0) $
    .split (unitState 5 156 849056 1169208 0 .cone false (0)) (InternalStep.mk 815412 1169076 0) $
    .split (unitState 5 155 815412 1202720 0 .cone false (0)) (InternalStep.mk 782471 1202297 0) $
    .split (unitState 5 154 782471 1235238 0 .cone false (0)) (InternalStep.mk 750057 1235192 0) $
    .split (unitState 5 153 750057 1267606 0 .cone false (0)) (InternalStep.mk 718335 1267250 0) $
    .split (unitState 5 152 718335 1298972 0 .cone false (0)) (InternalStep.mk 687154 1298875 0) $
    .split (unitState 5 151 687154 1330056 0 .cone false (0)) (InternalStep.mk 656548 1330052 0) $
    .split (unitState 5 150 656548 1360658 0 .cone false (0)) (InternalStep.mk 626580 1360466 0) $
    .split (unitState 5 149 626580 1390434 0 .cone false (0)) (InternalStep.mk 597192 1390254 0) $
    .split (unitState 5 148 597192 1419642 0 .cone false (0)) (InternalStep.mk 568357 1419551 0) $
    .split (unitState 5 147 568357 1448386 0 .cone false (0)) (InternalStep.mk 540078 1448342 0) $
    .split (unitState 5 146 540078 1476621 0 .cone false (0)) (InternalStep.mk 512387 1476467 0) $
    .split (unitState 5 145 512387 1504158 0 .cone false (0)) (InternalStep.mk 485344 1503626 0) $
    .split (unitState 5 144 485344 1530669 0 .cone false (0)) (InternalStep.mk 458748 1530528 0) $
    .split (unitState 5 143 458748 1557124 0 .cone false (0)) (InternalStep.mk 432718 1556872 0) $
    .split (unitState 5 142 432718 1582902 0 .cone false (0)) (InternalStep.mk 407185 1582784 0) $
    .split (unitState 5 141 407185 1608317 0 .cone false (0)) (InternalStep.mk 382251 1607899 0) $
    .split (unitState 5 140 382251 1632833 0 .cone false (0)) (InternalStep.mk 357728 1632833 0) $
    .split (unitState 5 139 357728 1657356 0 .cone false (0)) (InternalStep.mk 333739 1657257 0) $
    .split (unitState 5 138 333739 1681246 0 .cone false (0)) (InternalStep.mk 310293 1680984 0) $
    .split (unitState 5 137 310293 1704430 0 .cone false (0)) (InternalStep.mk 287289 1704378 0) $
    .split (unitState 5 136 287289 1727382 0 .cone false (0)) (InternalStep.mk 264792 1727254 0) $
    .split (unitState 5 135 264792 1749751 0 .cone false (0)) (InternalStep.mk 242757 1749698 0) $
    .split (unitState 5 134 242757 1771733 0 .cone false (0)) (InternalStep.mk 221234 1771529 0) $
    .split (unitState 5 133 221234 1793052 0 .cone false (0)) (InternalStep.mk 200165 1792900 0) $
    .split (unitState 5 132 200165 1813969 0 .cone false (0)) (InternalStep.mk 179520 1813961 0) $
    .split (unitState 5 131 179520 1834606 0 .cone false (0)) (InternalStep.mk 159427 1834207 0) $
    .split (unitState 5 130 159427 1854300 0 .cone false (0)) (InternalStep.mk 139711 1854178 0) $
    .split (unitState 5 129 139711 1873894 0 .cone false (0)) (InternalStep.mk 120486 1873570 0) $
    .split (unitState 5 128 120486 1892795 0 .cone false (0)) (InternalStep.mk 101632 1892719 0) $
    .split (unitState 5 127 101632 1911573 0 .cone false (0)) (InternalStep.mk 83312 1911072 0) $
    .split (unitState 5 126 83312 1929392 0 .cone false (0)) (InternalStep.mk 65331 1929214 0) $
    .split (unitState 5 125 65331 1947195 0 .cone false (0)) (InternalStep.mk 47775 1946973 0) $
    .split (unitState 5 124 47775 1964529 0 .cone false (0)) (InternalStep.mk 30597 1964424 0) $
    .split (unitState 5 123 30597 1981602 0 .cone false (0)) (InternalStep.mk 13899 1981184 0) $
    .terminal (unitState 5 122 13899 1997882 0 .cone false (0)) (.paired 1987926 0 9956)
  right :=
    .split (unitState 183 4 52564 1971144 431 .tangent true (0)) (InternalStep.mk 2 209680 0) $
    .split (unitState 183 3 2 262242 431 .cone true (0)) (InternalStep.mk 1 5550 0) $
    .terminal (unitState 183 2 1 5551 0 .cone true (0)) .square

def root_184_2068735 : RootRecord where
  key := ⟨5, 184, 2068735⟩
  split := ⟨false, 2014006, 54729, unitBlocks 388, (-852), 0⟩
  left :=
    .split (unitState 5 183 2014006 53565 388 .enhanced false (-852)) (InternalStep.mk 1960296 52988 0) $
    .split (unitState 5 182 1960296 106698 388 .cone false (0)) (InternalStep.mk 1907633 106544 0) $
    .split (unitState 5 181 1907633 159207 0 .cone false (0)) (InternalStep.mk 1855612 158729 0) $
    .split (unitState 5 180 1855612 210750 0 .cone false (0)) (InternalStep.mk 1804356 210586 0) $
    .split (unitState 5 179 1804356 261842 0 .cone false (0)) (InternalStep.mk 1754021 261335 0) $
    .split (unitState 5 178 1754021 311670 0 .cone false (0)) (InternalStep.mk 1704439 311452 0) $
    .split (unitState 5 177 1704439 361034 0 .cone false (0)) (InternalStep.mk 1655658 360878 0) $
    .split (unitState 5 176 1655658 409659 0 .cone false (0)) (InternalStep.mk 1607672 409553 0) $
    .split (unitState 5 175 1607672 457539 0 .cone false (0)) (InternalStep.mk 1560510 457332 0) $
    .split (unitState 5 174 1560510 504494 0 .cone false (0)) (InternalStep.mk 1514148 504246 0) $
    .split (unitState 5 173 1514148 550608 0 .cone false (0)) (InternalStep.mk 1468597 550240 0) $
    .split (unitState 5 172 1468597 595791 0 .cone false (0)) (InternalStep.mk 1423730 595773 0) $
    .split (unitState 5 171 1423730 640640 0 .cone false (0)) (InternalStep.mk 1379628 640615 0) $
    .split (unitState 5 170 1379628 684717 0 .cone false (0)) (InternalStep.mk 1336319 684539 0) $
    .split (unitState 5 169 1336319 727848 0 .cone false (0)) (InternalStep.mk 1293864 727240 0) $
    .split (unitState 5 168 1293864 769695 0 .cone false (0)) (InternalStep.mk 1252020 769589 0) $
    .split (unitState 5 167 1252020 811433 0 .cone false (0)) (InternalStep.mk 1210917 811278 0) $
    .split (unitState 5 166 1210917 852381 0 .cone false (0)) (InternalStep.mk 1170549 852167 0) $
    .split (unitState 5 165 1170549 892535 0 .cone false (0)) (InternalStep.mk 1130943 892121 0) $
    .split (unitState 5 164 1130943 931727 0 .cone false (0)) (InternalStep.mk 1091953 931660 0) $
    .split (unitState 5 163 1091953 970650 0 .cone false (0)) (InternalStep.mk 1053795 970038 0) $
    .split (unitState 5 162 1053795 1008196 0 .cone false (0)) (InternalStep.mk 1016226 1007972 0) $
    .split (unitState 5 161 1016226 1045541 0 .cone false (0)) (InternalStep.mk 979363 1045207 0) $
    .split (unitState 5 160 979363 1082070 0 .cone false (0)) (InternalStep.mk 943112 1081967 0) $
    .split (unitState 5 159 943112 1118218 0 .cone false (0)) (InternalStep.mk 907572 1117920 0) $
    .split (unitState 5 158 907572 1153460 0 .cone false (0)) (InternalStep.mk 872634 1153368 0) $
    .split (unitState 5 157 872634 1188306 0 .cone false (0)) (InternalStep.mk 838380 1188062 0) $
    .split (unitState 5 156 838380 1222316 0 .cone false (0)) (InternalStep.mk 804726 1222222 0) $
    .split (unitState 5 155 804726 1255876 0 .cone false (0)) (InternalStep.mk 771776 1255487 0) $
    .split (unitState 5 154 771776 1288437 0 .cone false (0)) (InternalStep.mk 739354 1288421 0) $
    .split (unitState 5 153 739354 1320843 0 .cone false (0)) (InternalStep.mk 707625 1320513 0) $
    .split (unitState 5 152 707625 1352242 0 .cone false (0)) (InternalStep.mk 676438 1352167 0) $
    .split (unitState 5 151 676438 1383354 0 .cone false (0)) (InternalStep.mk 645978 1382768 0) $
    .split (unitState 5 150 645978 1413228 0 .cone false (0)) (InternalStep.mk 616005 1413054 0) $
    .split (unitState 5 149 616005 1443027 0 .cone false (0)) (InternalStep.mk 586613 1442861 0) $
    .split (unitState 5 148 586613 1472253 0 .cone false (0)) (InternalStep.mk 557775 1472172 0) $
    .split (unitState 5 147 557775 1501010 0 .cone false (0)) (InternalStep.mk 529494 1500972 0) $
    .split (unitState 5 146 529494 1529253 0 .cone false (0)) (InternalStep.mk 501802 1529101 0) $
    .split (unitState 5 145 501802 1556793 0 .cone false (0)) (InternalStep.mk 474759 1556259 0) $
    .split (unitState 5 144 474759 1583302 0 .cone false (0)) (InternalStep.mk 448128 1583298 0) $
    .split (unitState 5 143 448128 1609929 0 .cone false (0)) (InternalStep.mk 422136 1609524 0) $
    .split (unitState 5 142 422136 1635516 0 .cone false (0)) (InternalStep.mk 396606 1635384 0) $
    .split (unitState 5 141 396606 1660914 0 .cone false (0)) (InternalStep.mk 371676 1660478 0) $
    .split (unitState 5 140 371676 1685408 0 .cone false (0)) (InternalStep.mk 347158 1685386 0) $
    .split (unitState 5 139 347158 1709904 0 .cone false (0)) (InternalStep.mk 323175 1709779 0) $
    .split (unitState 5 138 323175 1733762 0 .cone false (0)) (InternalStep.mk 299667 1733744 0) $
    .split (unitState 5 137 299667 1757252 0 .cone false (0)) (InternalStep.mk 276740 1756892 0) $
    .split (unitState 5 136 276740 1779819 0 .cone false (0)) (InternalStep.mk 254218 1779788 0) $
    .split (unitState 5 135 254218 1802310 0 .cone false (0)) (InternalStep.mk 232227 1802080 0) $
    .split (unitState 5 134 232227 1824071 0 .cone false (0)) (InternalStep.mk 210715 1823821 0) $
    .split (unitState 5 133 210715 1845333 0 .cone false (0)) (InternalStep.mk 189658 1845131 0) $
    .split (unitState 5 132 189658 1866188 0 .cone false (0)) (InternalStep.mk 169026 1866126 0) $
    .split (unitState 5 131 169026 1886758 0 .cone false (0)) (InternalStep.mk 148947 1886301 0) $
    .split (unitState 5 130 148947 1906380 0 .cone false (0)) (InternalStep.mk 129246 1906196 0) $
    .split (unitState 5 129 129246 1925897 0 .cone false (0)) (InternalStep.mk 110037 1925507 0) $
    .split (unitState 5 128 110037 1944716 0 .cone false (0)) (InternalStep.mk 91168 1944697 0) $
    .split (unitState 5 127 91168 1963566 0 .cone false (0)) (InternalStep.mk 72771 1963368 0) $
    .split (unitState 5 126 72771 1981765 0 .cone false (0)) (InternalStep.mk 54747 1981755 0) $
    .split (unitState 5 125 54747 1999779 0 .cone false (0)) (InternalStep.mk 37150 1999717 0) $
    .split (unitState 5 124 37150 2017314 0 .cone false (0)) (InternalStep.mk 19964 2017238 0) $
    .split (unitState 5 123 19964 2034424 0 .cone false (0)) (InternalStep.mk 3198 2034273 0) $
    .terminal (unitState 5 122 3198 2051039 0 .cone false (0)) (.paired 1998627 0 52412)
  right :=
    .split (unitState 184 4 53565 2014006 388 .tangent true (0)) (InternalStep.mk 1 213245 0) $
    .split (unitState 184 3 1 266809 388 .cone true (0)) (InternalStep.mk 0 5734 0) $
    .terminal (unitState 184 2 0 5735 0 .cone true (0)) .square

def root_184_2068736 : RootRecord where
  key := ⟨5, 184, 2068736⟩
  split := ⟨false, 2014007, 54729, unitBlocks 393, (69), 0⟩
  left :=
    .split (unitState 5 183 2014007 53550 393 .enhanced false (69)) (InternalStep.mk 1960296 52972 0) $
    .split (unitState 5 182 1960296 106683 393 .cone false (0)) (InternalStep.mk 1907633 106544 0) $
    .split (unitState 5 181 1907633 159207 0 .cone false (0)) (InternalStep.mk 1855612 158729 0) $
    .split (unitState 5 180 1855612 210750 0 .cone false (0)) (InternalStep.mk 1804356 210586 0) $
    .split (unitState 5 179 1804356 261842 0 .cone false (0)) (InternalStep.mk 1754021 261335 0) $
    .split (unitState 5 178 1754021 311670 0 .cone false (0)) (InternalStep.mk 1704439 311452 0) $
    .split (unitState 5 177 1704439 361034 0 .cone false (0)) (InternalStep.mk 1655658 360878 0) $
    .split (unitState 5 176 1655658 409659 0 .cone false (0)) (InternalStep.mk 1607672 409553 0) $
    .split (unitState 5 175 1607672 457539 0 .cone false (0)) (InternalStep.mk 1560510 457332 0) $
    .split (unitState 5 174 1560510 504494 0 .cone false (0)) (InternalStep.mk 1514148 504246 0) $
    .split (unitState 5 173 1514148 550608 0 .cone false (0)) (InternalStep.mk 1468597 550240 0) $
    .split (unitState 5 172 1468597 595791 0 .cone false (0)) (InternalStep.mk 1423730 595773 0) $
    .split (unitState 5 171 1423730 640640 0 .cone false (0)) (InternalStep.mk 1379628 640615 0) $
    .split (unitState 5 170 1379628 684717 0 .cone false (0)) (InternalStep.mk 1336319 684539 0) $
    .split (unitState 5 169 1336319 727848 0 .cone false (0)) (InternalStep.mk 1293864 727240 0) $
    .split (unitState 5 168 1293864 769695 0 .cone false (0)) (InternalStep.mk 1252020 769589 0) $
    .split (unitState 5 167 1252020 811433 0 .cone false (0)) (InternalStep.mk 1210917 811278 0) $
    .split (unitState 5 166 1210917 852381 0 .cone false (0)) (InternalStep.mk 1170549 852167 0) $
    .split (unitState 5 165 1170549 892535 0 .cone false (0)) (InternalStep.mk 1130943 892121 0) $
    .split (unitState 5 164 1130943 931727 0 .cone false (0)) (InternalStep.mk 1091953 931660 0) $
    .split (unitState 5 163 1091953 970650 0 .cone false (0)) (InternalStep.mk 1053795 970038 0) $
    .split (unitState 5 162 1053795 1008196 0 .cone false (0)) (InternalStep.mk 1016226 1007972 0) $
    .split (unitState 5 161 1016226 1045541 0 .cone false (0)) (InternalStep.mk 979363 1045207 0) $
    .split (unitState 5 160 979363 1082070 0 .cone false (0)) (InternalStep.mk 943112 1081967 0) $
    .split (unitState 5 159 943112 1118218 0 .cone false (0)) (InternalStep.mk 907572 1117920 0) $
    .split (unitState 5 158 907572 1153460 0 .cone false (0)) (InternalStep.mk 872634 1153368 0) $
    .split (unitState 5 157 872634 1188306 0 .cone false (0)) (InternalStep.mk 838380 1188062 0) $
    .split (unitState 5 156 838380 1222316 0 .cone false (0)) (InternalStep.mk 804726 1222222 0) $
    .split (unitState 5 155 804726 1255876 0 .cone false (0)) (InternalStep.mk 771776 1255487 0) $
    .split (unitState 5 154 771776 1288437 0 .cone false (0)) (InternalStep.mk 739354 1288421 0) $
    .split (unitState 5 153 739354 1320843 0 .cone false (0)) (InternalStep.mk 707625 1320513 0) $
    .split (unitState 5 152 707625 1352242 0 .cone false (0)) (InternalStep.mk 676438 1352167 0) $
    .split (unitState 5 151 676438 1383354 0 .cone false (0)) (InternalStep.mk 645978 1382768 0) $
    .split (unitState 5 150 645978 1413228 0 .cone false (0)) (InternalStep.mk 616005 1413054 0) $
    .split (unitState 5 149 616005 1443027 0 .cone false (0)) (InternalStep.mk 586613 1442861 0) $
    .split (unitState 5 148 586613 1472253 0 .cone false (0)) (InternalStep.mk 557775 1472172 0) $
    .split (unitState 5 147 557775 1501010 0 .cone false (0)) (InternalStep.mk 529494 1500972 0) $
    .split (unitState 5 146 529494 1529253 0 .cone false (0)) (InternalStep.mk 501802 1529101 0) $
    .split (unitState 5 145 501802 1556793 0 .cone false (0)) (InternalStep.mk 474759 1556259 0) $
    .split (unitState 5 144 474759 1583302 0 .cone false (0)) (InternalStep.mk 448128 1583298 0) $
    .split (unitState 5 143 448128 1609929 0 .cone false (0)) (InternalStep.mk 422136 1609524 0) $
    .split (unitState 5 142 422136 1635516 0 .cone false (0)) (InternalStep.mk 396606 1635384 0) $
    .split (unitState 5 141 396606 1660914 0 .cone false (0)) (InternalStep.mk 371676 1660478 0) $
    .split (unitState 5 140 371676 1685408 0 .cone false (0)) (InternalStep.mk 347158 1685386 0) $
    .split (unitState 5 139 347158 1709904 0 .cone false (0)) (InternalStep.mk 323175 1709779 0) $
    .split (unitState 5 138 323175 1733762 0 .cone false (0)) (InternalStep.mk 299667 1733744 0) $
    .split (unitState 5 137 299667 1757252 0 .cone false (0)) (InternalStep.mk 276740 1756892 0) $
    .split (unitState 5 136 276740 1779819 0 .cone false (0)) (InternalStep.mk 254218 1779788 0) $
    .split (unitState 5 135 254218 1802310 0 .cone false (0)) (InternalStep.mk 232227 1802080 0) $
    .split (unitState 5 134 232227 1824071 0 .cone false (0)) (InternalStep.mk 210715 1823821 0) $
    .split (unitState 5 133 210715 1845333 0 .cone false (0)) (InternalStep.mk 189658 1845131 0) $
    .split (unitState 5 132 189658 1866188 0 .cone false (0)) (InternalStep.mk 169026 1866126 0) $
    .split (unitState 5 131 169026 1886758 0 .cone false (0)) (InternalStep.mk 148947 1886301 0) $
    .split (unitState 5 130 148947 1906380 0 .cone false (0)) (InternalStep.mk 129246 1906196 0) $
    .split (unitState 5 129 129246 1925897 0 .cone false (0)) (InternalStep.mk 110037 1925507 0) $
    .split (unitState 5 128 110037 1944716 0 .cone false (0)) (InternalStep.mk 91168 1944697 0) $
    .split (unitState 5 127 91168 1963566 0 .cone false (0)) (InternalStep.mk 72771 1963368 0) $
    .split (unitState 5 126 72771 1981765 0 .cone false (0)) (InternalStep.mk 54747 1981755 0) $
    .split (unitState 5 125 54747 1999779 0 .cone false (0)) (InternalStep.mk 37150 1999717 0) $
    .split (unitState 5 124 37150 2017314 0 .cone false (0)) (InternalStep.mk 19964 2017238 0) $
    .split (unitState 5 123 19964 2034424 0 .cone false (0)) (InternalStep.mk 3198 2034273 0) $
    .terminal (unitState 5 122 3198 2051039 0 .cone false (0)) (.paired 1998627 0 52412)
  right :=
    .split (unitState 184 4 53550 2014007 393 .tangent true (0)) (InternalStep.mk 1 213245 0) $
    .split (unitState 184 3 1 266794 393 .cone true (0)) (InternalStep.mk 0 5734 0) $
    .terminal (unitState 184 2 0 5735 0 .cone true (0)) .square

def root_185_2113175 : RootRecord where
  key := ⟨5, 185, 2113175⟩
  split := ⟨false, 2057565, 55610, unitBlocks 84, (-488), 0⟩
  left :=
    .split (unitState 5 184 2057565 55358 84 .enhanced false (-488)) (InternalStep.mk 2002840 55346 0) $
    .split (unitState 5 183 2002840 110071 84 .cone false (0)) (InternalStep.mk 1949133 109726 0) $
    .split (unitState 5 182 1949133 163433 0 .cone false (0)) (InternalStep.mk 1896167 163319 0) $
    .split (unitState 5 181 1896167 216285 0 .cone false (0)) (InternalStep.mk 1844028 216275 0) $
    .split (unitState 5 180 1844028 268414 0 .cone false (0)) (InternalStep.mk 1792746 268352 0) $
    .split (unitState 5 179 1792746 319634 0 .cone false (0)) (InternalStep.mk 1742386 319225 0) $
    .split (unitState 5 178 1742386 369585 0 .cone false (0)) (InternalStep.mk 1692780 369461 0) $
    .split (unitState 5 177 1692780 419067 0 .cone false (0)) (InternalStep.mk 1643976 419001 0) $
    .split (unitState 5 176 1643976 467805 0 .cone false (0)) (InternalStep.mk 1595968 467785 0) $
    .split (unitState 5 175 1595968 515793 0 .cone false (0)) (InternalStep.mk 1548785 515668 0) $
    .split (unitState 5 174 1548785 562851 0 .cone false (0)) (InternalStep.mk 1502403 562681 0) $
    .split (unitState 5 173 1502403 609063 0 .cone false (0)) (InternalStep.mk 1456833 608769 0) $
    .split (unitState 5 172 1456833 654339 0 .cone false (0)) (InternalStep.mk 1411991 654220 0) $
    .split (unitState 5 171 1411991 699062 0 .cone false (0)) (InternalStep.mk 1368000 698594 0) $
    .split (unitState 5 170 1368000 742585 0 .cone false (0)) (InternalStep.mk 1324674 742473 0) $
    .split (unitState 5 169 1324674 785799 0 .cone false (0)) (InternalStep.mk 1282203 785253 0) $
    .split (unitState 5 168 1282203 827724 0 .cone false (0)) (InternalStep.mk 1240344 827676 0) $
    .split (unitState 5 167 1240344 869535 0 .cone false (0)) (InternalStep.mk 1199227 869434 0) $
    .split (unitState 5 166 1199227 910551 0 .cone false (0)) (InternalStep.mk 1158846 910387 0) $
    .split (unitState 5 165 1158846 950768 0 .cone false (0)) (InternalStep.mk 1119228 950400 0) $
    .split (unitState 5 164 1119228 990018 0 .cone false (0)) (InternalStep.mk 1080227 989993 0) $
    .split (unitState 5 163 1080227 1028994 0 .cone false (0)) (InternalStep.mk 1042059 1028420 0) $
    .split (unitState 5 162 1042059 1066588 0 .cone false (0)) (InternalStep.mk 1004481 1066398 0) $
    .split (unitState 5 161 1004481 1103976 0 .cone false (0)) (InternalStep.mk 967610 1103672 0) $
    .split (unitState 5 160 967610 1140543 0 .cone false (0)) (InternalStep.mk 931352 1140466 0) $
    .split (unitState 5 159 931352 1176724 0 .cone false (0)) (InternalStep.mk 895806 1176448 0) $
    .split (unitState 5 158 895806 1211994 0 .cone false (0)) (InternalStep.mk 860863 1211920 0) $
    .split (unitState 5 157 860863 1246863 0 .cone false (0)) (InternalStep.mk 826605 1246633 0) $
    .split (unitState 5 156 826605 1280891 0 .cone false (0)) (InternalStep.mk 792948 1280807 0) $
    .split (unitState 5 155 792948 1314464 0 .cone false (0)) (InternalStep.mk 759996 1314081 0) $
    .split (unitState 5 154 759996 1347033 0 .cone false (0)) (InternalStep.mk 727573 1347019 0) $
    .split (unitState 5 153 727573 1379442 0 .cone false (0)) (InternalStep.mk 695844 1379110 0) $
    .split (unitState 5 152 695844 1410839 0 .cone false (0)) (InternalStep.mk 664658 1410758 0) $
    .split (unitState 5 151 664658 1441944 0 .cone false (0)) (InternalStep.mk 634200 1441348 0) $
    .split (unitState 5 150 634200 1471806 0 .cone false (0)) (InternalStep.mk 604230 1471618 0) $
    .split (unitState 5 149 604230 1501588 0 .cone false (0)) (InternalStep.mk 574842 1501404 0) $
    .split (unitState 5 148 574842 1530792 0 .cone false (0)) (InternalStep.mk 546009 1530689 0) $
    .split (unitState 5 147 546009 1559522 0 .cone false (0)) (InternalStep.mk 517734 1559458 0) $
    .split (unitState 5 146 517734 1587733 0 .cone false (0)) (InternalStep.mk 490049 1587551 0) $
    .split (unitState 5 145 490049 1615236 0 .cone false (0)) (InternalStep.mk 463014 1614668 0) $
    .split (unitState 5 144 463014 1641703 0 .cone false (0)) (InternalStep.mk 436392 1641661 0) $
    .split (unitState 5 143 436392 1668283 0 .cone false (0)) (InternalStep.mk 410410 1667836 0) $
    .split (unitState 5 142 410410 1693818 0 .cone false (0)) (InternalStep.mk 384891 1693640 0) $
    .split (unitState 5 141 384891 1719159 0 .cone false (0)) (InternalStep.mk 359973 1718673 0) $
    .split (unitState 5 140 359973 1743591 0 .cone false (0)) (InternalStep.mk 335468 1743515 0) $
    .split (unitState 5 139 335468 1768020 0 .cone false (0)) (InternalStep.mk 311499 1767837 0) $
    .split (unitState 5 138 311499 1791806 0 .cone false (0)) (InternalStep.mk 288006 1791726 0) $
    .split (unitState 5 137 288006 1815219 0 .cone false (0)) (InternalStep.mk 265095 1814793 0) $
    .split (unitState 5 136 265095 1837704 0 .cone false (0)) (InternalStep.mk 242590 1837603 0) $
    .split (unitState 5 135 242590 1860108 0 .cone false (0)) (InternalStep.mk 220617 1859804 0) $
    .split (unitState 5 134 220617 1881777 0 .cone false (0)) (InternalStep.mk 199057 1881715 0) $
    .split (unitState 5 133 199057 1903275 0 .cone false (0)) (InternalStep.mk 177954 1903253 0) $
    .split (unitState 5 132 177954 1924356 0 .cone false (0)) (InternalStep.mk 157311 1924335 0) $
    .split (unitState 5 131 157311 1944978 0 .cone false (0)) (InternalStep.mk 137157 1944816 0) $
    .split (unitState 5 130 137157 1964970 0 .cone false (0)) (InternalStep.mk 117416 1964942 0) $
    .split (unitState 5 129 117416 1984683 0 .cone false (0)) (InternalStep.mk 98169 1984441 0) $
    .split (unitState 5 128 98169 2003688 0 .cone false (0)) (InternalStep.mk 79296 2003682 0) $
    .split (unitState 5 127 79296 2022555 0 .cone false (0)) (InternalStep.mk 60960 2022112 0) $
    .split (unitState 5 126 60960 2040448 0 .cone false (0)) (InternalStep.mk 42966 2040316 0) $
    .split (unitState 5 125 42966 2058310 0 .cone false (0)) (InternalStep.mk 25400 2058122 0) $
    .split (unitState 5 124 25400 2075688 0 .cone false (0)) (InternalStep.mk 8215 2075605 0) $
    .terminal (unitState 5 123 8215 2092790 0 .cone false (0)) (.paired 2058710 0 34080)
  right :=
    .split (unitState 185 4 55358 2057565 84 .tangent true (0)) (InternalStep.mk 0 216849 0) $
    .split (unitState 185 3 0 272207 84 .cone true (0)) (InternalStep.mk 0 5797 0) $
    .terminal (unitState 185 2 0 5797 0 .cone true (0)) .square

def root_185_2113176 : RootRecord where
  key := ⟨5, 185, 2113176⟩
  split := ⟨false, 2057566, 55610, unitBlocks 89, (438), 0⟩
  left :=
    .split (unitState 5 184 2057566 55343 89 .enhanced false (438)) (InternalStep.mk 2002840 55330 0) $
    .split (unitState 5 183 2002840 110056 89 .cone false (0)) (InternalStep.mk 1949133 109726 0) $
    .split (unitState 5 182 1949133 163433 0 .cone false (0)) (InternalStep.mk 1896167 163319 0) $
    .split (unitState 5 181 1896167 216285 0 .cone false (0)) (InternalStep.mk 1844028 216275 0) $
    .split (unitState 5 180 1844028 268414 0 .cone false (0)) (InternalStep.mk 1792746 268352 0) $
    .split (unitState 5 179 1792746 319634 0 .cone false (0)) (InternalStep.mk 1742386 319225 0) $
    .split (unitState 5 178 1742386 369585 0 .cone false (0)) (InternalStep.mk 1692780 369461 0) $
    .split (unitState 5 177 1692780 419067 0 .cone false (0)) (InternalStep.mk 1643976 419001 0) $
    .split (unitState 5 176 1643976 467805 0 .cone false (0)) (InternalStep.mk 1595968 467785 0) $
    .split (unitState 5 175 1595968 515793 0 .cone false (0)) (InternalStep.mk 1548785 515668 0) $
    .split (unitState 5 174 1548785 562851 0 .cone false (0)) (InternalStep.mk 1502403 562681 0) $
    .split (unitState 5 173 1502403 609063 0 .cone false (0)) (InternalStep.mk 1456833 608769 0) $
    .split (unitState 5 172 1456833 654339 0 .cone false (0)) (InternalStep.mk 1411991 654220 0) $
    .split (unitState 5 171 1411991 699062 0 .cone false (0)) (InternalStep.mk 1368000 698594 0) $
    .split (unitState 5 170 1368000 742585 0 .cone false (0)) (InternalStep.mk 1324674 742473 0) $
    .split (unitState 5 169 1324674 785799 0 .cone false (0)) (InternalStep.mk 1282203 785253 0) $
    .split (unitState 5 168 1282203 827724 0 .cone false (0)) (InternalStep.mk 1240344 827676 0) $
    .split (unitState 5 167 1240344 869535 0 .cone false (0)) (InternalStep.mk 1199227 869434 0) $
    .split (unitState 5 166 1199227 910551 0 .cone false (0)) (InternalStep.mk 1158846 910387 0) $
    .split (unitState 5 165 1158846 950768 0 .cone false (0)) (InternalStep.mk 1119228 950400 0) $
    .split (unitState 5 164 1119228 990018 0 .cone false (0)) (InternalStep.mk 1080227 989993 0) $
    .split (unitState 5 163 1080227 1028994 0 .cone false (0)) (InternalStep.mk 1042059 1028420 0) $
    .split (unitState 5 162 1042059 1066588 0 .cone false (0)) (InternalStep.mk 1004481 1066398 0) $
    .split (unitState 5 161 1004481 1103976 0 .cone false (0)) (InternalStep.mk 967610 1103672 0) $
    .split (unitState 5 160 967610 1140543 0 .cone false (0)) (InternalStep.mk 931352 1140466 0) $
    .split (unitState 5 159 931352 1176724 0 .cone false (0)) (InternalStep.mk 895806 1176448 0) $
    .split (unitState 5 158 895806 1211994 0 .cone false (0)) (InternalStep.mk 860863 1211920 0) $
    .split (unitState 5 157 860863 1246863 0 .cone false (0)) (InternalStep.mk 826605 1246633 0) $
    .split (unitState 5 156 826605 1280891 0 .cone false (0)) (InternalStep.mk 792948 1280807 0) $
    .split (unitState 5 155 792948 1314464 0 .cone false (0)) (InternalStep.mk 759996 1314081 0) $
    .split (unitState 5 154 759996 1347033 0 .cone false (0)) (InternalStep.mk 727573 1347019 0) $
    .split (unitState 5 153 727573 1379442 0 .cone false (0)) (InternalStep.mk 695844 1379110 0) $
    .split (unitState 5 152 695844 1410839 0 .cone false (0)) (InternalStep.mk 664658 1410758 0) $
    .split (unitState 5 151 664658 1441944 0 .cone false (0)) (InternalStep.mk 634200 1441348 0) $
    .split (unitState 5 150 634200 1471806 0 .cone false (0)) (InternalStep.mk 604230 1471618 0) $
    .split (unitState 5 149 604230 1501588 0 .cone false (0)) (InternalStep.mk 574842 1501404 0) $
    .split (unitState 5 148 574842 1530792 0 .cone false (0)) (InternalStep.mk 546009 1530689 0) $
    .split (unitState 5 147 546009 1559522 0 .cone false (0)) (InternalStep.mk 517734 1559458 0) $
    .split (unitState 5 146 517734 1587733 0 .cone false (0)) (InternalStep.mk 490049 1587551 0) $
    .split (unitState 5 145 490049 1615236 0 .cone false (0)) (InternalStep.mk 463014 1614668 0) $
    .split (unitState 5 144 463014 1641703 0 .cone false (0)) (InternalStep.mk 436392 1641661 0) $
    .split (unitState 5 143 436392 1668283 0 .cone false (0)) (InternalStep.mk 410410 1667836 0) $
    .split (unitState 5 142 410410 1693818 0 .cone false (0)) (InternalStep.mk 384891 1693640 0) $
    .split (unitState 5 141 384891 1719159 0 .cone false (0)) (InternalStep.mk 359973 1718673 0) $
    .split (unitState 5 140 359973 1743591 0 .cone false (0)) (InternalStep.mk 335468 1743515 0) $
    .split (unitState 5 139 335468 1768020 0 .cone false (0)) (InternalStep.mk 311499 1767837 0) $
    .split (unitState 5 138 311499 1791806 0 .cone false (0)) (InternalStep.mk 288006 1791726 0) $
    .split (unitState 5 137 288006 1815219 0 .cone false (0)) (InternalStep.mk 265095 1814793 0) $
    .split (unitState 5 136 265095 1837704 0 .cone false (0)) (InternalStep.mk 242590 1837603 0) $
    .split (unitState 5 135 242590 1860108 0 .cone false (0)) (InternalStep.mk 220617 1859804 0) $
    .split (unitState 5 134 220617 1881777 0 .cone false (0)) (InternalStep.mk 199057 1881715 0) $
    .split (unitState 5 133 199057 1903275 0 .cone false (0)) (InternalStep.mk 177954 1903253 0) $
    .split (unitState 5 132 177954 1924356 0 .cone false (0)) (InternalStep.mk 157311 1924335 0) $
    .split (unitState 5 131 157311 1944978 0 .cone false (0)) (InternalStep.mk 137157 1944816 0) $
    .split (unitState 5 130 137157 1964970 0 .cone false (0)) (InternalStep.mk 117416 1964942 0) $
    .split (unitState 5 129 117416 1984683 0 .cone false (0)) (InternalStep.mk 98169 1984441 0) $
    .split (unitState 5 128 98169 2003688 0 .cone false (0)) (InternalStep.mk 79296 2003682 0) $
    .split (unitState 5 127 79296 2022555 0 .cone false (0)) (InternalStep.mk 60960 2022112 0) $
    .split (unitState 5 126 60960 2040448 0 .cone false (0)) (InternalStep.mk 42966 2040316 0) $
    .split (unitState 5 125 42966 2058310 0 .cone false (0)) (InternalStep.mk 25400 2058122 0) $
    .split (unitState 5 124 25400 2075688 0 .cone false (0)) (InternalStep.mk 8215 2075605 0) $
    .terminal (unitState 5 123 8215 2092790 0 .cone false (0)) (.paired 2058710 0 34080)
  right :=
    .split (unitState 185 4 55343 2057566 89 .tangent true (0)) (InternalStep.mk 0 216849 0) $
    .split (unitState 185 3 0 272192 89 .cone true (0)) (InternalStep.mk 0 5797 0) $
    .terminal (unitState 185 2 0 5797 0 .cone true (0)) .square

def root_186_2158327 : RootRecord where
  key := ⟨5, 186, 2158327⟩
  split := ⟨false, 2101826, 56501, unitBlocks 210, (-266), 0⟩
  left :=
    .split (unitState 5 185 2101826 55871 210 .enhanced false (-266)) (InternalStep.mk 2046322 55451 0) $
    .split (unitState 5 184 2046322 110955 210 .cone false (0)) (InternalStep.mk 1991754 110944 0) $
    .split (unitState 5 183 1991754 165512 0 .cone false (0)) (InternalStep.mk 1937970 165220 0) $
    .split (unitState 5 182 1937970 219004 0 .cone false (0)) (InternalStep.mk 1885065 218646 0) $
    .split (unitState 5 181 1885065 271551 0 .cone false (0)) (InternalStep.mk 1832987 271297 0) $
    .split (unitState 5 180 1832987 323375 0 .cone false (0)) (InternalStep.mk 1781721 323248 0) $
    .split (unitState 5 179 1781721 374514 0 .cone false (0)) (InternalStep.mk 1731288 374394 0) $
    .split (unitState 5 178 1731288 424827 0 .cone false (0)) (InternalStep.mk 1681655 424809 0) $
    .split (unitState 5 177 1681655 474442 0 .cone false (0)) (InternalStep.mk 1633002 473774 0) $
    .split (unitState 5 176 1633002 522427 0 .cone false (0)) (InternalStep.mk 1585012 522334 0) $
    .split (unitState 5 175 1585012 570324 0 .cone false (0)) (InternalStep.mk 1537935 569776 0) $
    .split (unitState 5 174 1537935 616853 0 .cone false (0)) (InternalStep.mk 1491528 616781 0) $
    .split (unitState 5 173 1491528 663188 0 .cone false (0)) (InternalStep.mk 1445934 662988 0) $
    .split (unitState 5 172 1445934 708582 0 .cone false (0)) (InternalStep.mk 1401069 708553 0) $
    .split (unitState 5 171 1401069 753418 0 .cone false (0)) (InternalStep.mk 1357056 753036 0) $
    .split (unitState 5 170 1357056 797049 0 .cone false (0)) (InternalStep.mk 1313709 797019 0) $
    .split (unitState 5 169 1313709 840366 0 .cone false (0)) (InternalStep.mk 1271218 839898 0) $
    .split (unitState 5 168 1271218 882389 0 .cone false (0)) (InternalStep.mk 1229382 882248 0) $
    .split (unitState 5 167 1229382 924084 0 .cone false (0)) (InternalStep.mk 1188372 923556 0) $
    .split (unitState 5 166 1188372 964566 0 .cone false (0)) (InternalStep.mk 1147973 964472 0) $
    .split (unitState 5 165 1147973 1004871 0 .cone false (0)) (InternalStep.mk 1108338 1004569 0) $
    .split (unitState 5 164 1108338 1044204 0 .cone false (0)) (InternalStep.mk 1069362 1044078 0) $
    .split (unitState 5 163 1069362 1083054 0 .cone false (0)) (InternalStep.mk 1031138 1082701 0) $
    .split (unitState 5 162 1031138 1120925 0 .cone false (0)) (InternalStep.mk 993546 1120789 0) $
    .split (unitState 5 161 993546 1158381 0 .cone false (0)) (InternalStep.mk 956662 1158127 0) $
    .split (unitState 5 160 956662 1195011 0 .cone false (0)) (InternalStep.mk 920392 1194980 0) $
    .split (unitState 5 159 920392 1231250 0 .cone false (0)) (InternalStep.mk 884835 1231016 0) $
    .split (unitState 5 158 884835 1266573 0 .cone false (0)) (InternalStep.mk 849882 1266537 0) $
    .split (unitState 5 157 849882 1301490 0 .cone false (0)) (InternalStep.mk 815615 1301294 0) $
    .split (unitState 5 156 815615 1335561 0 .cone false (0)) (InternalStep.mk 781950 1335507 0) $
    .split (unitState 5 155 781950 1369172 0 .cone false (0)) (InternalStep.mk 748991 1368815 0) $
    .split (unitState 5 154 748991 1401774 0 .cone false (0)) (InternalStep.mk 716639 1401476 0) $
    .split (unitState 5 153 716639 1433828 0 .cone false (0)) (InternalStep.mk 684828 1433820 0) $
    .split (unitState 5 152 684828 1465631 0 .cone false (0)) (InternalStep.mk 653638 1465564 0) $
    .split (unitState 5 151 653638 1496754 0 .cone false (0)) (InternalStep.mk 623177 1496168 0) $
    .split (unitState 5 150 623177 1526629 0 .cone false (0)) (InternalStep.mk 593205 1526447 0) $
    .split (unitState 5 149 593205 1556419 0 .cone false (0)) (InternalStep.mk 563816 1556237 0) $
    .split (unitState 5 148 563816 1585626 0 .cone false (0)) (InternalStep.mk 534983 1585521 0) $
    .split (unitState 5 147 534983 1614354 0 .cone false (0)) (InternalStep.mk 506709 1614284 0) $
    .split (unitState 5 146 506709 1642558 0 .cone false (0)) (InternalStep.mk 479026 1642366 0) $
    .split (unitState 5 145 479026 1670049 0 .cone false (0)) (InternalStep.mk 451849 1670043 0) $
    .split (unitState 5 144 451849 1697220 0 .cone false (0)) (InternalStep.mk 425232 1697156 0) $
    .split (unitState 5 143 425232 1723773 0 .cone false (0)) (InternalStep.mk 399256 1723300 0) $
    .split (unitState 5 142 399256 1749276 0 .cone false (0)) (InternalStep.mk 373744 1749068 0) $
    .split (unitState 5 141 373744 1774580 0 .cone false (0)) (InternalStep.mk 348834 1774060 0) $
    .split (unitState 5 140 348834 1798970 0 .cone false (0)) (InternalStep.mk 324338 1798856 0) $
    .split (unitState 5 139 324338 1823352 0 .cone false (0)) (InternalStep.mk 300379 1823127 0) $
    .split (unitState 5 138 300379 1847086 0 .cone false (0)) (InternalStep.mk 276897 1846960 0) $
    .split (unitState 5 137 276897 1870442 0 .cone false (0)) (InternalStep.mk 253998 1869966 0) $
    .split (unitState 5 136 253998 1892865 0 .cone false (0)) (InternalStep.mk 231472 1892845 0) $
    .split (unitState 5 135 231472 1915371 0 .cone false (0)) (InternalStep.mk 209547 1914874 0) $
    .split (unitState 5 134 209547 1936799 0 .cone false (0)) (InternalStep.mk 188002 1936675 0) $
    .split (unitState 5 133 188002 1958220 0 .cone false (0)) (InternalStep.mk 166915 1958132 0) $
    .split (unitState 5 132 166915 1979219 0 .cone false (0)) (InternalStep.mk 146289 1979128 0) $
    .split (unitState 5 131 146289 1999754 0 .cone false (0)) (InternalStep.mk 126153 1999518 0) $
    .split (unitState 5 130 126153 2019654 0 .cone false (0)) (InternalStep.mk 106431 2019548 0) $
    .split (unitState 5 129 106431 2039270 0 .cone false (0)) (InternalStep.mk 87204 2038946 0) $
    .split (unitState 5 128 87204 2058173 0 .cone false (0)) (InternalStep.mk 68352 2058081 0) $
    .split (unitState 5 127 68352 2076933 0 .cone false (0)) (InternalStep.mk 49911 2076904 0) $
    .split (unitState 5 126 49911 2095345 0 .cone false (0)) (InternalStep.mk 31941 2095115 0) $
    .split (unitState 5 125 31941 2113085 0 .cone false (0)) (InternalStep.mk 14400 2112795 0) $
    .terminal (unitState 5 124 14400 2130336 0 .cone false (0)) (.paired 2119200 0 11136)
  right :=
    .split (unitState 186 4 55871 2101826 210 .tangent true (0)) (InternalStep.mk 2 220075 0) $
    .split (unitState 186 3 2 275944 210 .cone true (0)) (InternalStep.mk 1 5734 0) $
    .terminal (unitState 186 2 1 5735 0 .cone true (0)) .square

def root_186_2158328 : RootRecord where
  key := ⟨5, 186, 2158328⟩
  split := ⟨false, 2101827, 56501, unitBlocks 215, (665), 0⟩
  left :=
    .split (unitState 5 185 2101827 55856 215 .enhanced false (665)) (InternalStep.mk 2046322 55435 0) $
    .split (unitState 5 184 2046322 110940 215 .cone false (0)) (InternalStep.mk 1991800 110761 0) $
    .split (unitState 5 183 1991800 165283 0 .cone false (0)) (InternalStep.mk 1937970 165174 0) $
    .split (unitState 5 182 1937970 219004 0 .cone false (0)) (InternalStep.mk 1885065 218646 0) $
    .split (unitState 5 181 1885065 271551 0 .cone false (0)) (InternalStep.mk 1832987 271297 0) $
    .split (unitState 5 180 1832987 323375 0 .cone false (0)) (InternalStep.mk 1781721 323248 0) $
    .split (unitState 5 179 1781721 374514 0 .cone false (0)) (InternalStep.mk 1731288 374394 0) $
    .split (unitState 5 178 1731288 424827 0 .cone false (0)) (InternalStep.mk 1681655 424809 0) $
    .split (unitState 5 177 1681655 474442 0 .cone false (0)) (InternalStep.mk 1633002 473774 0) $
    .split (unitState 5 176 1633002 522427 0 .cone false (0)) (InternalStep.mk 1585012 522334 0) $
    .split (unitState 5 175 1585012 570324 0 .cone false (0)) (InternalStep.mk 1537935 569776 0) $
    .split (unitState 5 174 1537935 616853 0 .cone false (0)) (InternalStep.mk 1491528 616781 0) $
    .split (unitState 5 173 1491528 663188 0 .cone false (0)) (InternalStep.mk 1445934 662988 0) $
    .split (unitState 5 172 1445934 708582 0 .cone false (0)) (InternalStep.mk 1401069 708553 0) $
    .split (unitState 5 171 1401069 753418 0 .cone false (0)) (InternalStep.mk 1357056 753036 0) $
    .split (unitState 5 170 1357056 797049 0 .cone false (0)) (InternalStep.mk 1313709 797019 0) $
    .split (unitState 5 169 1313709 840366 0 .cone false (0)) (InternalStep.mk 1271218 839898 0) $
    .split (unitState 5 168 1271218 882389 0 .cone false (0)) (InternalStep.mk 1229382 882248 0) $
    .split (unitState 5 167 1229382 924084 0 .cone false (0)) (InternalStep.mk 1188372 923556 0) $
    .split (unitState 5 166 1188372 964566 0 .cone false (0)) (InternalStep.mk 1147973 964472 0) $
    .split (unitState 5 165 1147973 1004871 0 .cone false (0)) (InternalStep.mk 1108338 1004569 0) $
    .split (unitState 5 164 1108338 1044204 0 .cone false (0)) (InternalStep.mk 1069362 1044078 0) $
    .split (unitState 5 163 1069362 1083054 0 .cone false (0)) (InternalStep.mk 1031138 1082701 0) $
    .split (unitState 5 162 1031138 1120925 0 .cone false (0)) (InternalStep.mk 993546 1120789 0) $
    .split (unitState 5 161 993546 1158381 0 .cone false (0)) (InternalStep.mk 956662 1158127 0) $
    .split (unitState 5 160 956662 1195011 0 .cone false (0)) (InternalStep.mk 920392 1194980 0) $
    .split (unitState 5 159 920392 1231250 0 .cone false (0)) (InternalStep.mk 884835 1231016 0) $
    .split (unitState 5 158 884835 1266573 0 .cone false (0)) (InternalStep.mk 849882 1266537 0) $
    .split (unitState 5 157 849882 1301490 0 .cone false (0)) (InternalStep.mk 815615 1301294 0) $
    .split (unitState 5 156 815615 1335561 0 .cone false (0)) (InternalStep.mk 781950 1335507 0) $
    .split (unitState 5 155 781950 1369172 0 .cone false (0)) (InternalStep.mk 748991 1368815 0) $
    .split (unitState 5 154 748991 1401774 0 .cone false (0)) (InternalStep.mk 716639 1401476 0) $
    .split (unitState 5 153 716639 1433828 0 .cone false (0)) (InternalStep.mk 684828 1433820 0) $
    .split (unitState 5 152 684828 1465631 0 .cone false (0)) (InternalStep.mk 653638 1465564 0) $
    .split (unitState 5 151 653638 1496754 0 .cone false (0)) (InternalStep.mk 623177 1496168 0) $
    .split (unitState 5 150 623177 1526629 0 .cone false (0)) (InternalStep.mk 593205 1526447 0) $
    .split (unitState 5 149 593205 1556419 0 .cone false (0)) (InternalStep.mk 563816 1556237 0) $
    .split (unitState 5 148 563816 1585626 0 .cone false (0)) (InternalStep.mk 534983 1585521 0) $
    .split (unitState 5 147 534983 1614354 0 .cone false (0)) (InternalStep.mk 506709 1614284 0) $
    .split (unitState 5 146 506709 1642558 0 .cone false (0)) (InternalStep.mk 479026 1642366 0) $
    .split (unitState 5 145 479026 1670049 0 .cone false (0)) (InternalStep.mk 451849 1670043 0) $
    .split (unitState 5 144 451849 1697220 0 .cone false (0)) (InternalStep.mk 425232 1697156 0) $
    .split (unitState 5 143 425232 1723773 0 .cone false (0)) (InternalStep.mk 399256 1723300 0) $
    .split (unitState 5 142 399256 1749276 0 .cone false (0)) (InternalStep.mk 373744 1749068 0) $
    .split (unitState 5 141 373744 1774580 0 .cone false (0)) (InternalStep.mk 348834 1774060 0) $
    .split (unitState 5 140 348834 1798970 0 .cone false (0)) (InternalStep.mk 324338 1798856 0) $
    .split (unitState 5 139 324338 1823352 0 .cone false (0)) (InternalStep.mk 300379 1823127 0) $
    .split (unitState 5 138 300379 1847086 0 .cone false (0)) (InternalStep.mk 276897 1846960 0) $
    .split (unitState 5 137 276897 1870442 0 .cone false (0)) (InternalStep.mk 253998 1869966 0) $
    .split (unitState 5 136 253998 1892865 0 .cone false (0)) (InternalStep.mk 231472 1892845 0) $
    .split (unitState 5 135 231472 1915371 0 .cone false (0)) (InternalStep.mk 209547 1914874 0) $
    .split (unitState 5 134 209547 1936799 0 .cone false (0)) (InternalStep.mk 188002 1936675 0) $
    .split (unitState 5 133 188002 1958220 0 .cone false (0)) (InternalStep.mk 166915 1958132 0) $
    .split (unitState 5 132 166915 1979219 0 .cone false (0)) (InternalStep.mk 146289 1979128 0) $
    .split (unitState 5 131 146289 1999754 0 .cone false (0)) (InternalStep.mk 126153 1999518 0) $
    .split (unitState 5 130 126153 2019654 0 .cone false (0)) (InternalStep.mk 106431 2019548 0) $
    .split (unitState 5 129 106431 2039270 0 .cone false (0)) (InternalStep.mk 87204 2038946 0) $
    .split (unitState 5 128 87204 2058173 0 .cone false (0)) (InternalStep.mk 68352 2058081 0) $
    .split (unitState 5 127 68352 2076933 0 .cone false (0)) (InternalStep.mk 49911 2076904 0) $
    .split (unitState 5 126 49911 2095345 0 .cone false (0)) (InternalStep.mk 31941 2095115 0) $
    .split (unitState 5 125 31941 2113085 0 .cone false (0)) (InternalStep.mk 14400 2112795 0) $
    .terminal (unitState 5 124 14400 2130336 0 .cone false (0)) (.paired 2119200 0 11136)
  right :=
    .split (unitState 186 4 55856 2101827 215 .tangent true (0)) (InternalStep.mk 2 220075 0) $
    .split (unitState 186 3 2 275929 215 .cone true (0)) (InternalStep.mk 1 5734 0) $
    .terminal (unitState 186 2 1 5735 0 .cone true (0)) .square

def root_187_2204198 : RootRecord where
  key := ⟨5, 187, 2204198⟩
  split := ⟨false, 2146796, 57402, unitBlocks 733, (-720), 0⟩
  left :=
    .split (unitState 5 186 2146796 55203 733 .enhanced false (-720)) (InternalStep.mk 2090361 54948 0) $
    .split (unitState 5 185 2090361 111383 733 .cone false (0)) (InternalStep.mk 2035407 110970 0) $
    .split (unitState 5 184 2035407 165924 0 .cone false (0)) (InternalStep.mk 1980714 165779 0) $
    .split (unitState 5 183 1980714 220472 0 .cone false (0)) (InternalStep.mk 1926990 219940 0) $
    .split (unitState 5 182 1926990 273664 0 .cone false (0)) (InternalStep.mk 1874054 273428 0) $
    .split (unitState 5 181 1874054 326364 0 .cone false (0)) (InternalStep.mk 1821946 326228 0) $
    .split (unitState 5 180 1821946 378336 0 .cone false (0)) (InternalStep.mk 1770651 378323 0) $
    .split (unitState 5 179 1770651 429618 0 .cone false (0)) (InternalStep.mk 1720190 429608 0) $
    .split (unitState 5 178 1720190 480069 0 .cone false (0)) (InternalStep.mk 1670619 479803 0) $
    .split (unitState 5 177 1670619 529374 0 .cone false (0)) (InternalStep.mk 1621851 529162 0) $
    .split (unitState 5 176 1621851 577930 0 .cone false (0)) (InternalStep.mk 1573880 577760 0) $
    .split (unitState 5 175 1573880 625731 0 .cone false (0)) (InternalStep.mk 1526735 625452 0) $
    .split (unitState 5 174 1526735 672597 0 .cone false (0)) (InternalStep.mk 1480392 672269 0) $
    .split (unitState 5 173 1480392 718612 0 .cone false (0)) (InternalStep.mk 1434862 718156 0) $
    .split (unitState 5 172 1434862 763686 0 .cone false (0)) (InternalStep.mk 1390018 763572 0) $
    .split (unitState 5 171 1390018 808416 0 .cone false (0)) (InternalStep.mk 1345941 808287 0) $
    .split (unitState 5 170 1345941 852364 0 .cone false (0)) (InternalStep.mk 1302659 852074 0) $
    .split (unitState 5 169 1302659 895356 0 .cone false (0)) (InternalStep.mk 1260064 895300 0) $
    .split (unitState 5 168 1260064 937895 0 .cone false (0)) (InternalStep.mk 1218210 937824 0) $
    .split (unitState 5 167 1218210 979678 0 .cone false (0)) (InternalStep.mk 1177183 979216 0) $
    .split (unitState 5 166 1177183 1020243 0 .cone false (0)) (InternalStep.mk 1136768 1020211 0) $
    .split (unitState 5 165 1136768 1060626 0 .cone false (0)) (InternalStep.mk 1097118 1060382 0) $
    .split (unitState 5 164 1097118 1100032 0 .cone false (0)) (InternalStep.mk 1058128 1099960 0) $
    .split (unitState 5 163 1058128 1138950 0 .cone false (0)) (InternalStep.mk 1019891 1138647 0) $
    .split (unitState 5 162 1019891 1176884 0 .cone false (0)) (InternalStep.mk 982287 1176794 0) $
    .split (unitState 5 161 982287 1214398 0 .cone false (0)) (InternalStep.mk 945392 1214186 0) $
    .split (unitState 5 160 945392 1251081 0 .cone false (0)) (InternalStep.mk 909152 1250929 0) $
    .split (unitState 5 159 909152 1287169 0 .cone false (0)) (InternalStep.mk 873546 1287128 0) $
    .split (unitState 5 158 873546 1322734 0 .cone false (0)) (InternalStep.mk 838585 1322728 0) $
    .split (unitState 5 157 838585 1357689 0 .cone false (0)) (InternalStep.mk 804311 1357519 0) $
    .split (unitState 5 156 804311 1391793 0 .cone false (0)) (InternalStep.mk 770640 1391761 0) $
    .split (unitState 5 155 770640 1425432 0 .cone false (0)) (InternalStep.mk 737676 1425093 0) $
    .split (unitState 5 154 737676 1458057 0 .cone false (0)) (InternalStep.mk 705320 1457773 0) $
    .split (unitState 5 153 705320 1490129 0 .cone false (0)) (InternalStep.mk 673659 1489523 0) $
    .split (unitState 5 152 673659 1521184 0 .cone false (0)) (InternalStep.mk 642466 1521127 0) $
    .split (unitState 5 151 642466 1552320 0 .cone false (0)) (InternalStep.mk 612003 1551740 0) $
    .split (unitState 5 150 612003 1582203 0 .cone false (0)) (InternalStep.mk 582030 1582023 0) $
    .split (unitState 5 149 582030 1611996 0 .cone false (0)) (InternalStep.mk 552641 1611812 0) $
    .split (unitState 5 148 552641 1641201 0 .cone false (0)) (InternalStep.mk 523809 1641090 0) $
    .split (unitState 5 147 523809 1669922 0 .cone false (0)) (InternalStep.mk 495537 1669842 0) $
    .split (unitState 5 146 495537 1698114 0 .cone false (0)) (InternalStep.mk 467857 1697908 0) $
    .split (unitState 5 145 467857 1725588 0 .cone false (0)) (InternalStep.mk 440684 1725564 0) $
    .split (unitState 5 144 440684 1752737 0 .cone false (0)) (InternalStep.mk 414072 1752651 0) $
    .split (unitState 5 143 414072 1779263 0 .cone false (0)) (InternalStep.mk 388102 1778764 0) $
    .split (unitState 5 142 388102 1804734 0 .cone false (0)) (InternalStep.mk 362597 1804496 0) $
    .split (unitState 5 141 362597 1830001 0 .cone false (0)) (InternalStep.mk 337695 1829447 0) $
    .split (unitState 5 140 337695 1854349 0 .cone false (0)) (InternalStep.mk 313173 1854336 0) $
    .split (unitState 5 139 313173 1878858 0 .cone false (0)) (InternalStep.mk 289259 1878452 0) $
    .split (unitState 5 138 289259 1902366 0 .cone false (0)) (InternalStep.mk 265788 1902194 0) $
    .split (unitState 5 137 265788 1925665 0 .cone false (0)) (InternalStep.mk 242901 1925139 0) $
    .split (unitState 5 136 242901 1948026 0 .cone false (0)) (InternalStep.mk 220388 1947952 0) $
    .split (unitState 5 135 220388 1970465 0 .cone false (0)) (InternalStep.mk 198342 1970446 0) $
    .split (unitState 5 134 198342 1992492 0 .cone false (0)) (InternalStep.mk 176813 1992302 0) $
    .split (unitState 5 133 176813 2013831 0 .cone false (0)) (InternalStep.mk 155743 2013673 0) $
    .split (unitState 5 132 155743 2034743 0 .cone false (0)) (InternalStep.mk 135102 2034709 0) $
    .split (unitState 5 131 135102 2055350 0 .cone false (0)) (InternalStep.mk 115018 2054905 0) $
    .split (unitState 5 130 115018 2074989 0 .cone false (0)) (InternalStep.mk 95316 2074801 0) $
    .split (unitState 5 129 95316 2094503 0 .cone false (0)) (InternalStep.mk 76110 2094093 0) $
    .split (unitState 5 128 76110 2113299 0 .cone false (0)) (InternalStep.mk 57248 2113244 0) $
    .split (unitState 5 127 57248 2132106 0 .cone false (0)) (InternalStep.mk 38862 2131856 0) $
    .split (unitState 5 126 38862 2150242 0 .cone false (0)) (InternalStep.mk 20853 2150164 0) $
    .split (unitState 5 125 20853 2168173 0 .cone false (0)) (InternalStep.mk 3275 2168027 0) $
    .terminal (unitState 5 124 3275 2185605 0 .cone false (0)) (.paired 2130325 0 55280)
  right :=
    .split (unitState 187 4 55203 2146796 733 .tangent true (0)) (InternalStep.mk 0 223893 0) $
    .split (unitState 187 3 0 279096 733 .cone true (0)) (InternalStep.mk 0 5922 0) $
    .terminal (unitState 187 2 0 5922 0 .cone true (0)) .square

def records27 : List RootRecord := [root_183_2025001, root_184_2068735, root_184_2068736, root_185_2113175, root_185_2113176, root_186_2158327, root_186_2158328, root_187_2204198]

set_option maxHeartbeats 6000000 in
private theorem records27_checked_impl : records27.all RootRecord.degreeFiveChecked = true := by decide +kernel

theorem records27_checked : records27.all RootRecord.degreeFiveChecked = true := records27_checked_impl

end
end BDD.GeneralDegree.DegreeFive.Bridge
