module

public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Support

import all Mathlib.Data.List.Sort

namespace BDD.GeneralDegree.DegreeFive.Bridge

@[expose] public section
open UnitTransfer

set_option maxRecDepth 8192

def root_191_2395035 : RootRecord where
  key := ⟨5, 191, 2395035⟩
  split := ⟨false, 2333937, 61098, unitBlocks 135, (276), 0⟩
  left :=
    .split (unitState 5 190 2333937 60693 135 .enhanced false (276)) (InternalStep.mk 2273863 60352 0) $
    .split (unitState 5 189 2273863 120426 135 .cone false (0)) (InternalStep.mk 2214891 119801 0) $
    .split (unitState 5 188 2214891 178773 0 .cone false (0)) (InternalStep.mk 2156595 178710 0) $
    .split (unitState 5 187 2156595 237006 0 .cone false (0)) (InternalStep.mk 2099262 236730 0) $
    .split (unitState 5 186 2099262 294063 0 .cone false (0)) (InternalStep.mk 2042838 293751 0) $
    .split (unitState 5 185 2042838 350175 0 .cone false (0)) (InternalStep.mk 1987307 349853 0) $
    .split (unitState 5 184 1987307 405384 0 .cone false (0)) (InternalStep.mk 1932598 405297 0) $
    .split (unitState 5 183 1932598 460006 0 .cone false (0)) (InternalStep.mk 1878861 459520 0) $
    .split (unitState 5 182 1878861 513257 0 .cone false (0)) (InternalStep.mk 1825915 513055 0) $
    .split (unitState 5 181 1825915 566001 0 .cone false (0)) (InternalStep.mk 1773800 565887 0) $
    .split (unitState 5 180 1773800 618002 0 .cone false (0)) (InternalStep.mk 1722501 617999 0) $
    .split (unitState 5 179 1722501 669298 0 .cone false (0)) (InternalStep.mk 1672039 669286 0) $
    .split (unitState 5 178 1672039 719748 0 .cone false (0)) (InternalStep.mk 1622470 719468 0) $
    .split (unitState 5 177 1622470 769037 0 .cone false (0)) (InternalStep.mk 1573707 768799 0) $
    .split (unitState 5 176 1573707 817562 0 .cone false (0)) (InternalStep.mk 1525700 817529 0) $
    .split (unitState 5 175 1525700 865536 0 .cone false (0)) (InternalStep.mk 1478610 865032 0) $
    .split (unitState 5 174 1478610 912122 0 .cone false (0)) (InternalStep.mk 1432194 912078 0) $
    .split (unitState 5 173 1432194 958494 0 .cone false (0)) (InternalStep.mk 1386595 958306 0) $
    .split (unitState 5 172 1386595 1003905 0 .cone false (0)) (InternalStep.mk 1341729 1003872 0) $
    .split (unitState 5 171 1341729 1048738 0 .cone false (0)) (InternalStep.mk 1297719 1048336 0) $
    .split (unitState 5 170 1297719 1092346 0 .cone false (0)) (InternalStep.mk 1254379 1092280 0) $
    .split (unitState 5 169 1254379 1135620 0 .cone false (0)) (InternalStep.mk 1211899 1135100 0) $
    .split (unitState 5 168 1211899 1177580 0 .cone false (0)) (InternalStep.mk 1170036 1177538 0) $
    .split (unitState 5 167 1170036 1219401 0 .cone false (0)) (InternalStep.mk 1128920 1219286 0) $
    .split (unitState 5 166 1128920 1260402 0 .cone false (0)) (InternalStep.mk 1088545 1260204 0) $
    .split (unitState 5 165 1088545 1300579 0 .cone false (0)) (InternalStep.mk 1048938 1300157 0) $
    .split (unitState 5 164 1048938 1339764 0 .cone false (0)) (InternalStep.mk 1009953 1339665 0) $
    .split (unitState 5 163 1009953 1378650 0 .cone false (0)) (InternalStep.mk 971643 1378630 0) $
    .split (unitState 5 162 971643 1416940 0 .cone false (0)) (InternalStep.mk 934092 1416632 0) $
    .split (unitState 5 161 934092 1454183 0 .cone false (0)) (InternalStep.mk 897253 1453741 0) $
    .split (unitState 5 160 897253 1490580 0 .cone false (0)) (InternalStep.mk 860992 1490504 0) $
    .split (unitState 5 159 860992 1526765 0 .cone false (0)) (InternalStep.mk 825528 1526152 0) $
    .split (unitState 5 158 825528 1561616 0 .cone false (0)) (InternalStep.mk 790632 1561344 0) $
    .split (unitState 5 157 790632 1596240 0 .cone false (0)) (InternalStep.mk 756426 1595792 0) $
    .split (unitState 5 156 756426 1629998 0 .cone false (0)) (InternalStep.mk 722748 1629986 0) $
    .split (unitState 5 155 722748 1663664 0 .cone false (0)) (InternalStep.mk 689781 1663329 0) $
    .split (unitState 5 154 689781 1696296 0 .cone false (0)) (InternalStep.mk 657426 1696000 0) $
    .split (unitState 5 153 657426 1728355 0 .cone false (0)) (InternalStep.mk 625617 1728329 0) $
    .split (unitState 5 152 625617 1760138 0 .cone false (0)) (InternalStep.mk 594434 1760033 0) $
    .split (unitState 5 151 594434 1791216 0 .cone false (0)) (InternalStep.mk 563834 1791172 0) $
    .split (unitState 5 150 563834 1821772 0 .cone false (0)) (InternalStep.mk 533880 1821508 0) $
    .split (unitState 5 149 533880 1851462 0 .cone false (0)) (InternalStep.mk 504514 1851178 0) $
    .split (unitState 5 148 504514 1880544 0 .cone false (0)) (InternalStep.mk 475672 1880464 0) $
    .split (unitState 5 147 475672 1909306 0 .cone false (0)) (InternalStep.mk 447468 1908947 0) $
    .split (unitState 5 146 447468 1937151 0 .cone false (0)) (InternalStep.mk 419750 1937087 0) $
    .split (unitState 5 145 419750 1964805 0 .cone false (0)) (InternalStep.mk 392689 1964327 0) $
    .split (unitState 5 144 392689 1991388 0 .cone false (0)) (InternalStep.mk 366084 1991265 0) $
    .split (unitState 5 143 366084 2017870 0 .cone false (0)) (InternalStep.mk 340054 2017600 0) $
    .split (unitState 5 142 340054 2043630 0 .cone false (0)) (InternalStep.mk 314530 2043458 0) $
    .split (unitState 5 141 314530 2068982 0 .cone false (0)) (InternalStep.mk 289614 2068474 0) $
    .split (unitState 5 140 289614 2093390 0 .cone false (0)) (InternalStep.mk 265118 2093264 0) $
    .split (unitState 5 139 265118 2117760 0 .cone false (0)) (InternalStep.mk 241165 2117499 0) $
    .split (unitState 5 138 241165 2141452 0 .cone false (0)) (InternalStep.mk 217695 2141266 0) $
    .split (unitState 5 137 217695 2164736 0 .cone false (0)) (InternalStep.mk 194677 2164720 0) $
    .split (unitState 5 136 194677 2187738 0 .cone false (0)) (InternalStep.mk 172176 2187606 0) $
    .split (unitState 5 135 172176 2210107 0 .cone false (0)) (InternalStep.mk 150147 2210010 0) $
    .split (unitState 5 134 150147 2232039 0 .cone false (0)) (InternalStep.mk 128573 2232017 0) $
    .split (unitState 5 133 128573 2253591 0 .cone false (0)) (InternalStep.mk 107464 2253577 0) $
    .split (unitState 5 132 107464 2274686 0 .cone false (0)) (InternalStep.mk 86823 2274641 0) $
    .split (unitState 5 131 86823 2295282 0 .cone false (0)) (InternalStep.mk 66679 2295064 0) $
    .split (unitState 5 130 66679 2315208 0 .cone false (0)) (InternalStep.mk 46956 2315092 0) $
    .split (unitState 5 129 46956 2334815 0 .cone false (0)) (InternalStep.mk 27735 2334453 0) $
    .split (unitState 5 128 27735 2353674 0 .cone false (0)) (InternalStep.mk 8864 2353643 0) $
    .terminal (unitState 5 127 8864 2372514 0 .cone false (0)) (.paired 2334464 0 38050)
  right :=
    .split (unitState 191 4 60693 2333937 135 .tangent true (0)) (InternalStep.mk 0 238438 0) $
    .split (unitState 191 3 0 299131 135 .cone true (0)) (InternalStep.mk 0 6176 0) $
    .terminal (unitState 191 2 0 6176 0 .cone true (0)) .square

def root_192_2444619 : RootRecord where
  key := ⟨5, 192, 2444619⟩
  split := ⟨false, 2382572, 62047, unitBlocks 618, (-710), 0⟩
  left :=
    .split (unitState 5 191 2382572 60193 618 .enhanced false (-710)) (InternalStep.mk 2321605 59678 0) $
    .split (unitState 5 190 2321605 120645 618 .cone false (0)) (InternalStep.mk 2261988 120339 0) $
    .split (unitState 5 189 2261988 179956 0 .cone false (0)) (InternalStep.mk 2202795 179804 0) $
    .split (unitState 5 188 2202795 238997 0 .cone false (0)) (InternalStep.mk 2144516 238865 0) $
    .split (unitState 5 187 2144516 297144 0 .cone false (0)) (InternalStep.mk 2087294 296425 0) $
    .split (unitState 5 186 2087294 353647 0 .cone false (0)) (InternalStep.mk 2030841 353449 0) $
    .split (unitState 5 185 2030841 409902 0 .cone false (0)) (InternalStep.mk 1975282 409690 0) $
    .split (unitState 5 184 1975282 465249 0 .cone false (0)) (InternalStep.mk 1920592 465085 0) $
    .split (unitState 5 183 1920592 519775 0 .cone false (0)) (InternalStep.mk 1866783 519574 0) $
    .split (unitState 5 182 1866783 573383 0 .cone false (0)) (InternalStep.mk 1813812 573279 0) $
    .split (unitState 5 181 1813812 626250 0 .cone false (0)) (InternalStep.mk 1761673 626230 0) $
    .split (unitState 5 180 1761673 678369 0 .cone false (0)) (InternalStep.mk 1710396 678277 0) $
    .split (unitState 5 179 1710396 729554 0 .cone false (0)) (InternalStep.mk 1660046 729095 0) $
    .split (unitState 5 178 1660046 779445 0 .cone false (0)) (InternalStep.mk 1610455 779251 0) $
    .split (unitState 5 177 1610455 828842 0 .cone false (0)) (InternalStep.mk 1561671 828686 0) $
    .split (unitState 5 176 1561671 877470 0 .cone false (0)) (InternalStep.mk 1513688 877340 0) $
    .split (unitState 5 175 1513688 925323 0 .cone false (0)) (InternalStep.mk 1466535 925068 0) $
    .split (unitState 5 174 1466535 972221 0 .cone false (0)) (InternalStep.mk 1420188 971901 0) $
    .split (unitState 5 173 1420188 1018248 0 .cone false (0)) (InternalStep.mk 1374658 1017784 0) $
    .split (unitState 5 172 1374658 1063314 0 .cone false (0)) (InternalStep.mk 1329818 1063176 0) $
    .split (unitState 5 171 1329818 1108016 0 .cone false (0)) (InternalStep.mk 1285749 1107847 0) $
    .split (unitState 5 170 1285749 1151916 0 .cone false (0)) (InternalStep.mk 1242394 1151908 0) $
    .split (unitState 5 169 1242394 1195263 0 .cone false (0)) (InternalStep.mk 1199900 1194797 0) $
    .split (unitState 5 168 1199900 1237291 0 .cone false (0)) (InternalStep.mk 1158066 1237132 0) $
    .split (unitState 5 167 1158066 1278966 0 .cone false (0)) (InternalStep.mk 1117063 1278400 0) $
    .split (unitState 5 166 1117063 1319403 0 .cone false (0)) (InternalStep.mk 1076676 1319251 0) $
    .split (unitState 5 165 1076676 1359638 0 .cone false (0)) (InternalStep.mk 1037058 1359258 0) $
    .split (unitState 5 164 1037058 1398876 0 .cone false (0)) (InternalStep.mk 998063 1398815 0) $
    .split (unitState 5 163 998063 1437810 0 .cone false (0)) (InternalStep.mk 959907 1437176 0) $
    .split (unitState 5 162 959907 1475332 0 .cone false (0)) (InternalStep.mk 922347 1475058 0) $
    .split (unitState 5 161 922347 1512618 0 .cone false (0)) (InternalStep.mk 885500 1512206 0) $
    .split (unitState 5 160 885500 1549053 0 .cone false (0)) (InternalStep.mk 849232 1549003 0) $
    .split (unitState 5 159 849232 1585271 0 .cone false (0)) (InternalStep.mk 813762 1584680 0) $
    .split (unitState 5 158 813762 1620150 0 .cone false (0)) (InternalStep.mk 778861 1619896 0) $
    .split (unitState 5 157 778861 1654797 0 .cone false (0)) (InternalStep.mk 744651 1654363 0) $
    .split (unitState 5 156 744651 1688573 0 .cone false (0)) (InternalStep.mk 710970 1688571 0) $
    .split (unitState 5 155 710970 1722252 0 .cone false (0)) (InternalStep.mk 678001 1721923 0) $
    .split (unitState 5 154 678001 1754892 0 .cone false (0)) (InternalStep.mk 645645 1754598 0) $
    .split (unitState 5 153 645645 1786954 0 .cone false (0)) (InternalStep.mk 613836 1786926 0) $
    .split (unitState 5 152 613836 1818735 0 .cone false (0)) (InternalStep.mk 582654 1818624 0) $
    .split (unitState 5 151 582654 1849806 0 .cone false (0)) (InternalStep.mk 552056 1849752 0) $
    .split (unitState 5 150 552056 1880350 0 .cone false (0)) (InternalStep.mk 522105 1880072 0) $
    .split (unitState 5 149 522105 1910023 0 .cone false (0)) (InternalStep.mk 492743 1909721 0) $
    .split (unitState 5 148 492743 1939083 0 .cone false (0)) (InternalStep.mk 463906 1938981 0) $
    .split (unitState 5 147 463906 1967818 0 .cone false (0)) (InternalStep.mk 435708 1967433 0) $
    .split (unitState 5 146 435708 1995631 0 .cone false (0)) (InternalStep.mk 407997 1995537 0) $
    .split (unitState 5 145 407997 2023248 0 .cone false (0)) (InternalStep.mk 380944 2022736 0) $
    .split (unitState 5 144 380944 2049789 0 .cone false (0)) (InternalStep.mk 354312 2049771 0) $
    .split (unitState 5 143 354312 2076403 0 .cone false (0)) (InternalStep.mk 328328 2075948 0) $
    .split (unitState 5 142 328328 2101932 0 .cone false (0)) (InternalStep.mk 302815 2101714 0) $
    .split (unitState 5 141 302815 2127227 0 .cone false (0)) (InternalStep.mk 277911 2126669 0) $
    .split (unitState 5 140 277911 2151573 0 .cone false (0)) (InternalStep.mk 253393 2151532 0) $
    .split (unitState 5 139 253393 2176050 0 .cone false (0)) (InternalStep.mk 229489 2175592 0) $
    .split (unitState 5 138 229489 2199496 0 .cone false (0)) (InternalStep.mk 206034 2199248 0) $
    .split (unitState 5 137 206034 2222703 0 .cone false (0)) (InternalStep.mk 183032 2222621 0) $
    .split (unitState 5 136 183032 2245623 0 .cone false (0)) (InternalStep.mk 160514 2245556 0) $
    .split (unitState 5 135 160514 2268074 0 .cone false (0)) (InternalStep.mk 138537 2267768 0) $
    .split (unitState 5 134 138537 2289745 0 .cone false (0)) (InternalStep.mk 116982 2289645 0) $
    .split (unitState 5 133 116982 2311200 0 .cone false (0)) (InternalStep.mk 95893 2311104 0) $
    .split (unitState 5 132 95893 2332193 0 .cone false (0)) (InternalStep.mk 75240 2332193 0) $
    .split (unitState 5 131 75240 2352846 0 .cone false (0)) (InternalStep.mk 55151 2352407 0) $
    .split (unitState 5 130 55151 2372496 0 .cone false (0)) (InternalStep.mk 35451 2372286 0) $
    .split (unitState 5 129 35451 2391986 0 .cone false (0)) (InternalStep.mk 16254 2391526 0) $
    .terminal (unitState 5 128 16254 2410723 0 .cone false (0)) (.paired 2400303 0 10420)
  right :=
    .split (unitState 192 4 60193 2382572 618 .tangent true (0)) (InternalStep.mk 1 242026 0) $
    .split (unitState 192 3 1 302218 618 .cone true (0)) (InternalStep.mk 1 6112 0) $
    .terminal (unitState 192 2 1 6112 0 .cone true (0)) .square

def root_192_2444620 : RootRecord where
  key := ⟨5, 192, 2444620⟩
  split := ⟨false, 2382573, 62047, unitBlocks 623, (251), 0⟩
  left :=
    .split (unitState 5 191 2382573 60178 623 .enhanced false (251)) (InternalStep.mk 2321605 59662 0) $
    .split (unitState 5 190 2321605 120630 623 .cone false (0)) (InternalStep.mk 2261988 120339 0) $
    .split (unitState 5 189 2261988 179956 0 .cone false (0)) (InternalStep.mk 2202795 179804 0) $
    .split (unitState 5 188 2202795 238997 0 .cone false (0)) (InternalStep.mk 2144516 238865 0) $
    .split (unitState 5 187 2144516 297144 0 .cone false (0)) (InternalStep.mk 2087294 296425 0) $
    .split (unitState 5 186 2087294 353647 0 .cone false (0)) (InternalStep.mk 2030841 353449 0) $
    .split (unitState 5 185 2030841 409902 0 .cone false (0)) (InternalStep.mk 1975282 409690 0) $
    .split (unitState 5 184 1975282 465249 0 .cone false (0)) (InternalStep.mk 1920592 465085 0) $
    .split (unitState 5 183 1920592 519775 0 .cone false (0)) (InternalStep.mk 1866783 519574 0) $
    .split (unitState 5 182 1866783 573383 0 .cone false (0)) (InternalStep.mk 1813812 573279 0) $
    .split (unitState 5 181 1813812 626250 0 .cone false (0)) (InternalStep.mk 1761673 626230 0) $
    .split (unitState 5 180 1761673 678369 0 .cone false (0)) (InternalStep.mk 1710396 678277 0) $
    .split (unitState 5 179 1710396 729554 0 .cone false (0)) (InternalStep.mk 1660046 729095 0) $
    .split (unitState 5 178 1660046 779445 0 .cone false (0)) (InternalStep.mk 1610455 779251 0) $
    .split (unitState 5 177 1610455 828842 0 .cone false (0)) (InternalStep.mk 1561671 828686 0) $
    .split (unitState 5 176 1561671 877470 0 .cone false (0)) (InternalStep.mk 1513688 877340 0) $
    .split (unitState 5 175 1513688 925323 0 .cone false (0)) (InternalStep.mk 1466535 925068 0) $
    .split (unitState 5 174 1466535 972221 0 .cone false (0)) (InternalStep.mk 1420188 971901 0) $
    .split (unitState 5 173 1420188 1018248 0 .cone false (0)) (InternalStep.mk 1374658 1017784 0) $
    .split (unitState 5 172 1374658 1063314 0 .cone false (0)) (InternalStep.mk 1329818 1063176 0) $
    .split (unitState 5 171 1329818 1108016 0 .cone false (0)) (InternalStep.mk 1285749 1107847 0) $
    .split (unitState 5 170 1285749 1151916 0 .cone false (0)) (InternalStep.mk 1242394 1151908 0) $
    .split (unitState 5 169 1242394 1195263 0 .cone false (0)) (InternalStep.mk 1199900 1194797 0) $
    .split (unitState 5 168 1199900 1237291 0 .cone false (0)) (InternalStep.mk 1158066 1237132 0) $
    .split (unitState 5 167 1158066 1278966 0 .cone false (0)) (InternalStep.mk 1117063 1278400 0) $
    .split (unitState 5 166 1117063 1319403 0 .cone false (0)) (InternalStep.mk 1076676 1319251 0) $
    .split (unitState 5 165 1076676 1359638 0 .cone false (0)) (InternalStep.mk 1037058 1359258 0) $
    .split (unitState 5 164 1037058 1398876 0 .cone false (0)) (InternalStep.mk 998063 1398815 0) $
    .split (unitState 5 163 998063 1437810 0 .cone false (0)) (InternalStep.mk 959907 1437176 0) $
    .split (unitState 5 162 959907 1475332 0 .cone false (0)) (InternalStep.mk 922347 1475058 0) $
    .split (unitState 5 161 922347 1512618 0 .cone false (0)) (InternalStep.mk 885500 1512206 0) $
    .split (unitState 5 160 885500 1549053 0 .cone false (0)) (InternalStep.mk 849232 1549003 0) $
    .split (unitState 5 159 849232 1585271 0 .cone false (0)) (InternalStep.mk 813762 1584680 0) $
    .split (unitState 5 158 813762 1620150 0 .cone false (0)) (InternalStep.mk 778861 1619896 0) $
    .split (unitState 5 157 778861 1654797 0 .cone false (0)) (InternalStep.mk 744651 1654363 0) $
    .split (unitState 5 156 744651 1688573 0 .cone false (0)) (InternalStep.mk 710970 1688571 0) $
    .split (unitState 5 155 710970 1722252 0 .cone false (0)) (InternalStep.mk 678001 1721923 0) $
    .split (unitState 5 154 678001 1754892 0 .cone false (0)) (InternalStep.mk 645645 1754598 0) $
    .split (unitState 5 153 645645 1786954 0 .cone false (0)) (InternalStep.mk 613836 1786926 0) $
    .split (unitState 5 152 613836 1818735 0 .cone false (0)) (InternalStep.mk 582654 1818624 0) $
    .split (unitState 5 151 582654 1849806 0 .cone false (0)) (InternalStep.mk 552056 1849752 0) $
    .split (unitState 5 150 552056 1880350 0 .cone false (0)) (InternalStep.mk 522105 1880072 0) $
    .split (unitState 5 149 522105 1910023 0 .cone false (0)) (InternalStep.mk 492743 1909721 0) $
    .split (unitState 5 148 492743 1939083 0 .cone false (0)) (InternalStep.mk 463906 1938981 0) $
    .split (unitState 5 147 463906 1967818 0 .cone false (0)) (InternalStep.mk 435708 1967433 0) $
    .split (unitState 5 146 435708 1995631 0 .cone false (0)) (InternalStep.mk 407997 1995537 0) $
    .split (unitState 5 145 407997 2023248 0 .cone false (0)) (InternalStep.mk 380944 2022736 0) $
    .split (unitState 5 144 380944 2049789 0 .cone false (0)) (InternalStep.mk 354312 2049771 0) $
    .split (unitState 5 143 354312 2076403 0 .cone false (0)) (InternalStep.mk 328328 2075948 0) $
    .split (unitState 5 142 328328 2101932 0 .cone false (0)) (InternalStep.mk 302815 2101714 0) $
    .split (unitState 5 141 302815 2127227 0 .cone false (0)) (InternalStep.mk 277911 2126669 0) $
    .split (unitState 5 140 277911 2151573 0 .cone false (0)) (InternalStep.mk 253393 2151532 0) $
    .split (unitState 5 139 253393 2176050 0 .cone false (0)) (InternalStep.mk 229489 2175592 0) $
    .split (unitState 5 138 229489 2199496 0 .cone false (0)) (InternalStep.mk 206034 2199248 0) $
    .split (unitState 5 137 206034 2222703 0 .cone false (0)) (InternalStep.mk 183032 2222621 0) $
    .split (unitState 5 136 183032 2245623 0 .cone false (0)) (InternalStep.mk 160514 2245556 0) $
    .split (unitState 5 135 160514 2268074 0 .cone false (0)) (InternalStep.mk 138537 2267768 0) $
    .split (unitState 5 134 138537 2289745 0 .cone false (0)) (InternalStep.mk 116982 2289645 0) $
    .split (unitState 5 133 116982 2311200 0 .cone false (0)) (InternalStep.mk 95893 2311104 0) $
    .split (unitState 5 132 95893 2332193 0 .cone false (0)) (InternalStep.mk 75240 2332193 0) $
    .split (unitState 5 131 75240 2352846 0 .cone false (0)) (InternalStep.mk 55151 2352407 0) $
    .split (unitState 5 130 55151 2372496 0 .cone false (0)) (InternalStep.mk 35451 2372286 0) $
    .split (unitState 5 129 35451 2391986 0 .cone false (0)) (InternalStep.mk 16254 2391526 0) $
    .terminal (unitState 5 128 16254 2410723 0 .cone false (0)) (.paired 2400303 0 10420)
  right :=
    .split (unitState 192 4 60178 2382573 623 .tangent true (0)) (InternalStep.mk 1 242026 0) $
    .split (unitState 192 3 1 302203 623 .cone true (0)) (InternalStep.mk 1 6112 0) $
    .terminal (unitState 192 2 1 6112 0 .cone true (0)) .square

def root_193_2494970 : RootRecord where
  key := ⟨5, 193, 2494970⟩
  split := ⟨false, 2431965, 63005, unitBlocks 525, (-714), 0⟩
  left :=
    .split (unitState 5 192 2431965 61430 525 .enhanced false (-714)) (InternalStep.mk 2369952 61303 0) $
    .split (unitState 5 191 2369952 123316 525 .cone false (0)) (InternalStep.mk 2309381 122792 0) $
    .split (unitState 5 190 2309381 183363 0 .cone false (0)) (InternalStep.mk 2249258 183215 0) $
    .split (unitState 5 189 2249258 243338 0 .cone false (0)) (InternalStep.mk 2190132 242918 0) $
    .split (unitState 5 188 2190132 302044 0 .cone false (0)) (InternalStep.mk 2131826 302018 0) $
    .split (unitState 5 187 2131826 360324 0 .cone false (0)) (InternalStep.mk 2074578 359707 0) $
    .split (unitState 5 186 2074578 416955 0 .cone false (0)) (InternalStep.mk 2018100 416855 0) $
    .split (unitState 5 185 2018100 473333 0 .cone false (0)) (InternalStep.mk 1962517 473215 0) $
    .split (unitState 5 184 1962517 528798 0 .cone false (0)) (InternalStep.mk 1907804 528724 0) $
    .split (unitState 5 183 1907804 583437 0 .cone false (0)) (InternalStep.mk 1853973 583322 0) $
    .split (unitState 5 182 1853973 637153 0 .cone false (0)) (InternalStep.mk 1800981 637131 0) $
    .split (unitState 5 181 1800981 690123 0 .cone false (0)) (InternalStep.mk 1749003 689461 0) $
    .split (unitState 5 180 1749003 741439 0 .cone false (0)) (InternalStep.mk 1697706 741425 0) $
    .split (unitState 5 179 1697706 792722 0 .cone false (0)) (InternalStep.mk 1647337 792337 0) $
    .split (unitState 5 178 1647337 842706 0 .cone false (0)) (InternalStep.mk 1597728 842582 0) $
    .split (unitState 5 177 1597728 892191 0 .cone false (0)) (InternalStep.mk 1548927 892101 0) $
    .split (unitState 5 176 1548927 940902 0 .cone false (0)) (InternalStep.mk 1500928 940834 0) $
    .split (unitState 5 175 1500928 988833 0 .cone false (0)) (InternalStep.mk 1453760 988636 0) $
    .split (unitState 5 174 1453760 1035804 0 .cone false (0)) (InternalStep.mk 1407399 1035538 0) $
    .split (unitState 5 173 1407399 1081899 0 .cone false (0)) (InternalStep.mk 1361856 1081485 0) $
    .split (unitState 5 172 1361856 1127028 0 .cone false (0)) (InternalStep.mk 1317004 1126936 0) $
    .split (unitState 5 171 1317004 1171788 0 .cone false (0)) (InternalStep.mk 1272924 1171661 0) $
    .split (unitState 5 170 1272924 1215741 0 .cone false (0)) (InternalStep.mk 1229644 1215433 0) $
    .split (unitState 5 169 1229644 1258713 0 .cone false (0)) (InternalStep.mk 1187056 1258619 0) $
    .split (unitState 5 168 1187056 1301207 0 .cone false (0)) (InternalStep.mk 1145214 1301078 0) $
    .split (unitState 5 167 1145214 1342920 0 .cone false (0)) (InternalStep.mk 1104204 1342380 0) $
    .split (unitState 5 166 1104204 1383390 0 .cone false (0)) (InternalStep.mk 1063811 1383260 0) $
    .split (unitState 5 165 1063811 1423653 0 .cone false (0)) (InternalStep.mk 1024188 1423291 0) $
    .split (unitState 5 164 1024188 1462914 0 .cone false (0)) (InternalStep.mk 985189 1462867 0) $
    .split (unitState 5 163 985189 1501866 0 .cone false (0)) (InternalStep.mk 947030 1501242 0) $
    .split (unitState 5 162 947030 1539401 0 .cone false (0)) (InternalStep.mk 909468 1539133 0) $
    .split (unitState 5 161 909468 1576695 0 .cone false (0)) (InternalStep.mk 872620 1576285 0) $
    .split (unitState 5 160 872620 1613133 0 .cone false (0)) (InternalStep.mk 836352 1613081 0) $
    .split (unitState 5 159 836352 1649349 0 .cone false (0)) (InternalStep.mk 800883 1648752 0) $
    .split (unitState 5 158 800883 1684221 0 .cone false (0)) (InternalStep.mk 765984 1683957 0) $
    .split (unitState 5 157 765984 1718856 0 .cone false (0)) (InternalStep.mk 731777 1718408 0) $
    .split (unitState 5 156 731777 1752615 0 .cone false (0)) (InternalStep.mk 698100 1752595 0) $
    .split (unitState 5 155 698100 1786272 0 .cone false (0)) (InternalStep.mk 665136 1785921 0) $
    .split (unitState 5 154 665136 1818885 0 .cone false (0)) (InternalStep.mk 632709 1818871 0) $
    .split (unitState 5 153 632709 1851298 0 .cone false (0)) (InternalStep.mk 600984 1850934 0) $
    .split (unitState 5 152 600984 1882659 0 .cone false (0)) (InternalStep.mk 569810 1882514 0) $
    .split (unitState 5 151 569810 1913688 0 .cone false (0)) (InternalStep.mk 539221 1913596 0) $
    .split (unitState 5 150 539221 1944185 0 .cone false (0)) (InternalStep.mk 509205 1944163 0) $
    .split (unitState 5 149 509205 1974179 0 .cone false (0)) (InternalStep.mk 479780 1974125 0) $
    .split (unitState 5 148 479780 2003550 0 .cone false (0)) (InternalStep.mk 450919 2003541 0) $
    .split (unitState 5 147 450919 2032402 0 .cone false (0)) (InternalStep.mk 422625 2032396 0) $
    .split (unitState 5 146 422625 2060690 0 .cone false (0)) (InternalStep.mk 394930 2060530 0) $
    .split (unitState 5 145 394930 2088225 0 .cone false (0)) (InternalStep.mk 367749 2088219 0) $
    .split (unitState 5 144 367749 2115400 0 .cone false (0)) (InternalStep.mk 341136 2115304 0) $
    .split (unitState 5 143 341136 2141917 0 .cone false (0)) (InternalStep.mk 315172 2141380 0) $
    .split (unitState 5 142 315172 2167344 0 .cone false (0)) (InternalStep.mk 289609 2167322 0) $
    .split (unitState 5 141 289609 2192885 0 .cone false (0)) (InternalStep.mk 264657 2192515 0) $
    .split (unitState 5 140 264657 2217467 0 .cone false (0)) (InternalStep.mk 240128 2217467 0) $
    .split (unitState 5 139 240128 2241996 0 .cone false (0)) (InternalStep.mk 216145 2241849 0) $
    .split (unitState 5 138 216145 2265832 0 .cone false (0)) (InternalStep.mk 192648 2265748 0) $
    .split (unitState 5 137 192648 2289245 0 .cone false (0)) (InternalStep.mk 169743 2288775 0) $
    .split (unitState 5 136 169743 2311680 0 .cone false (0)) (InternalStep.mk 147220 2311630 0) $
    .split (unitState 5 135 147220 2334153 0 .cone false (0)) (InternalStep.mk 125172 2334126 0) $
    .split (unitState 5 134 125172 2356174 0 .cone false (0)) (InternalStep.mk 103649 2355944 0) $
    .split (unitState 5 133 103649 2377467 0 .cone false (0)) (InternalStep.mk 82593 2377237 0) $
    .split (unitState 5 132 82593 2398293 0 .cone false (0)) (InternalStep.mk 61941 2398286 0) $
    .split (unitState 5 131 61941 2418938 0 .cone false (0)) (InternalStep.mk 41789 2418746 0) $
    .split (unitState 5 130 41789 2438898 0 .cone false (0)) (InternalStep.mk 22061 2438796 0) $
    .split (unitState 5 129 22061 2458524 0 .cone false (0)) (InternalStep.mk 2838 2458164 0) $
    .terminal (unitState 5 128 2838 2477387 0 .cone false (0)) (.paired 2413719 0 63668)
  right :=
    .split (unitState 193 4 61430 2431965 525 .tangent true (0)) (InternalStep.mk 0 245940 0) $
    .split (unitState 193 3 0 307370 525 .cone true (0)) (InternalStep.mk 0 6305 0) $
    .terminal (unitState 193 2 0 6305 0 .cone true (0)) .square

def root_193_2494971 : RootRecord where
  key := ⟨5, 193, 2494971⟩
  split := ⟨false, 2431966, 63005, unitBlocks 530, (252), 0⟩
  left :=
    .split (unitState 5 192 2431966 61415 530 .enhanced false (252)) (InternalStep.mk 2369952 61287 0) $
    .split (unitState 5 191 2369952 123301 530 .cone false (0)) (InternalStep.mk 2309381 122792 0) $
    .split (unitState 5 190 2309381 183363 0 .cone false (0)) (InternalStep.mk 2249258 183215 0) $
    .split (unitState 5 189 2249258 243338 0 .cone false (0)) (InternalStep.mk 2190132 242918 0) $
    .split (unitState 5 188 2190132 302044 0 .cone false (0)) (InternalStep.mk 2131826 302018 0) $
    .split (unitState 5 187 2131826 360324 0 .cone false (0)) (InternalStep.mk 2074578 359707 0) $
    .split (unitState 5 186 2074578 416955 0 .cone false (0)) (InternalStep.mk 2018100 416855 0) $
    .split (unitState 5 185 2018100 473333 0 .cone false (0)) (InternalStep.mk 1962517 473215 0) $
    .split (unitState 5 184 1962517 528798 0 .cone false (0)) (InternalStep.mk 1907804 528724 0) $
    .split (unitState 5 183 1907804 583437 0 .cone false (0)) (InternalStep.mk 1853973 583322 0) $
    .split (unitState 5 182 1853973 637153 0 .cone false (0)) (InternalStep.mk 1800981 637131 0) $
    .split (unitState 5 181 1800981 690123 0 .cone false (0)) (InternalStep.mk 1749003 689461 0) $
    .split (unitState 5 180 1749003 741439 0 .cone false (0)) (InternalStep.mk 1697706 741425 0) $
    .split (unitState 5 179 1697706 792722 0 .cone false (0)) (InternalStep.mk 1647337 792337 0) $
    .split (unitState 5 178 1647337 842706 0 .cone false (0)) (InternalStep.mk 1597728 842582 0) $
    .split (unitState 5 177 1597728 892191 0 .cone false (0)) (InternalStep.mk 1548927 892101 0) $
    .split (unitState 5 176 1548927 940902 0 .cone false (0)) (InternalStep.mk 1500928 940834 0) $
    .split (unitState 5 175 1500928 988833 0 .cone false (0)) (InternalStep.mk 1453760 988636 0) $
    .split (unitState 5 174 1453760 1035804 0 .cone false (0)) (InternalStep.mk 1407399 1035538 0) $
    .split (unitState 5 173 1407399 1081899 0 .cone false (0)) (InternalStep.mk 1361856 1081485 0) $
    .split (unitState 5 172 1361856 1127028 0 .cone false (0)) (InternalStep.mk 1317004 1126936 0) $
    .split (unitState 5 171 1317004 1171788 0 .cone false (0)) (InternalStep.mk 1272924 1171661 0) $
    .split (unitState 5 170 1272924 1215741 0 .cone false (0)) (InternalStep.mk 1229644 1215433 0) $
    .split (unitState 5 169 1229644 1258713 0 .cone false (0)) (InternalStep.mk 1187056 1258619 0) $
    .split (unitState 5 168 1187056 1301207 0 .cone false (0)) (InternalStep.mk 1145214 1301078 0) $
    .split (unitState 5 167 1145214 1342920 0 .cone false (0)) (InternalStep.mk 1104204 1342380 0) $
    .split (unitState 5 166 1104204 1383390 0 .cone false (0)) (InternalStep.mk 1063811 1383260 0) $
    .split (unitState 5 165 1063811 1423653 0 .cone false (0)) (InternalStep.mk 1024188 1423291 0) $
    .split (unitState 5 164 1024188 1462914 0 .cone false (0)) (InternalStep.mk 985189 1462867 0) $
    .split (unitState 5 163 985189 1501866 0 .cone false (0)) (InternalStep.mk 947030 1501242 0) $
    .split (unitState 5 162 947030 1539401 0 .cone false (0)) (InternalStep.mk 909468 1539133 0) $
    .split (unitState 5 161 909468 1576695 0 .cone false (0)) (InternalStep.mk 872620 1576285 0) $
    .split (unitState 5 160 872620 1613133 0 .cone false (0)) (InternalStep.mk 836352 1613081 0) $
    .split (unitState 5 159 836352 1649349 0 .cone false (0)) (InternalStep.mk 800883 1648752 0) $
    .split (unitState 5 158 800883 1684221 0 .cone false (0)) (InternalStep.mk 765984 1683957 0) $
    .split (unitState 5 157 765984 1718856 0 .cone false (0)) (InternalStep.mk 731777 1718408 0) $
    .split (unitState 5 156 731777 1752615 0 .cone false (0)) (InternalStep.mk 698100 1752595 0) $
    .split (unitState 5 155 698100 1786272 0 .cone false (0)) (InternalStep.mk 665136 1785921 0) $
    .split (unitState 5 154 665136 1818885 0 .cone false (0)) (InternalStep.mk 632709 1818871 0) $
    .split (unitState 5 153 632709 1851298 0 .cone false (0)) (InternalStep.mk 600984 1850934 0) $
    .split (unitState 5 152 600984 1882659 0 .cone false (0)) (InternalStep.mk 569810 1882514 0) $
    .split (unitState 5 151 569810 1913688 0 .cone false (0)) (InternalStep.mk 539221 1913596 0) $
    .split (unitState 5 150 539221 1944185 0 .cone false (0)) (InternalStep.mk 509205 1944163 0) $
    .split (unitState 5 149 509205 1974179 0 .cone false (0)) (InternalStep.mk 479780 1974125 0) $
    .split (unitState 5 148 479780 2003550 0 .cone false (0)) (InternalStep.mk 450919 2003541 0) $
    .split (unitState 5 147 450919 2032402 0 .cone false (0)) (InternalStep.mk 422625 2032396 0) $
    .split (unitState 5 146 422625 2060690 0 .cone false (0)) (InternalStep.mk 394930 2060530 0) $
    .split (unitState 5 145 394930 2088225 0 .cone false (0)) (InternalStep.mk 367749 2088219 0) $
    .split (unitState 5 144 367749 2115400 0 .cone false (0)) (InternalStep.mk 341136 2115304 0) $
    .split (unitState 5 143 341136 2141917 0 .cone false (0)) (InternalStep.mk 315172 2141380 0) $
    .split (unitState 5 142 315172 2167344 0 .cone false (0)) (InternalStep.mk 289609 2167322 0) $
    .split (unitState 5 141 289609 2192885 0 .cone false (0)) (InternalStep.mk 264657 2192515 0) $
    .split (unitState 5 140 264657 2217467 0 .cone false (0)) (InternalStep.mk 240128 2217467 0) $
    .split (unitState 5 139 240128 2241996 0 .cone false (0)) (InternalStep.mk 216145 2241849 0) $
    .split (unitState 5 138 216145 2265832 0 .cone false (0)) (InternalStep.mk 192648 2265748 0) $
    .split (unitState 5 137 192648 2289245 0 .cone false (0)) (InternalStep.mk 169743 2288775 0) $
    .split (unitState 5 136 169743 2311680 0 .cone false (0)) (InternalStep.mk 147220 2311630 0) $
    .split (unitState 5 135 147220 2334153 0 .cone false (0)) (InternalStep.mk 125172 2334126 0) $
    .split (unitState 5 134 125172 2356174 0 .cone false (0)) (InternalStep.mk 103649 2355944 0) $
    .split (unitState 5 133 103649 2377467 0 .cone false (0)) (InternalStep.mk 82593 2377237 0) $
    .split (unitState 5 132 82593 2398293 0 .cone false (0)) (InternalStep.mk 61941 2398286 0) $
    .split (unitState 5 131 61941 2418938 0 .cone false (0)) (InternalStep.mk 41789 2418746 0) $
    .split (unitState 5 130 41789 2438898 0 .cone false (0)) (InternalStep.mk 22061 2438796 0) $
    .split (unitState 5 129 22061 2458524 0 .cone false (0)) (InternalStep.mk 2838 2458164 0) $
    .terminal (unitState 5 128 2838 2477387 0 .cone false (0)) (.paired 2413719 0 63668)
  right :=
    .split (unitState 193 4 61415 2431966 530 .tangent true (0)) (InternalStep.mk 0 245940 0) $
    .split (unitState 193 3 0 307355 530 .cone true (0)) (InternalStep.mk 0 6305 0) $
    .terminal (unitState 193 2 0 6305 0 .cone true (0)) .square

def root_194_2546095 : RootRecord where
  key := ⟨5, 194, 2546095⟩
  split := ⟨false, 2482122, 63973, unitBlocks 576, (-544), 0⟩
  left :=
    .split (unitState 5 193 2482122 62245 576 .enhanced false (-544)) (InternalStep.mk 2419255 61703 0) $
    .split (unitState 5 192 2419255 124570 576 .cone false (0)) (InternalStep.mk 2357664 124484 0) $
    .split (unitState 5 191 2357664 186075 0 .cone false (0)) (InternalStep.mk 2296584 186000 0) $
    .split (unitState 5 190 2296584 247080 0 .cone false (0)) (InternalStep.mk 2236433 247042 0) $
    .split (unitState 5 189 2236433 307193 0 .cone false (0)) (InternalStep.mk 2177280 306879 0) $
    .split (unitState 5 188 2177280 366032 0 .cone false (0)) (InternalStep.mk 2118995 365921 0) $
    .split (unitState 5 187 2118995 424206 0 .cone false (0)) (InternalStep.mk 2061675 423874 0) $
    .split (unitState 5 186 2061675 481194 0 .cone false (0)) (InternalStep.mk 2005173 481188 0) $
    .split (unitState 5 185 2005173 537690 0 .cone false (0)) (InternalStep.mk 1949567 537662 0) $
    .split (unitState 5 184 1949567 593268 0 .cone false (0)) (InternalStep.mk 1894878 593097 0) $
    .split (unitState 5 183 1894878 647786 0 .cone false (0)) (InternalStep.mk 1841163 647208 0) $
    .split (unitState 5 182 1841163 700923 0 .cone false (0)) (InternalStep.mk 1788241 700621 0) $
    .split (unitState 5 181 1788241 753543 0 .cone false (0)) (InternalStep.mk 1736152 753321 0) $
    .split (unitState 5 180 1736152 805410 0 .cone false (0)) (InternalStep.mk 1684881 805291 0) $
    .split (unitState 5 179 1684881 856562 0 .cone false (0)) (InternalStep.mk 1634449 856426 0) $
    .split (unitState 5 178 1634449 906858 0 .cone false (0)) (InternalStep.mk 1584823 906800 0) $
    .split (unitState 5 177 1584823 956426 0 .cone false (0)) (InternalStep.mk 1536006 956398 0) $
    .split (unitState 5 176 1536006 1005215 0 .cone false (0)) (InternalStep.mk 1487992 1005205 0) $
    .split (unitState 5 175 1487992 1053219 0 .cone false (0)) (InternalStep.mk 1440810 1053076 0) $
    .split (unitState 5 174 1440810 1100258 0 .cone false (0)) (InternalStep.mk 1394436 1100042 0) $
    .split (unitState 5 173 1394436 1146416 0 .cone false (0)) (InternalStep.mk 1348881 1146048 0) $
    .split (unitState 5 172 1348881 1191603 0 .cone false (0)) (InternalStep.mk 1304018 1191553 0) $
    .split (unitState 5 171 1304018 1236416 0 .cone false (0)) (InternalStep.mk 1259928 1236327 0) $
    .split (unitState 5 170 1259928 1280417 0 .cone false (0)) (InternalStep.mk 1216639 1280143 0) $
    .split (unitState 5 169 1216639 1323432 0 .cone false (0)) (InternalStep.mk 1174043 1323368 0) $
    .split (unitState 5 168 1174043 1365964 0 .cone false (0)) (InternalStep.mk 1132194 1365861 0) $
    .split (unitState 5 167 1132194 1407710 0 .cone false (0)) (InternalStep.mk 1091178 1407192 0) $
    .split (unitState 5 166 1091178 1448208 0 .cone false (0)) (InternalStep.mk 1050780 1448096 0) $
    .split (unitState 5 165 1050780 1488494 0 .cone false (0)) (InternalStep.mk 1011153 1488146 0) $
    .split (unitState 5 164 1011153 1527773 0 .cone false (0)) (InternalStep.mk 972151 1527736 0) $
    .split (unitState 5 163 972151 1566738 0 .cone false (0)) (InternalStep.mk 933990 1566120 0) $
    .split (unitState 5 162 933990 1604281 0 .cone false (0)) (InternalStep.mk 896427 1604015 0) $
    .split (unitState 5 161 896427 1641578 0 .cone false (0)) (InternalStep.mk 859579 1641166 0) $
    .split (unitState 5 160 859579 1678014 0 .cone false (0)) (InternalStep.mk 823312 1677956 0) $
    .split (unitState 5 159 823312 1714223 0 .cone false (0)) (InternalStep.mk 787845 1713616 0) $
    .split (unitState 5 158 787845 1749083 0 .cone false (0)) (InternalStep.mk 752949 1748805 0) $
    .split (unitState 5 157 752949 1783701 0 .cone false (0)) (InternalStep.mk 718746 1783235 0) $
    .split (unitState 5 156 718746 1817438 0 .cone false (0)) (InternalStep.mk 685074 1817396 0) $
    .split (unitState 5 155 685074 1851068 0 .cone false (0)) (InternalStep.mk 652116 1850691 0) $
    .split (unitState 5 154 652116 1883649 0 .cone false (0)) (InternalStep.mk 619696 1883605 0) $
    .split (unitState 5 153 619696 1916025 0 .cone false (0)) (InternalStep.mk 587979 1915627 0) $
    .split (unitState 5 152 587979 1947344 0 .cone false (0)) (InternalStep.mk 556776 1947312 0) $
    .split (unitState 5 151 556776 1978515 0 .cone false (0)) (InternalStep.mk 526235 1978230 0) $
    .split (unitState 5 150 526235 2008771 0 .cone false (0)) (InternalStep.mk 496230 2008703 0) $
    .split (unitState 5 149 496230 2038708 0 .cone false (0)) (InternalStep.mk 466817 2038604 0) $
    .split (unitState 5 148 466817 2068017 0 .cone false (0)) (InternalStep.mk 437969 2067954 0) $
    .split (unitState 5 147 437969 2096802 0 .cone false (0)) (InternalStep.mk 409689 2096738 0) $
    .split (unitState 5 146 409689 2125018 0 .cone false (0)) (InternalStep.mk 382009 2124796 0) $
    .split (unitState 5 145 382009 2152476 0 .cone false (0)) (InternalStep.mk 354844 2152404 0) $
    .split (unitState 5 144 354844 2179569 0 .cone false (0)) (InternalStep.mk 328212 2179546 0) $
    .split (unitState 5 143 328212 2206178 0 .cone false (0)) (InternalStep.mk 302159 2205992 0) $
    .split (unitState 5 142 302159 2232045 0 .cone false (0)) (InternalStep.mk 276616 2231941 0) $
    .split (unitState 5 141 276616 2257484 0 .cone false (0)) (InternalStep.mk 251685 2257028 0) $
    .split (unitState 5 140 251685 2281959 0 .cone false (0)) (InternalStep.mk 227178 2281869 0) $
    .split (unitState 5 139 227178 2306376 0 .cone false (0)) (InternalStep.mk 203218 2306135 0) $
    .split (unitState 5 138 203218 2330095 0 .cone false (0)) (InternalStep.mk 179745 2329913 0) $
    .split (unitState 5 137 179745 2353386 0 .cone false (0)) (InternalStep.mk 156728 2353358 0) $
    .split (unitState 5 136 156728 2376375 0 .cone false (0)) (InternalStep.mk 134198 2376350 0) $
    .split (unitState 5 135 134198 2398880 0 .cone false (0)) (InternalStep.mk 112212 2398604 0) $
    .split (unitState 5 134 112212 2420590 0 .cone false (0)) (InternalStep.mk 90651 2420508 0) $
    .split (unitState 5 133 90651 2442069 0 .cone false (0)) (InternalStep.mk 69559 2441979 0) $
    .split (unitState 5 132 69559 2463071 0 .cone false (0)) (InternalStep.mk 48906 2463065 0) $
    .split (unitState 5 131 48906 2483718 0 .cone false (0)) (InternalStep.mk 28820 2483261 0) $
    .split (unitState 5 130 28820 2503347 0 .cone false (0)) (InternalStep.mk 9126 2503107 0) $
    .terminal (unitState 5 129 9126 2522801 0 .cone false (0)) (.paired 2482363 0 40438)
  right :=
    .split (unitState 194 4 62245 2482122 576 .tangent true (0)) (InternalStep.mk 2 249460 0) $
    .split (unitState 194 3 2 311703 576 .cone true (0)) (InternalStep.mk 0 6368 0) $
    .terminal (unitState 194 2 0 6370 0 .cone true (0)) .square

def root_194_2546096 : RootRecord where
  key := ⟨5, 194, 2546096⟩
  split := ⟨false, 2482123, 63973, unitBlocks 581, (427), 0⟩
  left :=
    .split (unitState 5 193 2482123 62230 581 .enhanced false (427)) (InternalStep.mk 2419255 61687 0) $
    .split (unitState 5 192 2419255 124555 581 .cone false (0)) (InternalStep.mk 2357664 124484 0) $
    .split (unitState 5 191 2357664 186075 0 .cone false (0)) (InternalStep.mk 2296584 186000 0) $
    .split (unitState 5 190 2296584 247080 0 .cone false (0)) (InternalStep.mk 2236433 247042 0) $
    .split (unitState 5 189 2236433 307193 0 .cone false (0)) (InternalStep.mk 2177280 306879 0) $
    .split (unitState 5 188 2177280 366032 0 .cone false (0)) (InternalStep.mk 2118995 365921 0) $
    .split (unitState 5 187 2118995 424206 0 .cone false (0)) (InternalStep.mk 2061675 423874 0) $
    .split (unitState 5 186 2061675 481194 0 .cone false (0)) (InternalStep.mk 2005173 481188 0) $
    .split (unitState 5 185 2005173 537690 0 .cone false (0)) (InternalStep.mk 1949567 537662 0) $
    .split (unitState 5 184 1949567 593268 0 .cone false (0)) (InternalStep.mk 1894878 593097 0) $
    .split (unitState 5 183 1894878 647786 0 .cone false (0)) (InternalStep.mk 1841163 647208 0) $
    .split (unitState 5 182 1841163 700923 0 .cone false (0)) (InternalStep.mk 1788241 700621 0) $
    .split (unitState 5 181 1788241 753543 0 .cone false (0)) (InternalStep.mk 1736152 753321 0) $
    .split (unitState 5 180 1736152 805410 0 .cone false (0)) (InternalStep.mk 1684881 805291 0) $
    .split (unitState 5 179 1684881 856562 0 .cone false (0)) (InternalStep.mk 1634449 856426 0) $
    .split (unitState 5 178 1634449 906858 0 .cone false (0)) (InternalStep.mk 1584823 906800 0) $
    .split (unitState 5 177 1584823 956426 0 .cone false (0)) (InternalStep.mk 1536006 956398 0) $
    .split (unitState 5 176 1536006 1005215 0 .cone false (0)) (InternalStep.mk 1487992 1005205 0) $
    .split (unitState 5 175 1487992 1053219 0 .cone false (0)) (InternalStep.mk 1440810 1053076 0) $
    .split (unitState 5 174 1440810 1100258 0 .cone false (0)) (InternalStep.mk 1394436 1100042 0) $
    .split (unitState 5 173 1394436 1146416 0 .cone false (0)) (InternalStep.mk 1348881 1146048 0) $
    .split (unitState 5 172 1348881 1191603 0 .cone false (0)) (InternalStep.mk 1304018 1191553 0) $
    .split (unitState 5 171 1304018 1236416 0 .cone false (0)) (InternalStep.mk 1259928 1236327 0) $
    .split (unitState 5 170 1259928 1280417 0 .cone false (0)) (InternalStep.mk 1216639 1280143 0) $
    .split (unitState 5 169 1216639 1323432 0 .cone false (0)) (InternalStep.mk 1174043 1323368 0) $
    .split (unitState 5 168 1174043 1365964 0 .cone false (0)) (InternalStep.mk 1132194 1365861 0) $
    .split (unitState 5 167 1132194 1407710 0 .cone false (0)) (InternalStep.mk 1091178 1407192 0) $
    .split (unitState 5 166 1091178 1448208 0 .cone false (0)) (InternalStep.mk 1050780 1448096 0) $
    .split (unitState 5 165 1050780 1488494 0 .cone false (0)) (InternalStep.mk 1011153 1488146 0) $
    .split (unitState 5 164 1011153 1527773 0 .cone false (0)) (InternalStep.mk 972151 1527736 0) $
    .split (unitState 5 163 972151 1566738 0 .cone false (0)) (InternalStep.mk 933990 1566120 0) $
    .split (unitState 5 162 933990 1604281 0 .cone false (0)) (InternalStep.mk 896427 1604015 0) $
    .split (unitState 5 161 896427 1641578 0 .cone false (0)) (InternalStep.mk 859579 1641166 0) $
    .split (unitState 5 160 859579 1678014 0 .cone false (0)) (InternalStep.mk 823312 1677956 0) $
    .split (unitState 5 159 823312 1714223 0 .cone false (0)) (InternalStep.mk 787845 1713616 0) $
    .split (unitState 5 158 787845 1749083 0 .cone false (0)) (InternalStep.mk 752949 1748805 0) $
    .split (unitState 5 157 752949 1783701 0 .cone false (0)) (InternalStep.mk 718746 1783235 0) $
    .split (unitState 5 156 718746 1817438 0 .cone false (0)) (InternalStep.mk 685074 1817396 0) $
    .split (unitState 5 155 685074 1851068 0 .cone false (0)) (InternalStep.mk 652116 1850691 0) $
    .split (unitState 5 154 652116 1883649 0 .cone false (0)) (InternalStep.mk 619696 1883605 0) $
    .split (unitState 5 153 619696 1916025 0 .cone false (0)) (InternalStep.mk 587979 1915627 0) $
    .split (unitState 5 152 587979 1947344 0 .cone false (0)) (InternalStep.mk 556776 1947312 0) $
    .split (unitState 5 151 556776 1978515 0 .cone false (0)) (InternalStep.mk 526235 1978230 0) $
    .split (unitState 5 150 526235 2008771 0 .cone false (0)) (InternalStep.mk 496230 2008703 0) $
    .split (unitState 5 149 496230 2038708 0 .cone false (0)) (InternalStep.mk 466817 2038604 0) $
    .split (unitState 5 148 466817 2068017 0 .cone false (0)) (InternalStep.mk 437969 2067954 0) $
    .split (unitState 5 147 437969 2096802 0 .cone false (0)) (InternalStep.mk 409689 2096738 0) $
    .split (unitState 5 146 409689 2125018 0 .cone false (0)) (InternalStep.mk 382009 2124796 0) $
    .split (unitState 5 145 382009 2152476 0 .cone false (0)) (InternalStep.mk 354844 2152404 0) $
    .split (unitState 5 144 354844 2179569 0 .cone false (0)) (InternalStep.mk 328212 2179546 0) $
    .split (unitState 5 143 328212 2206178 0 .cone false (0)) (InternalStep.mk 302159 2205992 0) $
    .split (unitState 5 142 302159 2232045 0 .cone false (0)) (InternalStep.mk 276616 2231941 0) $
    .split (unitState 5 141 276616 2257484 0 .cone false (0)) (InternalStep.mk 251685 2257028 0) $
    .split (unitState 5 140 251685 2281959 0 .cone false (0)) (InternalStep.mk 227178 2281869 0) $
    .split (unitState 5 139 227178 2306376 0 .cone false (0)) (InternalStep.mk 203218 2306135 0) $
    .split (unitState 5 138 203218 2330095 0 .cone false (0)) (InternalStep.mk 179745 2329913 0) $
    .split (unitState 5 137 179745 2353386 0 .cone false (0)) (InternalStep.mk 156728 2353358 0) $
    .split (unitState 5 136 156728 2376375 0 .cone false (0)) (InternalStep.mk 134198 2376350 0) $
    .split (unitState 5 135 134198 2398880 0 .cone false (0)) (InternalStep.mk 112212 2398604 0) $
    .split (unitState 5 134 112212 2420590 0 .cone false (0)) (InternalStep.mk 90651 2420508 0) $
    .split (unitState 5 133 90651 2442069 0 .cone false (0)) (InternalStep.mk 69559 2441979 0) $
    .split (unitState 5 132 69559 2463071 0 .cone false (0)) (InternalStep.mk 48906 2463065 0) $
    .split (unitState 5 131 48906 2483718 0 .cone false (0)) (InternalStep.mk 28820 2483261 0) $
    .split (unitState 5 130 28820 2503347 0 .cone false (0)) (InternalStep.mk 9126 2503107 0) $
    .terminal (unitState 5 129 9126 2522801 0 .cone false (0)) (.paired 2482363 0 40438)
  right :=
    .split (unitState 194 4 62230 2482123 581 .tangent true (0)) (InternalStep.mk 2 249460 0) $
    .split (unitState 194 3 2 311688 581 .cone true (0)) (InternalStep.mk 0 6368 0) $
    .terminal (unitState 194 2 0 6370 0 .cone true (0)) .square

def root_195_2598002 : RootRecord where
  key := ⟨5, 195, 2598002⟩
  split := ⟨false, 2533051, 64951, unitBlocks 735, (-88), 0⟩
  left :=
    .split (unitState 5 194 2533051 62746 735 .enhanced false (-88)) (InternalStep.mk 2469135 62525 0) $
    .split (unitState 5 193 2469135 126441 735 .cone false (0)) (InternalStep.mk 2406710 126338 0) $
    .split (unitState 5 192 2406710 188763 0 .cone false (0)) (InternalStep.mk 2344704 188599 0) $
    .split (unitState 5 191 2344704 250605 0 .cone false (0)) (InternalStep.mk 2283787 249880 0) $
    .split (unitState 5 190 2283787 310797 0 .cone false (0)) (InternalStep.mk 2223703 310491 0) $
    .split (unitState 5 189 2223703 370575 0 .cone false (0)) (InternalStep.mk 2164617 369993 0) $
    .split (unitState 5 188 2164617 429079 0 .cone false (0)) (InternalStep.mk 2106305 429074 0) $
    .split (unitState 5 187 2106305 487386 0 .cone false (0)) (InternalStep.mk 2048959 487156 0) $
    .split (unitState 5 186 2048959 544502 0 .cone false (0)) (InternalStep.mk 1992525 544224 0) $
    .split (unitState 5 185 1992525 600658 0 .cone false (0)) (InternalStep.mk 1936987 600358 0) $
    .split (unitState 5 184 1936987 655896 0 .cone false (0)) (InternalStep.mk 1882274 655819 0) $
    .split (unitState 5 183 1882274 710532 0 .cone false (0)) (InternalStep.mk 1828536 710044 0) $
    .split (unitState 5 182 1828536 763782 0 .cone false (0)) (InternalStep.mk 1775592 763566 0) $
    .split (unitState 5 181 1775592 816510 0 .cone false (0)) (InternalStep.mk 1723482 816370 0) $
    .split (unitState 5 180 1723482 868480 0 .cone false (0)) (InternalStep.mk 1672191 868439 0) $
    .split (unitState 5 179 1672191 919730 0 .cone false (0)) (InternalStep.mk 1621740 919668 0) $
    .split (unitState 5 178 1621740 970119 0 .cone false (0)) (InternalStep.mk 1572185 969777 0) $
    .split (unitState 5 177 1572185 1019332 0 .cone false (0)) (InternalStep.mk 1523439 1019020 0) $
    .split (unitState 5 176 1523439 1067766 0 .cone false (0)) (InternalStep.mk 1475452 1067647 0) $
    .split (unitState 5 175 1475452 1115634 0 .cone false (0)) (InternalStep.mk 1428385 1115032 0) $
    .split (unitState 5 174 1428385 1162099 0 .cone false (0)) (InternalStep.mk 1381995 1161945 0) $
    .split (unitState 5 173 1381995 1208335 0 .cone false (0)) (InternalStep.mk 1336425 1208025 0) $
    .split (unitState 5 172 1336425 1253595 0 .cone false (0)) (InternalStep.mk 1291591 1253428 0) $
    .split (unitState 5 171 1291591 1298262 0 .cone false (0)) (InternalStep.mk 1247616 1297714 0) $
    .split (unitState 5 170 1247616 1341689 0 .cone false (0)) (InternalStep.mk 1204314 1341465 0) $
    .split (unitState 5 169 1204314 1384767 0 .cone false (0)) (InternalStep.mk 1161706 1384749 0) $
    .split (unitState 5 168 1161706 1427357 0 .cone false (0)) (InternalStep.mk 1119846 1427296 0) $
    .split (unitState 5 167 1119846 1469156 0 .cone false (0)) (InternalStep.mk 1078820 1468676 0) $
    .split (unitState 5 166 1078820 1509702 0 .cone false (0)) (InternalStep.mk 1038413 1509624 0) $
    .split (unitState 5 165 1038413 1550031 0 .cone false (0)) (InternalStep.mk 998778 1549713 0) $
    .split (unitState 5 164 998778 1589348 0 .cone false (0)) (InternalStep.mk 959769 1589337 0) $
    .split (unitState 5 163 959769 1628346 0 .cone false (0)) (InternalStep.mk 921602 1627750 0) $
    .split (unitState 5 162 921602 1665917 0 .cone false (0)) (InternalStep.mk 884034 1665669 0) $
    .split (unitState 5 161 884034 1703237 0 .cone false (0)) (InternalStep.mk 847182 1702839 0) $
    .split (unitState 5 160 847182 1739691 0 .cone false (0)) (InternalStep.mk 810912 1739643 0) $
    .split (unitState 5 159 810912 1775913 0 .cone false (0)) (InternalStep.mk 775443 1775312 0) $
    .split (unitState 5 158 775443 1810781 0 .cone false (0)) (InternalStep.mk 740546 1810505 0) $
    .split (unitState 5 157 740546 1845402 0 .cone false (0)) (InternalStep.mk 706343 1844934 0) $
    .split (unitState 5 156 706343 1879137 0 .cone false (0)) (InternalStep.mk 672672 1879089 0) $
    .split (unitState 5 155 672672 1912760 0 .cone false (0)) (InternalStep.mk 639716 1912373 0) $
    .split (unitState 5 154 639716 1945329 0 .cone false (0)) (InternalStep.mk 607299 1945271 0) $
    .split (unitState 5 153 607299 1977688 0 .cone false (0)) (InternalStep.mk 575586 1977272 0) $
    .split (unitState 5 152 575586 2008985 0 .cone false (0)) (InternalStep.mk 544388 2008931 0) $
    .split (unitState 5 151 544388 2040129 0 .cone false (0)) (InternalStep.mk 513853 2039818 0) $
    .split (unitState 5 150 513853 2070353 0 .cone false (0)) (InternalStep.mk 483855 2070255 0) $
    .split (unitState 5 149 483855 2100253 0 .cone false (0)) (InternalStep.mk 454450 2100115 0) $
    .split (unitState 5 148 454450 2129520 0 .cone false (0)) (InternalStep.mk 425611 2129419 0) $
    .split (unitState 5 147 425611 2158258 0 .cone false (0)) (InternalStep.mk 397341 2158152 0) $
    .split (unitState 5 146 397341 2186422 0 .cone false (0)) (InternalStep.mk 369672 2186154 0) $
    .split (unitState 5 145 369672 2213823 0 .cone false (0)) (InternalStep.mk 342519 2213701 0) $
    .split (unitState 5 144 342519 2240854 0 .cone false (0)) (InternalStep.mk 315900 2240777 0) $
    .split (unitState 5 143 315900 2267396 0 .cone false (0)) (InternalStep.mk 289861 2267152 0) $
    .split (unitState 5 142 289861 2293191 0 .cone false (0)) (InternalStep.mk 264333 2293025 0) $
    .split (unitState 5 141 264333 2318553 0 .cone false (0)) (InternalStep.mk 239418 2318031 0) $
    .split (unitState 5 140 239418 2342946 0 .cone false (0)) (InternalStep.mk 214893 2342925 0) $
    .split (unitState 5 139 214893 2367450 0 .cone false (0)) (InternalStep.mk 190986 2366996 0) $
    .split (unitState 5 138 190986 2390903 0 .cone false (0)) (InternalStep.mk 167532 2390643 0) $
    .split (unitState 5 137 167532 2414097 0 .cone false (0)) (InternalStep.mk 144535 2413987 0) $
    .split (unitState 5 136 144535 2436984 0 .cone false (0)) (InternalStep.mk 122026 2436873 0) $
    .split (unitState 5 135 122026 2459382 0 .cone false (0)) (InternalStep.mk 100062 2459016 0) $
    .split (unitState 5 134 100062 2480980 0 .cone false (0)) (InternalStep.mk 78524 2480804 0) $
    .split (unitState 5 133 78524 2502342 0 .cone false (0)) (InternalStep.mk 57456 2502154 0) $
    .split (unitState 5 132 57456 2523222 0 .cone false (0)) (InternalStep.mk 36828 2523114 0) $
    .split (unitState 5 131 36828 2543742 0 .cone false (0)) (InternalStep.mk 16637 2543699 0) $
    .terminal (unitState 5 130 16637 2563890 0 .cone false (0)) (.paired 2551513 26 12325)
  right :=
    .split (unitState 195 4 62746 2533051 735 .tangent true (0)) (InternalStep.mk 2 253307 0) $
    .split (unitState 195 3 2 316051 735 .cone true (0)) (InternalStep.mk 1 6304 0) $
    .terminal (unitState 195 2 1 6305 0 .cone true (0)) .square

def records29 : List RootRecord := [root_191_2395035, root_192_2444619, root_192_2444620, root_193_2494970, root_193_2494971, root_194_2546095, root_194_2546096, root_195_2598002]

set_option maxHeartbeats 6000000 in
private theorem records29_checked_impl : records29.all RootRecord.degreeFiveChecked = true := by decide +kernel

theorem records29_checked : records29.all RootRecord.degreeFiveChecked = true := records29_checked_impl

end
end BDD.GeneralDegree.DegreeFive.Bridge
