module

public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Support

import all Mathlib.Data.List.Sort

namespace BDD.GeneralDegree.DegreeFive.Bridge

@[expose] public section
open UnitTransfer

set_option maxRecDepth 8192

def root_179_1856959 : RootRecord where
  key := ⟨5, 179, 1856959⟩
  split := ⟨false, 1806498, 50461, unitBlocks 132, (728), 0⟩
  left :=
    .split (unitState 5 178 1806498 50065 132 .enhanced false (728)) (InternalStep.mk 1756949 49719 0) $
    .split (unitState 5 177 1756949 99268 132 .cone false (0)) (InternalStep.mk 1708404 98576 0) $
    .split (unitState 5 176 1708404 147121 0 .cone false (0)) (InternalStep.mk 1660428 146982 0) $
    .split (unitState 5 175 1660428 194958 0 .cone false (0)) (InternalStep.mk 1613360 194384 0) $
    .split (unitState 5 174 1613360 241452 0 .cone false (0)) (InternalStep.mk 1566957 241374 0) $
    .split (unitState 5 173 1566957 287777 0 .cone false (0)) (InternalStep.mk 1521362 287591 0) $
    .split (unitState 5 172 1521362 333186 0 .cone false (0)) (InternalStep.mk 1476534 333020 0) $
    .split (unitState 5 171 1476534 377848 0 .cone false (0)) (InternalStep.mk 1432467 377691 0) $
    .split (unitState 5 170 1432467 421758 0 .cone false (0)) (InternalStep.mk 1389189 421464 0) $
    .split (unitState 5 169 1389189 464742 0 .cone false (0)) (InternalStep.mk 1346592 464706 0) $
    .split (unitState 5 168 1346592 507303 0 .cone false (0)) (InternalStep.mk 1304730 507276 0) $
    .split (unitState 5 167 1304730 549138 0 .cone false (0)) (InternalStep.mk 1263689 548744 0) $
    .split (unitState 5 166 1263689 589785 0 .cone false (0)) (InternalStep.mk 1223337 589515 0) $
    .split (unitState 5 165 1223337 629867 0 .cone false (0)) (InternalStep.mk 1183743 629413 0) $
    .split (unitState 5 164 1183743 669007 0 .cone false (0)) (InternalStep.mk 1144761 668916 0) $
    .split (unitState 5 163 1144761 707898 0 .cone false (0)) (InternalStep.mk 1106607 707278 0) $
    .split (unitState 5 162 1106607 745432 0 .cone false (0)) (InternalStep.mk 1069038 745216 0) $
    .split (unitState 5 161 1069038 782785 0 .cone false (0)) (InternalStep.mk 1032171 782475 0) $
    .split (unitState 5 160 1032171 819342 0 .cone false (0)) (InternalStep.mk 995912 819279 0) $
    .split (unitState 5 159 995912 855538 0 .cone false (0)) (InternalStep.mk 960360 855296 0) $
    .split (unitState 5 158 960360 890848 0 .cone false (0)) (InternalStep.mk 925406 890828 0) $
    .split (unitState 5 157 925406 925782 0 .cone false (0)) (InternalStep.mk 891132 925626 0) $
    .split (unitState 5 156 891132 959900 0 .cone false (0)) (InternalStep.mk 857493 959755 0) $
    .split (unitState 5 155 857493 993394 0 .cone false (0)) (InternalStep.mk 824476 993280 0) $
    .split (unitState 5 154 824476 1026297 0 .cone false (0)) (InternalStep.mk 792099 1026111 0) $
    .split (unitState 5 153 792099 1058488 0 .cone false (0)) (InternalStep.mk 760410 1058008 0) $
    .split (unitState 5 152 760410 1089697 0 .cone false (0)) (InternalStep.mk 729220 1089643 0) $
    .split (unitState 5 151 729220 1120833 0 .cone false (0)) (InternalStep.mk 698677 1120586 0) $
    .split (unitState 5 150 698677 1151129 0 .cone false (0)) (InternalStep.mk 668730 1150861 0) $
    .split (unitState 5 149 668730 1180808 0 .cone false (0)) (InternalStep.mk 639359 1180568 0) $
    .split (unitState 5 148 639359 1209939 0 .cone false (0)) (InternalStep.mk 610537 1209804 0) $
    .split (unitState 5 147 610537 1238626 0 .cone false (0)) (InternalStep.mk 582267 1238554 0) $
    .split (unitState 5 146 582267 1266824 0 .cone false (0)) (InternalStep.mk 554581 1266658 0) $
    .split (unitState 5 145 554581 1294344 0 .cone false (0)) (InternalStep.mk 527539 1293816 0) $
    .split (unitState 5 144 527539 1320858 0 .cone false (0)) (InternalStep.mk 500940 1320737 0) $
    .split (unitState 5 143 500940 1347336 0 .cone false (0)) (InternalStep.mk 474903 1347120 0) $
    .split (unitState 5 142 474903 1373157 0 .cone false (0)) (InternalStep.mk 449359 1373091 0) $
    .split (unitState 5 141 449359 1398635 0 .cone false (0)) (InternalStep.mk 424410 1398285 0) $
    .split (unitState 5 140 424410 1423234 0 .cone false (0)) (InternalStep.mk 399903 1423179 0) $
    .split (unitState 5 139 399903 1447686 0 .cone false (0)) (InternalStep.mk 375995 1447274 0) $
    .split (unitState 5 138 375995 1471182 0 .cone false (0)) (InternalStep.mk 352521 1471040 0) $
    .split (unitState 5 137 352521 1494514 0 .cone false (0)) (InternalStep.mk 329622 1494054 0) $
    .split (unitState 5 136 329622 1516953 0 .cone false (0)) (InternalStep.mk 307122 1516846 0) $
    .split (unitState 5 135 307122 1539346 0 .cone false (0)) (InternalStep.mk 285147 1539064 0) $
    .split (unitState 5 134 285147 1561039 0 .cone false (0)) (InternalStep.mk 263578 1561027 0) $
    .split (unitState 5 133 263578 1582596 0 .cone false (0)) (InternalStep.mk 242592 1582124 0) $
    .split (unitState 5 132 242592 1603110 0 .cone false (0)) (InternalStep.mk 221958 1603068 0) $
    .split (unitState 5 131 221958 1623702 0 .cone false (0)) (InternalStep.mk 201871 1623289 0) $
    .split (unitState 5 130 201871 1643376 0 .cone false (0)) (InternalStep.mk 182156 1643260 0) $
    .split (unitState 5 129 182156 1662975 0 .cone false (0)) (InternalStep.mk 162927 1662677 0) $
    .split (unitState 5 128 162927 1681906 0 .cone false (0)) (InternalStep.mk 144064 1681876 0) $
    .split (unitState 5 127 144064 1700739 0 .cone false (0)) (InternalStep.mk 125730 1700304 0) $
    .split (unitState 5 126 125730 1718638 0 .cone false (0)) (InternalStep.mk 107730 1718546 0) $
    .split (unitState 5 125 107730 1736546 0 .cone false (0)) (InternalStep.mk 90150 1736430 0) $
    .split (unitState 5 124 90150 1754010 0 .cone false (0)) (InternalStep.mk 72974 1753908 0) $
    .split (unitState 5 123 72974 1771084 0 .cone false (0)) (InternalStep.mk 56211 1770935 0) $
    .split (unitState 5 122 56211 1787698 0 .cone false (0)) (InternalStep.mk 39833 1787588 0) $
    .split (unitState 5 121 39833 1803966 0 .cone false (0)) (InternalStep.mk 23837 1803882 0) $
    .split (unitState 5 120 23837 1819878 0 .cone false (0)) (InternalStep.mk 8214 1819831 0) $
    .terminal (unitState 5 119 8214 1835454 0 .cone false (0)) (.paired 1807512 0 27942)
  right :=
    .split (unitState 179 4 50065 1806498 132 .tangent true (0)) (InternalStep.mk 0 196604 0) $
    .split (unitState 179 3 0 246669 132 .cone true (0)) (InternalStep.mk 0 5430 0) $
    .terminal (unitState 179 2 0 5430 0 .cone true (0)) .square

def root_180_1897949 : RootRecord where
  key := ⟨5, 180, 1897949⟩
  split := ⟨false, 1846653, 51296, unitBlocks 55, (-113), 0⟩
  left :=
    .split (unitState 5 179 1846653 51131 55 .enhanced false (-113)) (InternalStep.mk 1796265 50841 0) $
    .split (unitState 5 178 1796265 101229 55 .cone false (0)) (InternalStep.mk 1746714 101058 0) $
    .split (unitState 5 177 1746714 150609 0 .cone false (0)) (InternalStep.mk 1697961 150347 0) $
    .split (unitState 5 176 1697961 199100 0 .cone false (0)) (InternalStep.mk 1649956 199075 0) $
    .split (unitState 5 175 1649956 247080 0 .cone false (0)) (InternalStep.mk 1602860 246616 0) $
    .split (unitState 5 174 1602860 293712 0 .cone false (0)) (InternalStep.mk 1556517 293394 0) $
    .split (unitState 5 173 1556517 339737 0 .cone false (0)) (InternalStep.mk 1510982 339311 0) $
    .split (unitState 5 172 1510982 384846 0 .cone false (0)) (InternalStep.mk 1466128 384782 0) $
    .split (unitState 5 171 1466128 429636 0 .cone false (0)) (InternalStep.mk 1422036 429577 0) $
    .split (unitState 5 170 1422036 473669 0 .cone false (0)) (InternalStep.mk 1378734 473469 0) $
    .split (unitState 5 169 1378734 516771 0 .cone false (0)) (InternalStep.mk 1336283 516153 0) $
    .split (unitState 5 168 1336283 558604 0 .cone false (0)) (InternalStep.mk 1294440 558500 0) $
    .split (unitState 5 167 1294440 600343 0 .cone false (0)) (InternalStep.mk 1253335 600202 0) $
    .split (unitState 5 166 1253335 641307 0 .cone false (0)) (InternalStep.mk 1212962 641119 0) $
    .split (unitState 5 165 1212962 681492 0 .cone false (0)) (InternalStep.mk 1173348 681116 0) $
    .split (unitState 5 164 1173348 720730 0 .cone false (0)) (InternalStep.mk 1134347 720713 0) $
    .split (unitState 5 163 1134347 759714 0 .cone false (0)) (InternalStep.mk 1096175 759164 0) $
    .split (unitState 5 162 1096175 797336 0 .cone false (0)) (InternalStep.mk 1058589 797186 0) $
    .split (unitState 5 161 1058589 834772 0 .cone false (0)) (InternalStep.mk 1021706 834524 0) $
    .split (unitState 5 160 1021706 871407 0 .cone false (0)) (InternalStep.mk 985432 871402 0) $
    .split (unitState 5 159 985432 907676 0 .cone false (0)) (InternalStep.mk 949866 907488 0) $
    .split (unitState 5 158 949866 943054 0 .cone false (0)) (InternalStep.mk 914978 942770 0) $
    .split (unitState 5 157 914978 977658 0 .cone false (0)) (InternalStep.mk 880770 977238 0) $
    .split (unitState 5 156 880770 1011446 0 .cone false (0)) (InternalStep.mk 847119 1011347 0) $
    .split (unitState 5 155 847119 1044998 0 .cone false (0)) (InternalStep.mk 814091 1044926 0) $
    .split (unitState 5 154 814091 1077954 0 .cone false (0)) (InternalStep.mk 781704 1077806 0) $
    .split (unitState 5 153 781704 1110193 0 .cone false (0)) (InternalStep.mk 750006 1109747 0) $
    .split (unitState 5 152 750006 1141445 0 .cone false (0)) (InternalStep.mk 718808 1141421 0) $
    .split (unitState 5 151 718808 1172619 0 .cone false (0)) (InternalStep.mk 688258 1172398 0) $
    .split (unitState 5 150 688258 1202948 0 .cone false (0)) (InternalStep.mk 658305 1202702 0) $
    .split (unitState 5 149 658305 1232655 0 .cone false (0)) (InternalStep.mk 628929 1232433 0) $
    .split (unitState 5 148 628929 1261809 0 .cone false (0)) (InternalStep.mk 600103 1261688 0) $
    .split (unitState 5 147 600103 1290514 0 .cone false (0)) (InternalStep.mk 571830 1290452 0) $
    .split (unitState 5 146 571830 1318725 0 .cone false (0)) (InternalStep.mk 544142 1318565 0) $
    .split (unitState 5 145 544142 1346253 0 .cone false (0)) (InternalStep.mk 517099 1345727 0) $
    .split (unitState 5 144 517099 1372770 0 .cone false (0)) (InternalStep.mk 490500 1372647 0) $
    .split (unitState 5 143 490500 1399246 0 .cone false (0)) (InternalStep.mk 464464 1399024 0) $
    .split (unitState 5 142 464464 1425060 0 .cone false (0)) (InternalStep.mk 438922 1424984 0) $
    .split (unitState 5 141 438922 1450526 0 .cone false (0)) (InternalStep.mk 413976 1450162 0) $
    .split (unitState 5 140 413976 1475108 0 .cone false (0)) (InternalStep.mk 389473 1475035 0) $
    .split (unitState 5 139 389473 1499538 0 .cone false (0)) (InternalStep.mk 365570 1499104 0) $
    .split (unitState 5 138 365570 1523007 0 .cone false (0)) (InternalStep.mk 342102 1522839 0) $
    .split (unitState 5 137 342102 1546307 0 .cone false (0)) (InternalStep.mk 319210 1545817 0) $
    .split (unitState 5 136 319210 1568709 0 .cone false (0)) (InternalStep.mk 296684 1568703 0) $
    .split (unitState 5 135 296684 1591229 0 .cone false (0)) (InternalStep.mk 274752 1590774 0) $
    .split (unitState 5 134 274752 1612706 0 .cone false (0)) (InternalStep.mk 253193 1612652 0) $
    .split (unitState 5 133 253193 1634211 0 .cone false (0)) (InternalStep.mk 232218 1633693 0) $
    .split (unitState 5 132 232218 1654668 0 .cone false (0)) (InternalStep.mk 211596 1654576 0) $
    .split (unitState 5 131 211596 1675198 0 .cone false (0)) (InternalStep.mk 191522 1674731 0) $
    .split (unitState 5 130 191522 1694805 0 .cone false (0)) (InternalStep.mk 171821 1694631 0) $
    .split (unitState 5 129 171821 1714332 0 .cone false (0)) (InternalStep.mk 152607 1713972 0) $
    .split (unitState 5 128 152607 1733186 0 .cone false (0)) (InternalStep.mk 133760 1733090 0) $
    .split (unitState 5 127 133760 1751937 0 .cone false (0)) (InternalStep.mk 115316 1751936 0) $
    .split (unitState 5 126 115316 1770380 0 .cone false (0)) (InternalStep.mk 97335 1770210 0) $
    .split (unitState 5 125 97335 1788191 0 .cone false (0)) (InternalStep.mk 79775 1787993 0) $
    .split (unitState 5 124 79775 1805553 0 .cone false (0)) (InternalStep.mk 62589 1805488 0) $
    .split (unitState 5 123 62589 1822674 0 .cone false (0)) (InternalStep.mk 45879 1822312 0) $
    .split (unitState 5 122 45879 1839022 0 .cone false (0)) (InternalStep.mk 29524 1838818 0) $
    .split (unitState 5 121 29524 1855173 0 .cone false (0)) (InternalStep.mk 13552 1854991 0) $
    .terminal (unitState 5 120 13552 1870963 0 .cone false (0)) (.paired 1862698 24 8217)
  right :=
    .split (unitState 180 4 51131 1846653 55 .tangent true (0)) (InternalStep.mk 3 199484 0) $
    .split (unitState 180 3 3 250612 55 .cone true (0)) (InternalStep.mk 1 5368 0) $
    .terminal (unitState 180 2 1 5370 0 .cone true (0)) .square

def root_180_1897950 : RootRecord where
  key := ⟨5, 180, 1897950⟩
  split := ⟨false, 1846654, 51296, unitBlocks 60, (788), 0⟩
  left :=
    .split (unitState 5 179 1846654 51116 60 .enhanced false (788)) (InternalStep.mk 1796265 50825 0) $
    .split (unitState 5 178 1796265 101214 60 .cone false (0)) (InternalStep.mk 1746714 101058 0) $
    .split (unitState 5 177 1746714 150609 0 .cone false (0)) (InternalStep.mk 1697961 150347 0) $
    .split (unitState 5 176 1697961 199100 0 .cone false (0)) (InternalStep.mk 1649956 199075 0) $
    .split (unitState 5 175 1649956 247080 0 .cone false (0)) (InternalStep.mk 1602860 246616 0) $
    .split (unitState 5 174 1602860 293712 0 .cone false (0)) (InternalStep.mk 1556517 293394 0) $
    .split (unitState 5 173 1556517 339737 0 .cone false (0)) (InternalStep.mk 1510982 339311 0) $
    .split (unitState 5 172 1510982 384846 0 .cone false (0)) (InternalStep.mk 1466128 384782 0) $
    .split (unitState 5 171 1466128 429636 0 .cone false (0)) (InternalStep.mk 1422036 429577 0) $
    .split (unitState 5 170 1422036 473669 0 .cone false (0)) (InternalStep.mk 1378734 473469 0) $
    .split (unitState 5 169 1378734 516771 0 .cone false (0)) (InternalStep.mk 1336283 516153 0) $
    .split (unitState 5 168 1336283 558604 0 .cone false (0)) (InternalStep.mk 1294440 558500 0) $
    .split (unitState 5 167 1294440 600343 0 .cone false (0)) (InternalStep.mk 1253335 600202 0) $
    .split (unitState 5 166 1253335 641307 0 .cone false (0)) (InternalStep.mk 1212962 641119 0) $
    .split (unitState 5 165 1212962 681492 0 .cone false (0)) (InternalStep.mk 1173348 681116 0) $
    .split (unitState 5 164 1173348 720730 0 .cone false (0)) (InternalStep.mk 1134347 720713 0) $
    .split (unitState 5 163 1134347 759714 0 .cone false (0)) (InternalStep.mk 1096175 759164 0) $
    .split (unitState 5 162 1096175 797336 0 .cone false (0)) (InternalStep.mk 1058589 797186 0) $
    .split (unitState 5 161 1058589 834772 0 .cone false (0)) (InternalStep.mk 1021706 834524 0) $
    .split (unitState 5 160 1021706 871407 0 .cone false (0)) (InternalStep.mk 985432 871402 0) $
    .split (unitState 5 159 985432 907676 0 .cone false (0)) (InternalStep.mk 949866 907488 0) $
    .split (unitState 5 158 949866 943054 0 .cone false (0)) (InternalStep.mk 914978 942770 0) $
    .split (unitState 5 157 914978 977658 0 .cone false (0)) (InternalStep.mk 880770 977238 0) $
    .split (unitState 5 156 880770 1011446 0 .cone false (0)) (InternalStep.mk 847119 1011347 0) $
    .split (unitState 5 155 847119 1044998 0 .cone false (0)) (InternalStep.mk 814091 1044926 0) $
    .split (unitState 5 154 814091 1077954 0 .cone false (0)) (InternalStep.mk 781704 1077806 0) $
    .split (unitState 5 153 781704 1110193 0 .cone false (0)) (InternalStep.mk 750006 1109747 0) $
    .split (unitState 5 152 750006 1141445 0 .cone false (0)) (InternalStep.mk 718808 1141421 0) $
    .split (unitState 5 151 718808 1172619 0 .cone false (0)) (InternalStep.mk 688258 1172398 0) $
    .split (unitState 5 150 688258 1202948 0 .cone false (0)) (InternalStep.mk 658305 1202702 0) $
    .split (unitState 5 149 658305 1232655 0 .cone false (0)) (InternalStep.mk 628929 1232433 0) $
    .split (unitState 5 148 628929 1261809 0 .cone false (0)) (InternalStep.mk 600103 1261688 0) $
    .split (unitState 5 147 600103 1290514 0 .cone false (0)) (InternalStep.mk 571830 1290452 0) $
    .split (unitState 5 146 571830 1318725 0 .cone false (0)) (InternalStep.mk 544142 1318565 0) $
    .split (unitState 5 145 544142 1346253 0 .cone false (0)) (InternalStep.mk 517099 1345727 0) $
    .split (unitState 5 144 517099 1372770 0 .cone false (0)) (InternalStep.mk 490500 1372647 0) $
    .split (unitState 5 143 490500 1399246 0 .cone false (0)) (InternalStep.mk 464464 1399024 0) $
    .split (unitState 5 142 464464 1425060 0 .cone false (0)) (InternalStep.mk 438922 1424984 0) $
    .split (unitState 5 141 438922 1450526 0 .cone false (0)) (InternalStep.mk 413976 1450162 0) $
    .split (unitState 5 140 413976 1475108 0 .cone false (0)) (InternalStep.mk 389473 1475035 0) $
    .split (unitState 5 139 389473 1499538 0 .cone false (0)) (InternalStep.mk 365570 1499104 0) $
    .split (unitState 5 138 365570 1523007 0 .cone false (0)) (InternalStep.mk 342102 1522839 0) $
    .split (unitState 5 137 342102 1546307 0 .cone false (0)) (InternalStep.mk 319210 1545817 0) $
    .split (unitState 5 136 319210 1568709 0 .cone false (0)) (InternalStep.mk 296684 1568703 0) $
    .split (unitState 5 135 296684 1591229 0 .cone false (0)) (InternalStep.mk 274752 1590774 0) $
    .split (unitState 5 134 274752 1612706 0 .cone false (0)) (InternalStep.mk 253193 1612652 0) $
    .split (unitState 5 133 253193 1634211 0 .cone false (0)) (InternalStep.mk 232218 1633693 0) $
    .split (unitState 5 132 232218 1654668 0 .cone false (0)) (InternalStep.mk 211596 1654576 0) $
    .split (unitState 5 131 211596 1675198 0 .cone false (0)) (InternalStep.mk 191522 1674731 0) $
    .split (unitState 5 130 191522 1694805 0 .cone false (0)) (InternalStep.mk 171821 1694631 0) $
    .split (unitState 5 129 171821 1714332 0 .cone false (0)) (InternalStep.mk 152607 1713972 0) $
    .split (unitState 5 128 152607 1733186 0 .cone false (0)) (InternalStep.mk 133760 1733090 0) $
    .split (unitState 5 127 133760 1751937 0 .cone false (0)) (InternalStep.mk 115316 1751936 0) $
    .split (unitState 5 126 115316 1770380 0 .cone false (0)) (InternalStep.mk 97335 1770210 0) $
    .split (unitState 5 125 97335 1788191 0 .cone false (0)) (InternalStep.mk 79775 1787993 0) $
    .split (unitState 5 124 79775 1805553 0 .cone false (0)) (InternalStep.mk 62589 1805488 0) $
    .split (unitState 5 123 62589 1822674 0 .cone false (0)) (InternalStep.mk 45879 1822312 0) $
    .split (unitState 5 122 45879 1839022 0 .cone false (0)) (InternalStep.mk 29524 1838818 0) $
    .split (unitState 5 121 29524 1855173 0 .cone false (0)) (InternalStep.mk 13552 1854991 0) $
    .terminal (unitState 5 120 13552 1870963 0 .cone false (0)) (.paired 1862698 24 8217)
  right :=
    .split (unitState 180 4 51116 1846654 60 .tangent true (0)) (InternalStep.mk 3 199484 0) $
    .split (unitState 180 3 3 250597 60 .cone true (0)) (InternalStep.mk 1 5368 0) $
    .terminal (unitState 180 2 1 5370 0 .cone true (0)) .square

def root_181_1939614 : RootRecord where
  key := ⟨5, 181, 1939614⟩
  split := ⟨false, 1887473, 52141, unitBlocks 580, (-888), 0⟩
  left :=
    .split (unitState 5 180 1887473 50401 580 .enhanced false (-888)) (InternalStep.mk 1836216 50253 0) $
    .split (unitState 5 179 1836216 101510 580 .cone false (0)) (InternalStep.mk 1786241 101315 0) $
    .split (unitState 5 178 1786241 151290 0 .cone false (0)) (InternalStep.mk 1736657 151084 0) $
    .split (unitState 5 177 1736657 200668 0 .cone false (0)) (InternalStep.mk 1687872 200532 0) $
    .split (unitState 5 176 1687872 249317 0 .cone false (0)) (InternalStep.mk 1639880 249239 0) $
    .split (unitState 5 175 1639880 297231 0 .cone false (0)) (InternalStep.mk 1592710 297060 0) $
    .split (unitState 5 174 1592710 344230 0 .cone false (0)) (InternalStep.mk 1546338 344026 0) $
    .split (unitState 5 173 1546338 390398 0 .cone false (0)) (InternalStep.mk 1500775 390082 0) $
    .split (unitState 5 172 1500775 435645 0 .cone false (0)) (InternalStep.mk 1455937 435516 0) $
    .split (unitState 5 171 1455937 480354 0 .cone false (0)) (InternalStep.mk 1411947 479888 0) $
    .split (unitState 5 170 1411947 523878 0 .cone false (0)) (InternalStep.mk 1368619 523780 0) $
    .split (unitState 5 169 1368619 567108 0 .cone false (0)) (InternalStep.mk 1326143 566588 0) $
    .split (unitState 5 168 1326143 609064 0 .cone false (0)) (InternalStep.mk 1284276 609054 0) $
    .split (unitState 5 167 1284276 650921 0 .cone false (0)) (InternalStep.mk 1243148 650870 0) $
    .split (unitState 5 166 1243148 691998 0 .cone false (0)) (InternalStep.mk 1202753 691896 0) $
    .split (unitState 5 165 1202753 732291 0 .cone false (0)) (InternalStep.mk 1163118 731997 0) $
    .split (unitState 5 164 1163118 771632 0 .cone false (0)) (InternalStep.mk 1124138 771530 0) $
    .split (unitState 5 163 1124138 810510 0 .cone false (0)) (InternalStep.mk 1085906 810197 0) $
    .split (unitState 5 162 1085906 848429 0 .cone false (0)) (InternalStep.mk 1048302 848349 0) $
    .split (unitState 5 161 1048302 885953 0 .cone false (0)) (InternalStep.mk 1011402 885771 0) $
    .split (unitState 5 160 1011402 922671 0 .cone false (0)) (InternalStep.mk 975152 922569 0) $
    .split (unitState 5 159 975152 958819 0 .cone false (0)) (InternalStep.mk 939690 958216 0) $
    .split (unitState 5 158 939690 993678 0 .cone false (0)) (InternalStep.mk 904787 993452 0) $
    .split (unitState 5 157 904787 1028355 0 .cone false (0)) (InternalStep.mk 870565 1027989 0) $
    .split (unitState 5 156 870565 1062211 0 .cone false (0)) (InternalStep.mk 836901 1062162 0) $
    .split (unitState 5 155 836901 1095826 0 .cone false (0)) (InternalStep.mk 803861 1095800 0) $
    .split (unitState 5 154 803861 1128840 0 .cone false (0)) (InternalStep.mk 771463 1128734 0) $
    .split (unitState 5 153 771463 1161132 0 .cone false (0)) (InternalStep.mk 739755 1160724 0) $
    .split (unitState 5 152 739755 1192432 0 .cone false (0)) (InternalStep.mk 708586 1192291 0) $
    .split (unitState 5 151 708586 1223460 0 .cone false (0)) (InternalStep.mk 677990 1223420 0) $
    .split (unitState 5 150 677990 1254016 0 .cone false (0)) (InternalStep.mk 648030 1253796 0) $
    .split (unitState 5 149 648030 1283756 0 .cone false (0)) (InternalStep.mk 618648 1283556 0) $
    .split (unitState 5 148 618648 1312938 0 .cone false (0)) (InternalStep.mk 589817 1312835 0) $
    .split (unitState 5 147 589817 1341666 0 .cone false (0)) (InternalStep.mk 561540 1341618 0) $
    .split (unitState 5 146 561540 1369895 0 .cone false (0)) (InternalStep.mk 533849 1369745 0) $
    .split (unitState 5 145 533849 1397436 0 .cone false (0)) (InternalStep.mk 506804 1396916 0) $
    .split (unitState 5 144 506804 1423961 0 .cone false (0)) (InternalStep.mk 480204 1423840 0) $
    .split (unitState 5 143 480204 1450440 0 .cone false (0)) (InternalStep.mk 454168 1450216 0) $
    .split (unitState 5 142 454168 1476252 0 .cone false (0)) (InternalStep.mk 428627 1476170 0) $
    .split (unitState 5 141 428627 1501711 0 .cone false (0)) (InternalStep.mk 403683 1501337 0) $
    .split (unitState 5 140 403683 1526281 0 .cone false (0)) (InternalStep.mk 379183 1526194 0) $
    .split (unitState 5 139 379183 1550694 0 .cone false (0)) (InternalStep.mk 355284 1550242 0) $
    .split (unitState 5 138 355284 1574141 0 .cone false (0)) (InternalStep.mk 331821 1573951 0) $
    .split (unitState 5 137 331821 1597414 0 .cone false (0)) (InternalStep.mk 308935 1596898 0) $
    .split (unitState 5 136 308935 1619784 0 .cone false (0)) (InternalStep.mk 286416 1619748 0) $
    .split (unitState 5 135 286416 1642267 0 .cone false (0)) (InternalStep.mk 264492 1641778 0) $
    .split (unitState 5 134 264492 1663702 0 .cone false (0)) (InternalStep.mk 242942 1663610 0) $
    .split (unitState 5 133 242942 1685160 0 .cone false (0)) (InternalStep.mk 221844 1685128 0) $
    .split (unitState 5 132 221844 1706226 0 .cone false (0)) (InternalStep.mk 201201 1706215 0) $
    .split (unitState 5 131 201201 1726858 0 .cone false (0)) (InternalStep.mk 181042 1726726 0) $
    .split (unitState 5 130 181042 1746885 0 .cone false (0)) (InternalStep.mk 161356 1746649 0) $
    .split (unitState 5 129 161356 1766335 0 .cone false (0)) (InternalStep.mk 142158 1765909 0) $
    .split (unitState 5 128 142158 1785107 0 .cone false (0)) (InternalStep.mk 123296 1785068 0) $
    .split (unitState 5 127 123296 1803930 0 .cone false (0)) (InternalStep.mk 104902 1803728 0) $
    .split (unitState 5 126 104902 1822122 0 .cone false (0)) (InternalStep.mk 86940 1821874 0) $
    .split (unitState 5 125 86940 1839836 0 .cone false (0)) (InternalStep.mk 69400 1839556 0) $
    .split (unitState 5 124 69400 1857096 0 .cone false (0)) (InternalStep.mk 52204 1857068 0) $
    .split (unitState 5 123 52204 1874264 0 .cone false (0)) (InternalStep.mk 35424 1874177 0) $
    .split (unitState 5 122 35424 1890957 0 .cone false (0)) (InternalStep.mk 19032 1890897 0) $
    .split (unitState 5 121 19032 1907289 0 .cone false (0)) (InternalStep.mk 3025 1907243 0) $
    .terminal (unitState 5 120 3025 1923250 0 .cone false (0)) (.paired 1873225 24 49977)
  right :=
    .split (unitState 181 4 50401 1887473 580 .tangent true (0)) (InternalStep.mk 0 203205 0) $
    .split (unitState 181 3 0 253606 580 .cone true (0)) (InternalStep.mk 0 5551 0) $
    .terminal (unitState 181 2 0 5551 0 .cone true (0)) .square

def root_181_1939615 : RootRecord where
  key := ⟨5, 181, 1939615⟩
  split := ⟨false, 1887474, 52141, unitBlocks 585, (18), 0⟩
  left :=
    .split (unitState 5 180 1887474 50386 585 .enhanced false (18)) (InternalStep.mk 1836216 50237 0) $
    .split (unitState 5 179 1836216 101495 585 .cone false (0)) (InternalStep.mk 1786241 101315 0) $
    .split (unitState 5 178 1786241 151290 0 .cone false (0)) (InternalStep.mk 1736657 151084 0) $
    .split (unitState 5 177 1736657 200668 0 .cone false (0)) (InternalStep.mk 1687872 200532 0) $
    .split (unitState 5 176 1687872 249317 0 .cone false (0)) (InternalStep.mk 1639880 249239 0) $
    .split (unitState 5 175 1639880 297231 0 .cone false (0)) (InternalStep.mk 1592710 297060 0) $
    .split (unitState 5 174 1592710 344230 0 .cone false (0)) (InternalStep.mk 1546338 344026 0) $
    .split (unitState 5 173 1546338 390398 0 .cone false (0)) (InternalStep.mk 1500775 390082 0) $
    .split (unitState 5 172 1500775 435645 0 .cone false (0)) (InternalStep.mk 1455937 435516 0) $
    .split (unitState 5 171 1455937 480354 0 .cone false (0)) (InternalStep.mk 1411947 479888 0) $
    .split (unitState 5 170 1411947 523878 0 .cone false (0)) (InternalStep.mk 1368619 523780 0) $
    .split (unitState 5 169 1368619 567108 0 .cone false (0)) (InternalStep.mk 1326143 566588 0) $
    .split (unitState 5 168 1326143 609064 0 .cone false (0)) (InternalStep.mk 1284276 609054 0) $
    .split (unitState 5 167 1284276 650921 0 .cone false (0)) (InternalStep.mk 1243148 650870 0) $
    .split (unitState 5 166 1243148 691998 0 .cone false (0)) (InternalStep.mk 1202753 691896 0) $
    .split (unitState 5 165 1202753 732291 0 .cone false (0)) (InternalStep.mk 1163118 731997 0) $
    .split (unitState 5 164 1163118 771632 0 .cone false (0)) (InternalStep.mk 1124138 771530 0) $
    .split (unitState 5 163 1124138 810510 0 .cone false (0)) (InternalStep.mk 1085906 810197 0) $
    .split (unitState 5 162 1085906 848429 0 .cone false (0)) (InternalStep.mk 1048302 848349 0) $
    .split (unitState 5 161 1048302 885953 0 .cone false (0)) (InternalStep.mk 1011402 885771 0) $
    .split (unitState 5 160 1011402 922671 0 .cone false (0)) (InternalStep.mk 975152 922569 0) $
    .split (unitState 5 159 975152 958819 0 .cone false (0)) (InternalStep.mk 939690 958216 0) $
    .split (unitState 5 158 939690 993678 0 .cone false (0)) (InternalStep.mk 904787 993452 0) $
    .split (unitState 5 157 904787 1028355 0 .cone false (0)) (InternalStep.mk 870565 1027989 0) $
    .split (unitState 5 156 870565 1062211 0 .cone false (0)) (InternalStep.mk 836901 1062162 0) $
    .split (unitState 5 155 836901 1095826 0 .cone false (0)) (InternalStep.mk 803861 1095800 0) $
    .split (unitState 5 154 803861 1128840 0 .cone false (0)) (InternalStep.mk 771463 1128734 0) $
    .split (unitState 5 153 771463 1161132 0 .cone false (0)) (InternalStep.mk 739755 1160724 0) $
    .split (unitState 5 152 739755 1192432 0 .cone false (0)) (InternalStep.mk 708586 1192291 0) $
    .split (unitState 5 151 708586 1223460 0 .cone false (0)) (InternalStep.mk 677990 1223420 0) $
    .split (unitState 5 150 677990 1254016 0 .cone false (0)) (InternalStep.mk 648030 1253796 0) $
    .split (unitState 5 149 648030 1283756 0 .cone false (0)) (InternalStep.mk 618648 1283556 0) $
    .split (unitState 5 148 618648 1312938 0 .cone false (0)) (InternalStep.mk 589817 1312835 0) $
    .split (unitState 5 147 589817 1341666 0 .cone false (0)) (InternalStep.mk 561540 1341618 0) $
    .split (unitState 5 146 561540 1369895 0 .cone false (0)) (InternalStep.mk 533849 1369745 0) $
    .split (unitState 5 145 533849 1397436 0 .cone false (0)) (InternalStep.mk 506804 1396916 0) $
    .split (unitState 5 144 506804 1423961 0 .cone false (0)) (InternalStep.mk 480204 1423840 0) $
    .split (unitState 5 143 480204 1450440 0 .cone false (0)) (InternalStep.mk 454168 1450216 0) $
    .split (unitState 5 142 454168 1476252 0 .cone false (0)) (InternalStep.mk 428627 1476170 0) $
    .split (unitState 5 141 428627 1501711 0 .cone false (0)) (InternalStep.mk 403683 1501337 0) $
    .split (unitState 5 140 403683 1526281 0 .cone false (0)) (InternalStep.mk 379183 1526194 0) $
    .split (unitState 5 139 379183 1550694 0 .cone false (0)) (InternalStep.mk 355284 1550242 0) $
    .split (unitState 5 138 355284 1574141 0 .cone false (0)) (InternalStep.mk 331821 1573951 0) $
    .split (unitState 5 137 331821 1597414 0 .cone false (0)) (InternalStep.mk 308935 1596898 0) $
    .split (unitState 5 136 308935 1619784 0 .cone false (0)) (InternalStep.mk 286416 1619748 0) $
    .split (unitState 5 135 286416 1642267 0 .cone false (0)) (InternalStep.mk 264492 1641778 0) $
    .split (unitState 5 134 264492 1663702 0 .cone false (0)) (InternalStep.mk 242942 1663610 0) $
    .split (unitState 5 133 242942 1685160 0 .cone false (0)) (InternalStep.mk 221844 1685128 0) $
    .split (unitState 5 132 221844 1706226 0 .cone false (0)) (InternalStep.mk 201201 1706215 0) $
    .split (unitState 5 131 201201 1726858 0 .cone false (0)) (InternalStep.mk 181042 1726726 0) $
    .split (unitState 5 130 181042 1746885 0 .cone false (0)) (InternalStep.mk 161356 1746649 0) $
    .split (unitState 5 129 161356 1766335 0 .cone false (0)) (InternalStep.mk 142158 1765909 0) $
    .split (unitState 5 128 142158 1785107 0 .cone false (0)) (InternalStep.mk 123296 1785068 0) $
    .split (unitState 5 127 123296 1803930 0 .cone false (0)) (InternalStep.mk 104902 1803728 0) $
    .split (unitState 5 126 104902 1822122 0 .cone false (0)) (InternalStep.mk 86940 1821874 0) $
    .split (unitState 5 125 86940 1839836 0 .cone false (0)) (InternalStep.mk 69400 1839556 0) $
    .split (unitState 5 124 69400 1857096 0 .cone false (0)) (InternalStep.mk 52204 1857068 0) $
    .split (unitState 5 123 52204 1874264 0 .cone false (0)) (InternalStep.mk 35424 1874177 0) $
    .split (unitState 5 122 35424 1890957 0 .cone false (0)) (InternalStep.mk 19032 1890897 0) $
    .split (unitState 5 121 19032 1907289 0 .cone false (0)) (InternalStep.mk 3025 1907243 0) $
    .terminal (unitState 5 120 3025 1923250 0 .cone false (0)) (.paired 1873225 24 49977)
  right :=
    .split (unitState 181 4 50386 1887474 585 .tangent true (0)) (InternalStep.mk 0 203205 0) $
    .split (unitState 181 3 0 253591 585 .cone true (0)) (InternalStep.mk 0 5551 0) $
    .terminal (unitState 181 2 0 5551 0 .cone true (0)) .square

def root_182_1981963 : RootRecord where
  key := ⟨5, 182, 1981963⟩
  split := ⟨false, 1928969, 52994, unitBlocks 241, (-109), 0⟩
  left :=
    .split (unitState 5 181 1928969 52271 241 .enhanced false (-109)) (InternalStep.mk 1876970 51710 0) $
    .split (unitState 5 180 1876970 103709 241 .cone false (0)) (InternalStep.mk 1825866 103666 0) $
    .split (unitState 5 179 1825866 154770 0 .cone false (0)) (InternalStep.mk 1775501 154385 0) $
    .split (unitState 5 178 1775501 204750 0 .cone false (0)) (InternalStep.mk 1725888 204658 0) $
    .split (unitState 5 177 1725888 254271 0 .cone false (0)) (InternalStep.mk 1677075 254245 0) $
    .split (unitState 5 176 1677075 303058 0 .cone false (0)) (InternalStep.mk 1629100 302911 0) $
    .split (unitState 5 175 1629100 350886 0 .cone false (0)) (InternalStep.mk 1582035 350296 0) $
    .split (unitState 5 174 1582035 397361 0 .cone false (0)) (InternalStep.mk 1535637 397259 0) $
    .split (unitState 5 173 1535637 443657 0 .cone false (0)) (InternalStep.mk 1490049 443439 0) $
    .split (unitState 5 172 1490049 489027 0 .cone false (0)) (InternalStep.mk 1445187 488992 0) $
    .split (unitState 5 171 1445187 533854 0 .cone false (0)) (InternalStep.mk 1401174 533478 0) $
    .split (unitState 5 170 1401174 577491 0 .cone false (0)) (InternalStep.mk 1357824 577479 0) $
    .split (unitState 5 169 1357824 620829 0 .cone false (0)) (InternalStep.mk 1315327 620391 0) $
    .split (unitState 5 168 1315327 662888 0 .cone false (0)) (InternalStep.mk 1273482 662789 0) $
    .split (unitState 5 167 1273482 704634 0 .cone false (0)) (InternalStep.mk 1232460 704160 0) $
    .split (unitState 5 166 1232460 745182 0 .cone false (0)) (InternalStep.mk 1192046 745154 0) $
    .split (unitState 5 165 1192046 785568 0 .cone false (0)) (InternalStep.mk 1152393 785344 0) $
    .split (unitState 5 164 1152393 824997 0 .cone false (0)) (InternalStep.mk 1113396 824961 0) $
    .split (unitState 5 163 1113396 863958 0 .cone false (0)) (InternalStep.mk 1075148 863707 0) $
    .split (unitState 5 162 1075148 901955 0 .cone false (0)) (InternalStep.mk 1037529 901933 0) $
    .split (unitState 5 161 1037529 939552 0 .cone false (0)) (InternalStep.mk 1000615 939424 0) $
    .split (unitState 5 160 1000615 976338 0 .cone false (0)) (InternalStep.mk 964352 976286 0) $
    .split (unitState 5 159 964352 1012549 0 .cone false (0)) (InternalStep.mk 928878 1011992 0) $
    .split (unitState 5 158 928878 1047466 0 .cone false (0)) (InternalStep.mk 893964 1047282 0) $
    .split (unitState 5 157 893964 1082196 0 .cone false (0)) (InternalStep.mk 859732 1081868 0) $
    .split (unitState 5 156 859732 1116100 0 .cone false (0)) (InternalStep.mk 826059 1116085 0) $
    .split (unitState 5 155 826059 1149758 0 .cone false (0)) (InternalStep.mk 793166 1149146 0) $
    .split (unitState 5 154 793166 1182039 0 .cone false (0)) (InternalStep.mk 760760 1181963 0) $
    .split (unitState 5 153 760760 1214369 0 .cone false (0)) (InternalStep.mk 729045 1213987 0) $
    .split (unitState 5 152 729045 1245702 0 .cone false (0)) (InternalStep.mk 697870 1245583 0) $
    .split (unitState 5 151 697870 1276758 0 .cone false (0)) (InternalStep.mk 667269 1276736 0) $
    .split (unitState 5 150 667269 1307337 0 .cone false (0)) (InternalStep.mk 637305 1307131 0) $
    .split (unitState 5 149 637305 1337095 0 .cone false (0)) (InternalStep.mk 607920 1336905 0) $
    .split (unitState 5 148 607920 1366290 0 .cone false (0)) (InternalStep.mk 579087 1366193 0) $
    .split (unitState 5 147 579087 1395026 0 .cone false (0)) (InternalStep.mk 550809 1394980 0) $
    .split (unitState 5 146 550809 1423258 0 .cone false (0)) (InternalStep.mk 523118 1423106 0) $
    .split (unitState 5 145 523118 1450797 0 .cone false (0)) (InternalStep.mk 496074 1450271 0) $
    .split (unitState 5 144 496074 1477315 0 .cone false (0)) (InternalStep.mk 469476 1477184 0) $
    .split (unitState 5 143 469476 1503782 0 .cone false (0)) (InternalStep.mk 443443 1503544 0) $
    .split (unitState 5 142 443443 1529577 0 .cone false (0)) (InternalStep.mk 417906 1529477 0) $
    .split (unitState 5 141 417906 1555014 0 .cone false (0)) (InternalStep.mk 392967 1554618 0) $
    .split (unitState 5 140 392967 1579557 0 .cone false (0)) (InternalStep.mk 368473 1579444 0) $
    .split (unitState 5 139 368473 1603938 0 .cone false (0)) (InternalStep.mk 344581 1603456 0) $
    .split (unitState 5 138 344581 1627348 0 .cone false (0)) (InternalStep.mk 321126 1627124 0) $
    .split (unitState 5 137 321126 1650579 0 .cone false (0)) (InternalStep.mk 298112 1650569 0) $
    .split (unitState 5 136 298112 1673583 0 .cone false (0)) (InternalStep.mk 275604 1673501 0) $
    .split (unitState 5 135 275604 1696009 0 .cone false (0)) (InternalStep.mk 253557 1696006 0) $
    .split (unitState 5 134 253557 1718053 0 .cone false (0)) (InternalStep.mk 232021 1717903 0) $
    .split (unitState 5 133 232021 1739439 0 .cone false (0)) (InternalStep.mk 210938 1739345 0) $
    .split (unitState 5 132 210938 1760428 0 .cone false (0)) (InternalStep.mk 190311 1760351 0) $
    .split (unitState 5 131 190311 1780978 0 .cone false (0)) (InternalStep.mk 170169 1780776 0) $
    .split (unitState 5 130 170169 1800918 0 .cone false (0)) (InternalStep.mk 150436 1800866 0) $
    .split (unitState 5 129 150436 1820599 0 .cone false (0)) (InternalStep.mk 131193 1820349 0) $
    .split (unitState 5 128 131193 1839592 0 .cone false (0)) (InternalStep.mk 112352 1839467 0) $
    .split (unitState 5 127 112352 1858308 0 .cone false (0)) (InternalStep.mk 93980 1858016 0) $
    .split (unitState 5 126 93980 1876388 0 .cone false (0)) (InternalStep.mk 75978 1876296 0) $
    .split (unitState 5 125 75978 1894298 0 .cone false (0)) (InternalStep.mk 58400 1894166 0) $
    .split (unitState 5 124 58400 1911744 0 .cone false (0)) (InternalStep.mk 41199 1911733 0) $
    .split (unitState 5 123 41199 1928934 0 .cone false (0)) (InternalStep.mk 24477 1928614 0) $
    .split (unitState 5 122 24477 1945336 0 .cone false (0)) (InternalStep.mk 8113 1945162 0) $
    .terminal (unitState 5 121 8113 1961526 0 .cone false (0)) (.paired 1930162 0 31364)
  right :=
    .split (unitState 182 4 52271 1928969 241 .tangent true (0)) (InternalStep.mk 0 206561 0) $
    .split (unitState 182 3 0 258832 241 .cone true (0)) (InternalStep.mk 0 5612 0) $
    .terminal (unitState 182 2 0 5612 0 .cone true (0)) .square

def root_182_1981964 : RootRecord where
  key := ⟨5, 182, 1981964⟩
  split := ⟨false, 1928970, 52994, unitBlocks 246, (802), 0⟩
  left :=
    .split (unitState 5 181 1928970 52256 246 .enhanced false (802)) (InternalStep.mk 1876970 51694 0) $
    .split (unitState 5 180 1876970 103694 246 .cone false (0)) (InternalStep.mk 1825866 103666 0) $
    .split (unitState 5 179 1825866 154770 0 .cone false (0)) (InternalStep.mk 1775501 154385 0) $
    .split (unitState 5 178 1775501 204750 0 .cone false (0)) (InternalStep.mk 1725888 204658 0) $
    .split (unitState 5 177 1725888 254271 0 .cone false (0)) (InternalStep.mk 1677075 254245 0) $
    .split (unitState 5 176 1677075 303058 0 .cone false (0)) (InternalStep.mk 1629100 302911 0) $
    .split (unitState 5 175 1629100 350886 0 .cone false (0)) (InternalStep.mk 1582035 350296 0) $
    .split (unitState 5 174 1582035 397361 0 .cone false (0)) (InternalStep.mk 1535637 397259 0) $
    .split (unitState 5 173 1535637 443657 0 .cone false (0)) (InternalStep.mk 1490049 443439 0) $
    .split (unitState 5 172 1490049 489027 0 .cone false (0)) (InternalStep.mk 1445187 488992 0) $
    .split (unitState 5 171 1445187 533854 0 .cone false (0)) (InternalStep.mk 1401174 533478 0) $
    .split (unitState 5 170 1401174 577491 0 .cone false (0)) (InternalStep.mk 1357824 577479 0) $
    .split (unitState 5 169 1357824 620829 0 .cone false (0)) (InternalStep.mk 1315327 620391 0) $
    .split (unitState 5 168 1315327 662888 0 .cone false (0)) (InternalStep.mk 1273482 662789 0) $
    .split (unitState 5 167 1273482 704634 0 .cone false (0)) (InternalStep.mk 1232460 704160 0) $
    .split (unitState 5 166 1232460 745182 0 .cone false (0)) (InternalStep.mk 1192046 745154 0) $
    .split (unitState 5 165 1192046 785568 0 .cone false (0)) (InternalStep.mk 1152393 785344 0) $
    .split (unitState 5 164 1152393 824997 0 .cone false (0)) (InternalStep.mk 1113396 824961 0) $
    .split (unitState 5 163 1113396 863958 0 .cone false (0)) (InternalStep.mk 1075148 863707 0) $
    .split (unitState 5 162 1075148 901955 0 .cone false (0)) (InternalStep.mk 1037529 901933 0) $
    .split (unitState 5 161 1037529 939552 0 .cone false (0)) (InternalStep.mk 1000615 939424 0) $
    .split (unitState 5 160 1000615 976338 0 .cone false (0)) (InternalStep.mk 964352 976286 0) $
    .split (unitState 5 159 964352 1012549 0 .cone false (0)) (InternalStep.mk 928878 1011992 0) $
    .split (unitState 5 158 928878 1047466 0 .cone false (0)) (InternalStep.mk 893964 1047282 0) $
    .split (unitState 5 157 893964 1082196 0 .cone false (0)) (InternalStep.mk 859732 1081868 0) $
    .split (unitState 5 156 859732 1116100 0 .cone false (0)) (InternalStep.mk 826059 1116085 0) $
    .split (unitState 5 155 826059 1149758 0 .cone false (0)) (InternalStep.mk 793166 1149146 0) $
    .split (unitState 5 154 793166 1182039 0 .cone false (0)) (InternalStep.mk 760760 1181963 0) $
    .split (unitState 5 153 760760 1214369 0 .cone false (0)) (InternalStep.mk 729045 1213987 0) $
    .split (unitState 5 152 729045 1245702 0 .cone false (0)) (InternalStep.mk 697870 1245583 0) $
    .split (unitState 5 151 697870 1276758 0 .cone false (0)) (InternalStep.mk 667269 1276736 0) $
    .split (unitState 5 150 667269 1307337 0 .cone false (0)) (InternalStep.mk 637305 1307131 0) $
    .split (unitState 5 149 637305 1337095 0 .cone false (0)) (InternalStep.mk 607920 1336905 0) $
    .split (unitState 5 148 607920 1366290 0 .cone false (0)) (InternalStep.mk 579087 1366193 0) $
    .split (unitState 5 147 579087 1395026 0 .cone false (0)) (InternalStep.mk 550809 1394980 0) $
    .split (unitState 5 146 550809 1423258 0 .cone false (0)) (InternalStep.mk 523118 1423106 0) $
    .split (unitState 5 145 523118 1450797 0 .cone false (0)) (InternalStep.mk 496074 1450271 0) $
    .split (unitState 5 144 496074 1477315 0 .cone false (0)) (InternalStep.mk 469476 1477184 0) $
    .split (unitState 5 143 469476 1503782 0 .cone false (0)) (InternalStep.mk 443443 1503544 0) $
    .split (unitState 5 142 443443 1529577 0 .cone false (0)) (InternalStep.mk 417906 1529477 0) $
    .split (unitState 5 141 417906 1555014 0 .cone false (0)) (InternalStep.mk 392967 1554618 0) $
    .split (unitState 5 140 392967 1579557 0 .cone false (0)) (InternalStep.mk 368473 1579444 0) $
    .split (unitState 5 139 368473 1603938 0 .cone false (0)) (InternalStep.mk 344581 1603456 0) $
    .split (unitState 5 138 344581 1627348 0 .cone false (0)) (InternalStep.mk 321126 1627124 0) $
    .split (unitState 5 137 321126 1650579 0 .cone false (0)) (InternalStep.mk 298112 1650569 0) $
    .split (unitState 5 136 298112 1673583 0 .cone false (0)) (InternalStep.mk 275604 1673501 0) $
    .split (unitState 5 135 275604 1696009 0 .cone false (0)) (InternalStep.mk 253557 1696006 0) $
    .split (unitState 5 134 253557 1718053 0 .cone false (0)) (InternalStep.mk 232021 1717903 0) $
    .split (unitState 5 133 232021 1739439 0 .cone false (0)) (InternalStep.mk 210938 1739345 0) $
    .split (unitState 5 132 210938 1760428 0 .cone false (0)) (InternalStep.mk 190311 1760351 0) $
    .split (unitState 5 131 190311 1780978 0 .cone false (0)) (InternalStep.mk 170169 1780776 0) $
    .split (unitState 5 130 170169 1800918 0 .cone false (0)) (InternalStep.mk 150436 1800866 0) $
    .split (unitState 5 129 150436 1820599 0 .cone false (0)) (InternalStep.mk 131193 1820349 0) $
    .split (unitState 5 128 131193 1839592 0 .cone false (0)) (InternalStep.mk 112352 1839467 0) $
    .split (unitState 5 127 112352 1858308 0 .cone false (0)) (InternalStep.mk 93980 1858016 0) $
    .split (unitState 5 126 93980 1876388 0 .cone false (0)) (InternalStep.mk 75978 1876296 0) $
    .split (unitState 5 125 75978 1894298 0 .cone false (0)) (InternalStep.mk 58400 1894166 0) $
    .split (unitState 5 124 58400 1911744 0 .cone false (0)) (InternalStep.mk 41199 1911733 0) $
    .split (unitState 5 123 41199 1928934 0 .cone false (0)) (InternalStep.mk 24477 1928614 0) $
    .split (unitState 5 122 24477 1945336 0 .cone false (0)) (InternalStep.mk 8113 1945162 0) $
    .terminal (unitState 5 121 8113 1961526 0 .cone false (0)) (.paired 1930162 0 31364)
  right :=
    .split (unitState 182 4 52256 1928970 246 .tangent true (0)) (InternalStep.mk 0 206561 0) $
    .split (unitState 182 3 0 258817 246 .cone true (0)) (InternalStep.mk 0 5612 0) $
    .terminal (unitState 182 2 0 5612 0 .cone true (0)) .square

def root_183_2025000 : RootRecord where
  key := ⟨5, 183, 2025000⟩
  split := ⟨false, 1971143, 53857, unitBlocks 426, (-872), 0⟩
  left :=
    .split (unitState 5 182 1971143 52579 426 .enhanced false (-872)) (InternalStep.mk 1918189 52427 0) $
    .split (unitState 5 181 1918189 105381 426 .cone false (0)) (InternalStep.mk 1866472 104973 0) $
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
    .split (unitState 183 4 52579 1971143 426 .tangent true (0)) (InternalStep.mk 2 209680 0) $
    .split (unitState 183 3 2 262257 426 .cone true (0)) (InternalStep.mk 1 5550 0) $
    .terminal (unitState 183 2 1 5551 0 .cone true (0)) .square

def records26 : List RootRecord := [root_179_1856959, root_180_1897949, root_180_1897950, root_181_1939614, root_181_1939615, root_182_1981963, root_182_1981964, root_183_2025000]

set_option maxHeartbeats 6000000 in
private theorem records26_checked_impl : records26.all RootRecord.degreeFiveChecked = true := by decide +kernel

theorem records26_checked : records26.all RootRecord.degreeFiveChecked = true := records26_checked_impl

end
end BDD.GeneralDegree.DegreeFive.Bridge
