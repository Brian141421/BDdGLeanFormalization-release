module

public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Support

import all Mathlib.Data.List.Sort

namespace BDD.GeneralDegree.DegreeFive.Bridge

@[expose] public section
open UnitTransfer

set_option maxRecDepth 8192

def root_195_2598003 : RootRecord where
  key := ⟨5, 195, 2598003⟩
  split := ⟨false, 2533052, 64951, unitBlocks 740, (888), 0⟩
  left :=
    .split (unitState 5 194 2533052 62731 740 .enhanced false (888)) (InternalStep.mk 2469135 62509 0) $
    .split (unitState 5 193 2469135 126426 740 .cone false (0)) (InternalStep.mk 2406710 126338 0) $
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
    .split (unitState 195 4 62731 2533052 740 .tangent true (0)) (InternalStep.mk 2 253307 0) $
    .split (unitState 195 3 2 316036 740 .cone true (0)) (InternalStep.mk 1 6304 0) $
    .terminal (unitState 195 2 1 6305 0 .cone true (0)) .square

def root_196_2650698 : RootRecord where
  key := ⟨5, 196, 2650698⟩
  split := ⟨false, 2584760, 65938, unitBlocks 180, (-252), 0⟩
  left :=
    .split (unitState 5 195 2584760 65398 180 .enhanced false (-252)) (InternalStep.mk 2519829 65323 0) $
    .split (unitState 5 194 2519829 130254 180 .cone false (0)) (InternalStep.mk 2456040 130062 0) $
    .split (unitState 5 193 2456040 193851 0 .cone false (0)) (InternalStep.mk 2393200 193193 0) $
    .split (unitState 5 192 2393200 256033 0 .cone false (0)) (InternalStep.mk 2331168 255971 0) $
    .split (unitState 5 191 2331168 318003 0 .cone false (0)) (InternalStep.mk 2270226 317376 0) $
    .split (unitState 5 190 2270226 378318 0 .cone false (0)) (InternalStep.mk 2210118 378106 0) $
    .split (unitState 5 189 2210118 438214 0 .cone false (0)) (InternalStep.mk 2151009 437722 0) $
    .split (unitState 5 188 2151009 496831 0 .cone false (0)) (InternalStep.mk 2092722 496725 0) $
    .split (unitState 5 187 2092722 555012 0 .cone false (0)) (InternalStep.mk 2035495 554307 0) $
    .split (unitState 5 186 2035495 611534 0 .cone false (0)) (InternalStep.mk 1979040 611338 0) $
    .split (unitState 5 185 1979040 667793 0 .cone false (0)) (InternalStep.mk 1923482 667571 0) $
    .split (unitState 5 184 1923482 723129 0 .cone false (0)) (InternalStep.mk 1868750 723126 0) $
    .split (unitState 5 183 1868750 777858 0 .cone false (0)) (InternalStep.mk 1814994 777440 0) $
    .split (unitState 5 182 1814994 831196 0 .cone false (0)) (InternalStep.mk 1762033 831046 0) $
    .split (unitState 5 181 1762033 884007 0 .cone false (0)) (InternalStep.mk 1709907 883929 0) $
    .split (unitState 5 180 1709907 936055 0 .cone false (0)) (InternalStep.mk 1658646 935893 0) $
    .split (unitState 5 179 1658646 987154 0 .cone false (0)) (InternalStep.mk 1608315 986613 0) $
    .split (unitState 5 178 1608315 1036944 0 .cone false (0)) (InternalStep.mk 1558746 1036656 0) $
    .split (unitState 5 177 1558746 1086225 0 .cone false (0)) (InternalStep.mk 1509987 1085963 0) $
    .split (unitState 5 176 1509987 1134722 0 .cone false (0)) (InternalStep.mk 1461988 1134649 0) $
    .split (unitState 5 175 1461988 1182648 0 .cone false (0)) (InternalStep.mk 1414910 1182088 0) $
    .split (unitState 5 174 1414910 1229166 0 .cone false (0)) (InternalStep.mk 1368510 1229050 0) $
    .split (unitState 5 173 1368510 1275450 0 .cone false (0)) (InternalStep.mk 1322931 1275174 0) $
    .split (unitState 5 172 1322931 1320753 0 .cone false (0)) (InternalStep.mk 1278089 1320616 0) $
    .split (unitState 5 171 1278089 1365458 0 .cone false (0)) (InternalStep.mk 1234107 1364936 0) $
    .split (unitState 5 170 1234107 1408918 0 .cone false (0)) (InternalStep.mk 1190799 1408716 0) $
    .split (unitState 5 169 1190799 1452024 0 .cone false (0)) (InternalStep.mk 1148186 1452024 0) $
    .split (unitState 5 168 1148186 1494637 0 .cone false (0)) (InternalStep.mk 1106322 1494590 0) $
    .split (unitState 5 167 1106322 1536454 0 .cone false (0)) (InternalStep.mk 1065293 1535984 0) $
    .split (unitState 5 166 1065293 1577013 0 .cone false (0)) (InternalStep.mk 1024884 1576941 0) $
    .split (unitState 5 165 1024884 1617350 0 .cone false (0)) (InternalStep.mk 985248 1617034 0) $
    .split (unitState 5 164 985248 1656670 0 .cone false (0)) (InternalStep.mk 946239 1656657 0) $
    .split (unitState 5 163 946239 1695666 0 .cone false (0)) (InternalStep.mk 908073 1695064 0) $
    .split (unitState 5 162 908073 1733230 0 .cone false (0)) (InternalStep.mk 870507 1732972 0) $
    .split (unitState 5 161 870507 1770538 0 .cone false (0)) (InternalStep.mk 833658 1770126 0) $
    .split (unitState 5 160 833658 1806975 0 .cone false (0)) (InternalStep.mk 797392 1806909 0) $
    .split (unitState 5 159 797392 1843175 0 .cone false (0)) (InternalStep.mk 761928 1842552 0) $
    .split (unitState 5 158 761928 1878016 0 .cone false (0)) (InternalStep.mk 727037 1877714 0) $
    .split (unitState 5 157 727037 1912605 0 .cone false (0)) (InternalStep.mk 692841 1912107 0) $
    .split (unitState 5 156 692841 1946303 0 .cone false (0)) (InternalStep.mk 659178 1946221 0) $
    .split (unitState 5 155 659178 1979884 0 .cone false (0)) (InternalStep.mk 626231 1979459 0) $
    .split (unitState 5 154 626231 2012406 0 .cone false (0)) (InternalStep.mk 593824 2012306 0) $
    .split (unitState 5 153 593824 2044713 0 .cone false (0)) (InternalStep.mk 562122 2044251 0) $
    .split (unitState 5 152 562122 2075953 0 .cone false (0)) (InternalStep.mk 530936 2075849 0) $
    .split (unitState 5 151 530936 2107035 0 .cone false (0)) (InternalStep.mk 500414 2106670 0) $
    .split (unitState 5 150 500414 2137192 0 .cone false (0)) (InternalStep.mk 470430 2137036 0) $
    .split (unitState 5 149 470430 2167020 0 .cone false (0)) (InternalStep.mk 441040 2166820 0) $
    .split (unitState 5 148 441040 2196210 0 .cone false (0)) (InternalStep.mk 412180 2196190 0) $
    .split (unitState 5 147 412180 2225050 0 .cone false (0)) (InternalStep.mk 383964 2224727 0) $
    .split (unitState 5 146 383964 2252943 0 .cone false (0)) (InternalStep.mk 356240 2252891 0) $
    .split (unitState 5 145 356240 2280615 0 .cone false (0)) (InternalStep.mk 329179 2280125 0) $
    .split (unitState 5 144 329179 2307186 0 .cone false (0)) (InternalStep.mk 302544 2307170 0) $
    .split (unitState 5 143 302544 2333805 0 .cone false (0)) (InternalStep.mk 276562 2333332 0) $
    .split (unitState 5 142 276562 2359314 0 .cone false (0)) (InternalStep.mk 251056 2359058 0) $
    .split (unitState 5 141 251056 2384564 0 .cone false (0)) (InternalStep.mk 226023 2384508 0) $
    .split (unitState 5 140 226023 2409541 0 .cone false (0)) (InternalStep.mk 201523 2409418 0) $
    .split (unitState 5 139 201523 2433918 0 .cone false (0)) (InternalStep.mk 177503 2433910 0) $
    .split (unitState 5 138 177503 2457930 0 .cone false (0)) (InternalStep.mk 154008 2457830 0) $
    .split (unitState 5 137 154008 2481325 0 .cone false (0)) (InternalStep.mk 131109 2480823 0) $
    .split (unitState 5 136 131109 2503722 0 .cone false (0)) (InternalStep.mk 108596 2503624 0) $
    .split (unitState 5 135 108596 2526137 0 .cone false (0)) (InternalStep.mk 86562 2526046 0) $
    .split (unitState 5 134 86562 2548080 0 .cone false (0)) (InternalStep.mk 64990 2548036 0) $
    .split (unitState 5 133 64990 2569608 0 .cone false (0)) (InternalStep.mk 43890 2569544 0) $
    .split (unitState 5 132 43890 2590644 0 .cone false (0)) (InternalStep.mk 23265 2590521 0) $
    .split (unitState 5 131 23265 2611146 0 .cone false (0)) (InternalStep.mk 3144 2610822 0) $
    .terminal (unitState 5 130 3144 2630943 0 .cone false (0)) (.paired 2565006 26 65885)
  right :=
    .split (unitState 196 4 65398 2584760 180 .tangent true (0)) (InternalStep.mk 3 257048 0) $
    .split (unitState 196 3 3 322443 180 .cone true (0)) (InternalStep.mk 0 6498 0) $
    .terminal (unitState 196 2 0 6501 0 .cone true (0)) .square

def root_196_2650699 : RootRecord where
  key := ⟨5, 196, 2650699⟩
  split := ⟨false, 2584761, 65938, unitBlocks 185, (729), 0⟩
  left :=
    .split (unitState 5 195 2584761 65383 185 .enhanced false (729)) (InternalStep.mk 2519829 65307 0) $
    .split (unitState 5 194 2519829 130239 185 .cone false (0)) (InternalStep.mk 2456040 130062 0) $
    .split (unitState 5 193 2456040 193851 0 .cone false (0)) (InternalStep.mk 2393200 193193 0) $
    .split (unitState 5 192 2393200 256033 0 .cone false (0)) (InternalStep.mk 2331168 255971 0) $
    .split (unitState 5 191 2331168 318003 0 .cone false (0)) (InternalStep.mk 2270226 317376 0) $
    .split (unitState 5 190 2270226 378318 0 .cone false (0)) (InternalStep.mk 2210118 378106 0) $
    .split (unitState 5 189 2210118 438214 0 .cone false (0)) (InternalStep.mk 2151009 437722 0) $
    .split (unitState 5 188 2151009 496831 0 .cone false (0)) (InternalStep.mk 2092722 496725 0) $
    .split (unitState 5 187 2092722 555012 0 .cone false (0)) (InternalStep.mk 2035495 554307 0) $
    .split (unitState 5 186 2035495 611534 0 .cone false (0)) (InternalStep.mk 1979040 611338 0) $
    .split (unitState 5 185 1979040 667793 0 .cone false (0)) (InternalStep.mk 1923482 667571 0) $
    .split (unitState 5 184 1923482 723129 0 .cone false (0)) (InternalStep.mk 1868750 723126 0) $
    .split (unitState 5 183 1868750 777858 0 .cone false (0)) (InternalStep.mk 1814994 777440 0) $
    .split (unitState 5 182 1814994 831196 0 .cone false (0)) (InternalStep.mk 1762033 831046 0) $
    .split (unitState 5 181 1762033 884007 0 .cone false (0)) (InternalStep.mk 1709907 883929 0) $
    .split (unitState 5 180 1709907 936055 0 .cone false (0)) (InternalStep.mk 1658646 935893 0) $
    .split (unitState 5 179 1658646 987154 0 .cone false (0)) (InternalStep.mk 1608315 986613 0) $
    .split (unitState 5 178 1608315 1036944 0 .cone false (0)) (InternalStep.mk 1558746 1036656 0) $
    .split (unitState 5 177 1558746 1086225 0 .cone false (0)) (InternalStep.mk 1509987 1085963 0) $
    .split (unitState 5 176 1509987 1134722 0 .cone false (0)) (InternalStep.mk 1461988 1134649 0) $
    .split (unitState 5 175 1461988 1182648 0 .cone false (0)) (InternalStep.mk 1414910 1182088 0) $
    .split (unitState 5 174 1414910 1229166 0 .cone false (0)) (InternalStep.mk 1368510 1229050 0) $
    .split (unitState 5 173 1368510 1275450 0 .cone false (0)) (InternalStep.mk 1322931 1275174 0) $
    .split (unitState 5 172 1322931 1320753 0 .cone false (0)) (InternalStep.mk 1278089 1320616 0) $
    .split (unitState 5 171 1278089 1365458 0 .cone false (0)) (InternalStep.mk 1234107 1364936 0) $
    .split (unitState 5 170 1234107 1408918 0 .cone false (0)) (InternalStep.mk 1190799 1408716 0) $
    .split (unitState 5 169 1190799 1452024 0 .cone false (0)) (InternalStep.mk 1148186 1452024 0) $
    .split (unitState 5 168 1148186 1494637 0 .cone false (0)) (InternalStep.mk 1106322 1494590 0) $
    .split (unitState 5 167 1106322 1536454 0 .cone false (0)) (InternalStep.mk 1065293 1535984 0) $
    .split (unitState 5 166 1065293 1577013 0 .cone false (0)) (InternalStep.mk 1024884 1576941 0) $
    .split (unitState 5 165 1024884 1617350 0 .cone false (0)) (InternalStep.mk 985248 1617034 0) $
    .split (unitState 5 164 985248 1656670 0 .cone false (0)) (InternalStep.mk 946239 1656657 0) $
    .split (unitState 5 163 946239 1695666 0 .cone false (0)) (InternalStep.mk 908073 1695064 0) $
    .split (unitState 5 162 908073 1733230 0 .cone false (0)) (InternalStep.mk 870507 1732972 0) $
    .split (unitState 5 161 870507 1770538 0 .cone false (0)) (InternalStep.mk 833658 1770126 0) $
    .split (unitState 5 160 833658 1806975 0 .cone false (0)) (InternalStep.mk 797392 1806909 0) $
    .split (unitState 5 159 797392 1843175 0 .cone false (0)) (InternalStep.mk 761928 1842552 0) $
    .split (unitState 5 158 761928 1878016 0 .cone false (0)) (InternalStep.mk 727037 1877714 0) $
    .split (unitState 5 157 727037 1912605 0 .cone false (0)) (InternalStep.mk 692841 1912107 0) $
    .split (unitState 5 156 692841 1946303 0 .cone false (0)) (InternalStep.mk 659178 1946221 0) $
    .split (unitState 5 155 659178 1979884 0 .cone false (0)) (InternalStep.mk 626231 1979459 0) $
    .split (unitState 5 154 626231 2012406 0 .cone false (0)) (InternalStep.mk 593824 2012306 0) $
    .split (unitState 5 153 593824 2044713 0 .cone false (0)) (InternalStep.mk 562122 2044251 0) $
    .split (unitState 5 152 562122 2075953 0 .cone false (0)) (InternalStep.mk 530936 2075849 0) $
    .split (unitState 5 151 530936 2107035 0 .cone false (0)) (InternalStep.mk 500414 2106670 0) $
    .split (unitState 5 150 500414 2137192 0 .cone false (0)) (InternalStep.mk 470430 2137036 0) $
    .split (unitState 5 149 470430 2167020 0 .cone false (0)) (InternalStep.mk 441040 2166820 0) $
    .split (unitState 5 148 441040 2196210 0 .cone false (0)) (InternalStep.mk 412180 2196190 0) $
    .split (unitState 5 147 412180 2225050 0 .cone false (0)) (InternalStep.mk 383964 2224727 0) $
    .split (unitState 5 146 383964 2252943 0 .cone false (0)) (InternalStep.mk 356240 2252891 0) $
    .split (unitState 5 145 356240 2280615 0 .cone false (0)) (InternalStep.mk 329179 2280125 0) $
    .split (unitState 5 144 329179 2307186 0 .cone false (0)) (InternalStep.mk 302544 2307170 0) $
    .split (unitState 5 143 302544 2333805 0 .cone false (0)) (InternalStep.mk 276562 2333332 0) $
    .split (unitState 5 142 276562 2359314 0 .cone false (0)) (InternalStep.mk 251056 2359058 0) $
    .split (unitState 5 141 251056 2384564 0 .cone false (0)) (InternalStep.mk 226023 2384508 0) $
    .split (unitState 5 140 226023 2409541 0 .cone false (0)) (InternalStep.mk 201523 2409418 0) $
    .split (unitState 5 139 201523 2433918 0 .cone false (0)) (InternalStep.mk 177503 2433910 0) $
    .split (unitState 5 138 177503 2457930 0 .cone false (0)) (InternalStep.mk 154008 2457830 0) $
    .split (unitState 5 137 154008 2481325 0 .cone false (0)) (InternalStep.mk 131109 2480823 0) $
    .split (unitState 5 136 131109 2503722 0 .cone false (0)) (InternalStep.mk 108596 2503624 0) $
    .split (unitState 5 135 108596 2526137 0 .cone false (0)) (InternalStep.mk 86562 2526046 0) $
    .split (unitState 5 134 86562 2548080 0 .cone false (0)) (InternalStep.mk 64990 2548036 0) $
    .split (unitState 5 133 64990 2569608 0 .cone false (0)) (InternalStep.mk 43890 2569544 0) $
    .split (unitState 5 132 43890 2590644 0 .cone false (0)) (InternalStep.mk 23265 2590521 0) $
    .split (unitState 5 131 23265 2611146 0 .cone false (0)) (InternalStep.mk 3144 2610822 0) $
    .terminal (unitState 5 130 3144 2630943 0 .cone false (0)) (.paired 2565006 26 65885)
  right :=
    .split (unitState 196 4 65383 2584761 185 .tangent true (0)) (InternalStep.mk 3 257048 0) $
    .split (unitState 196 3 3 322428 185 .cone true (0)) (InternalStep.mk 0 6498 0) $
    .terminal (unitState 196 2 0 6501 0 .cone true (0)) .square

def root_197_2704192 : RootRecord where
  key := ⟨5, 197, 2704192⟩
  split := ⟨false, 2637256, 66936, unitBlocks 434, (-28), 0⟩
  left :=
    .split (unitState 5 196 2637256 65634 434 .enhanced false (-28)) (InternalStep.mk 2571324 65612 0) $
    .split (unitState 5 195 2571324 131544 434 .cone false (0)) (InternalStep.mk 2506764 131291 0) $
    .split (unitState 5 194 2506764 195851 0 .cone false (0)) (InternalStep.mk 2442848 195623 0) $
    .split (unitState 5 193 2442848 259539 0 .cone false (0)) (InternalStep.mk 2379883 259377 0) $
    .split (unitState 5 192 2379883 322342 0 .cone false (0)) (InternalStep.mk 2317872 322195 0) $
    .split (unitState 5 191 2317872 384206 0 .cone false (0)) (InternalStep.mk 2256856 383872 0) $
    .split (unitState 5 190 2256856 444888 0 .cone false (0)) (InternalStep.mk 2196723 444774 0) $
    .split (unitState 5 189 2196723 504907 0 .cone false (0)) (InternalStep.mk 2137590 504509 0) $
    .split (unitState 5 188 2137590 563642 0 .cone false (0)) (InternalStep.mk 2079280 563626 0) $
    .split (unitState 5 187 2079280 621936 0 .cone false (0)) (InternalStep.mk 2022031 621317 0) $
    .split (unitState 5 186 2022031 678566 0 .cone false (0)) (InternalStep.mk 1965555 678452 0) $
    .split (unitState 5 185 1965555 734928 0 .cone false (0)) (InternalStep.mk 1909977 734784 0) $
    .split (unitState 5 184 1909977 790362 0 .cone false (0)) (InternalStep.mk 1855272 790250 0) $
    .split (unitState 5 183 1855272 844955 0 .cone false (0)) (InternalStep.mk 1801452 844790 0) $
    .split (unitState 5 182 1801452 898610 0 .cone false (0)) (InternalStep.mk 1748474 898526 0) $
    .split (unitState 5 181 1748474 951504 0 .cone false (0)) (InternalStep.mk 1696332 951488 0) $
    .split (unitState 5 180 1696332 1003630 0 .cone false (0)) (InternalStep.mk 1645056 1003526 0) $
    .split (unitState 5 179 1645056 1054802 0 .cone false (0)) (InternalStep.mk 1594711 1054315 0) $
    .split (unitState 5 178 1594711 1104660 0 .cone false (0)) (InternalStep.mk 1545129 1104422 0) $
    .split (unitState 5 177 1545129 1154004 0 .cone false (0)) (InternalStep.mk 1496358 1153788 0) $
    .split (unitState 5 176 1496358 1202559 0 .cone false (0)) (InternalStep.mk 1448348 1202528 0) $
    .split (unitState 5 175 1448348 1250538 0 .cone false (0)) (InternalStep.mk 1401260 1250016 0) $
    .split (unitState 5 174 1401260 1297104 0 .cone false (0)) (InternalStep.mk 1354851 1297022 0) $
    .split (unitState 5 173 1354851 1343431 0 .cone false (0)) (InternalStep.mk 1309264 1343185 0) $
    .split (unitState 5 172 1309264 1388772 0 .cone false (0)) (InternalStep.mk 1264415 1388661 0) $
    .split (unitState 5 171 1264415 1433510 0 .cone false (0)) (InternalStep.mk 1220427 1433010 0) $
    .split (unitState 5 170 1220427 1476998 0 .cone false (0)) (InternalStep.mk 1177114 1476814 0) $
    .split (unitState 5 169 1177114 1520127 0 .cone false (0)) (InternalStep.mk 1134666 1519469 0) $
    .split (unitState 5 168 1134666 1561917 0 .cone false (0)) (InternalStep.mk 1092798 1561884 0) $
    .split (unitState 5 167 1092798 1603752 0 .cone false (0)) (InternalStep.mk 1051766 1603292 0) $
    .split (unitState 5 166 1051766 1644324 0 .cone false (0)) (InternalStep.mk 1011355 1644258 0) $
    .split (unitState 5 165 1011355 1684669 0 .cone false (0)) (InternalStep.mk 971718 1684355 0) $
    .split (unitState 5 164 971718 1723992 0 .cone false (0)) (InternalStep.mk 932709 1723977 0) $
    .split (unitState 5 163 932709 1762986 0 .cone false (0)) (InternalStep.mk 894544 1762378 0) $
    .split (unitState 5 162 894544 1800543 0 .cone false (0)) (InternalStep.mk 856980 1800275 0) $
    .split (unitState 5 161 856980 1837839 0 .cone false (0)) (InternalStep.mk 820134 1837413 0) $
    .split (unitState 5 160 820134 1874259 0 .cone false (0)) (InternalStep.mk 783872 1874175 0) $
    .split (unitState 5 159 783872 1910437 0 .cone false (0)) (InternalStep.mk 748254 1910424 0) $
    .split (unitState 5 158 748254 1946042 0 .cone false (0)) (InternalStep.mk 713291 1946024 0) $
    .split (unitState 5 157 713291 1980987 0 .cone false (0)) (InternalStep.mk 679025 1980765 0) $
    .split (unitState 5 156 679025 2015031 0 .cone false (0)) (InternalStep.mk 645372 2014907 0) $
    .split (unitState 5 155 645372 2048560 0 .cone false (0)) (InternalStep.mk 612436 2048089 0) $
    .split (unitState 5 154 612436 2081025 0 .cone false (0)) (InternalStep.mk 580041 2080875 0) $
    .split (unitState 5 153 580041 2113270 0 .cone false (0)) (InternalStep.mk 548352 2112754 0) $
    .split (unitState 5 152 548352 2144443 0 .cone false (0)) (InternalStep.mk 517142 2144432 0) $
    .split (unitState 5 151 517142 2175642 0 .cone false (0)) (InternalStep.mk 486673 2175064 0) $
    .split (unitState 5 150 486673 2205533 0 .cone false (0)) (InternalStep.mk 456705 2205311 0) $
    .split (unitState 5 149 456705 2235279 0 .cone false (0)) (InternalStep.mk 427332 2235009 0) $
    .split (unitState 5 148 427332 2264382 0 .cone false (0)) (InternalStep.mk 398490 2264288 0) $
    .split (unitState 5 147 398490 2293130 0 .cone false (0)) (InternalStep.mk 370293 2292729 0) $
    .split (unitState 5 146 370293 2320926 0 .cone false (0)) (InternalStep.mk 342589 2320792 0) $
    .split (unitState 5 145 342589 2348496 0 .cone false (0)) (InternalStep.mk 315404 2348496 0) $
    .split (unitState 5 144 315404 2375681 0 .cone false (0)) (InternalStep.mk 288792 2375571 0) $
    .split (unitState 5 143 288792 2402183 0 .cone false (0)) (InternalStep.mk 262691 2402180 0) $
    .split (unitState 5 142 262691 2428281 0 .cone false (0)) (InternalStep.mk 237140 2428201 0) $
    .split (unitState 5 141 237140 2453752 0 .cone false (0)) (InternalStep.mk 212205 2453304 0) $
    .split (unitState 5 140 212205 2478239 0 .cone false (0)) (InternalStep.mk 187698 2478141 0) $
    .split (unitState 5 139 187698 2502648 0 .cone false (0)) (InternalStep.mk 163742 2502383 0) $
    .split (unitState 5 138 163742 2526339 0 .cone false (0)) (InternalStep.mk 140277 2526117 0) $
    .split (unitState 5 137 140277 2549582 0 .cone false (0)) (InternalStep.mk 117272 2549498 0) $
    .split (unitState 5 136 117272 2572503 0 .cone false (0)) (InternalStep.mk 94758 2572406 0) $
    .split (unitState 5 135 94758 2594920 0 .cone false (0)) (InternalStep.mk 72792 2594556 0) $
    .split (unitState 5 134 72792 2616522 0 .cone false (0)) (InternalStep.mk 51255 2616336 0) $
    .split (unitState 5 133 51255 2637873 0 .cone false (0)) (InternalStep.mk 30191 2637663 0) $
    .split (unitState 5 132 30191 2658727 0 .cone false (0)) (InternalStep.mk 9537 2658716 0) $
    .terminal (unitState 5 131 9537 2679370 0 .cone false (0)) (.paired 2637030 0 42340)
  right :=
    .split (unitState 197 4 65634 2637256 434 .tangent true (0)) (InternalStep.mk 0 261414 0) $
    .split (unitState 197 3 0 327048 434 .cone true (0)) (InternalStep.mk 0 6567 0) $
    .terminal (unitState 197 2 0 6567 0 .cone true (0)) .square

def root_197_2704193 : RootRecord where
  key := ⟨5, 197, 2704193⟩
  split := ⟨false, 2637257, 66936, unitBlocks 439, (958), 0⟩
  left :=
    .split (unitState 5 196 2637257 65619 439 .enhanced false (958)) (InternalStep.mk 2571324 65596 0) $
    .split (unitState 5 195 2571324 131529 439 .cone false (0)) (InternalStep.mk 2506764 131291 0) $
    .split (unitState 5 194 2506764 195851 0 .cone false (0)) (InternalStep.mk 2442848 195623 0) $
    .split (unitState 5 193 2442848 259539 0 .cone false (0)) (InternalStep.mk 2379883 259377 0) $
    .split (unitState 5 192 2379883 322342 0 .cone false (0)) (InternalStep.mk 2317872 322195 0) $
    .split (unitState 5 191 2317872 384206 0 .cone false (0)) (InternalStep.mk 2256856 383872 0) $
    .split (unitState 5 190 2256856 444888 0 .cone false (0)) (InternalStep.mk 2196723 444774 0) $
    .split (unitState 5 189 2196723 504907 0 .cone false (0)) (InternalStep.mk 2137590 504509 0) $
    .split (unitState 5 188 2137590 563642 0 .cone false (0)) (InternalStep.mk 2079280 563626 0) $
    .split (unitState 5 187 2079280 621936 0 .cone false (0)) (InternalStep.mk 2022031 621317 0) $
    .split (unitState 5 186 2022031 678566 0 .cone false (0)) (InternalStep.mk 1965555 678452 0) $
    .split (unitState 5 185 1965555 734928 0 .cone false (0)) (InternalStep.mk 1909977 734784 0) $
    .split (unitState 5 184 1909977 790362 0 .cone false (0)) (InternalStep.mk 1855272 790250 0) $
    .split (unitState 5 183 1855272 844955 0 .cone false (0)) (InternalStep.mk 1801452 844790 0) $
    .split (unitState 5 182 1801452 898610 0 .cone false (0)) (InternalStep.mk 1748474 898526 0) $
    .split (unitState 5 181 1748474 951504 0 .cone false (0)) (InternalStep.mk 1696332 951488 0) $
    .split (unitState 5 180 1696332 1003630 0 .cone false (0)) (InternalStep.mk 1645056 1003526 0) $
    .split (unitState 5 179 1645056 1054802 0 .cone false (0)) (InternalStep.mk 1594711 1054315 0) $
    .split (unitState 5 178 1594711 1104660 0 .cone false (0)) (InternalStep.mk 1545129 1104422 0) $
    .split (unitState 5 177 1545129 1154004 0 .cone false (0)) (InternalStep.mk 1496358 1153788 0) $
    .split (unitState 5 176 1496358 1202559 0 .cone false (0)) (InternalStep.mk 1448348 1202528 0) $
    .split (unitState 5 175 1448348 1250538 0 .cone false (0)) (InternalStep.mk 1401260 1250016 0) $
    .split (unitState 5 174 1401260 1297104 0 .cone false (0)) (InternalStep.mk 1354851 1297022 0) $
    .split (unitState 5 173 1354851 1343431 0 .cone false (0)) (InternalStep.mk 1309264 1343185 0) $
    .split (unitState 5 172 1309264 1388772 0 .cone false (0)) (InternalStep.mk 1264415 1388661 0) $
    .split (unitState 5 171 1264415 1433510 0 .cone false (0)) (InternalStep.mk 1220427 1433010 0) $
    .split (unitState 5 170 1220427 1476998 0 .cone false (0)) (InternalStep.mk 1177114 1476814 0) $
    .split (unitState 5 169 1177114 1520127 0 .cone false (0)) (InternalStep.mk 1134666 1519469 0) $
    .split (unitState 5 168 1134666 1561917 0 .cone false (0)) (InternalStep.mk 1092798 1561884 0) $
    .split (unitState 5 167 1092798 1603752 0 .cone false (0)) (InternalStep.mk 1051766 1603292 0) $
    .split (unitState 5 166 1051766 1644324 0 .cone false (0)) (InternalStep.mk 1011355 1644258 0) $
    .split (unitState 5 165 1011355 1684669 0 .cone false (0)) (InternalStep.mk 971718 1684355 0) $
    .split (unitState 5 164 971718 1723992 0 .cone false (0)) (InternalStep.mk 932709 1723977 0) $
    .split (unitState 5 163 932709 1762986 0 .cone false (0)) (InternalStep.mk 894544 1762378 0) $
    .split (unitState 5 162 894544 1800543 0 .cone false (0)) (InternalStep.mk 856980 1800275 0) $
    .split (unitState 5 161 856980 1837839 0 .cone false (0)) (InternalStep.mk 820134 1837413 0) $
    .split (unitState 5 160 820134 1874259 0 .cone false (0)) (InternalStep.mk 783872 1874175 0) $
    .split (unitState 5 159 783872 1910437 0 .cone false (0)) (InternalStep.mk 748254 1910424 0) $
    .split (unitState 5 158 748254 1946042 0 .cone false (0)) (InternalStep.mk 713291 1946024 0) $
    .split (unitState 5 157 713291 1980987 0 .cone false (0)) (InternalStep.mk 679025 1980765 0) $
    .split (unitState 5 156 679025 2015031 0 .cone false (0)) (InternalStep.mk 645372 2014907 0) $
    .split (unitState 5 155 645372 2048560 0 .cone false (0)) (InternalStep.mk 612436 2048089 0) $
    .split (unitState 5 154 612436 2081025 0 .cone false (0)) (InternalStep.mk 580041 2080875 0) $
    .split (unitState 5 153 580041 2113270 0 .cone false (0)) (InternalStep.mk 548352 2112754 0) $
    .split (unitState 5 152 548352 2144443 0 .cone false (0)) (InternalStep.mk 517142 2144432 0) $
    .split (unitState 5 151 517142 2175642 0 .cone false (0)) (InternalStep.mk 486673 2175064 0) $
    .split (unitState 5 150 486673 2205533 0 .cone false (0)) (InternalStep.mk 456705 2205311 0) $
    .split (unitState 5 149 456705 2235279 0 .cone false (0)) (InternalStep.mk 427332 2235009 0) $
    .split (unitState 5 148 427332 2264382 0 .cone false (0)) (InternalStep.mk 398490 2264288 0) $
    .split (unitState 5 147 398490 2293130 0 .cone false (0)) (InternalStep.mk 370293 2292729 0) $
    .split (unitState 5 146 370293 2320926 0 .cone false (0)) (InternalStep.mk 342589 2320792 0) $
    .split (unitState 5 145 342589 2348496 0 .cone false (0)) (InternalStep.mk 315404 2348496 0) $
    .split (unitState 5 144 315404 2375681 0 .cone false (0)) (InternalStep.mk 288792 2375571 0) $
    .split (unitState 5 143 288792 2402183 0 .cone false (0)) (InternalStep.mk 262691 2402180 0) $
    .split (unitState 5 142 262691 2428281 0 .cone false (0)) (InternalStep.mk 237140 2428201 0) $
    .split (unitState 5 141 237140 2453752 0 .cone false (0)) (InternalStep.mk 212205 2453304 0) $
    .split (unitState 5 140 212205 2478239 0 .cone false (0)) (InternalStep.mk 187698 2478141 0) $
    .split (unitState 5 139 187698 2502648 0 .cone false (0)) (InternalStep.mk 163742 2502383 0) $
    .split (unitState 5 138 163742 2526339 0 .cone false (0)) (InternalStep.mk 140277 2526117 0) $
    .split (unitState 5 137 140277 2549582 0 .cone false (0)) (InternalStep.mk 117272 2549498 0) $
    .split (unitState 5 136 117272 2572503 0 .cone false (0)) (InternalStep.mk 94758 2572406 0) $
    .split (unitState 5 135 94758 2594920 0 .cone false (0)) (InternalStep.mk 72792 2594556 0) $
    .split (unitState 5 134 72792 2616522 0 .cone false (0)) (InternalStep.mk 51255 2616336 0) $
    .split (unitState 5 133 51255 2637873 0 .cone false (0)) (InternalStep.mk 30191 2637663 0) $
    .split (unitState 5 132 30191 2658727 0 .cone false (0)) (InternalStep.mk 9537 2658716 0) $
    .terminal (unitState 5 131 9537 2679370 0 .cone false (0)) (.paired 2637030 0 42340)
  right :=
    .split (unitState 197 4 65619 2637257 439 .tangent true (0)) (InternalStep.mk 0 261414 0) $
    .split (unitState 197 3 0 327033 439 .cone true (0)) (InternalStep.mk 0 6567 0) $
    .terminal (unitState 197 2 0 6567 0 .cone true (0)) .square

def root_198_2758491 : RootRecord where
  key := ⟨5, 198, 2758491⟩
  split := ⟨false, 2690547, 67944, unitBlocks 677, (-409), 0⟩
  left :=
    .split (unitState 5 197 2690547 65913 677 .enhanced false (-409)) (InternalStep.mk 2623646 65780 0) $
    .split (unitState 5 196 2623646 132681 677 .cone false (0)) (InternalStep.mk 2558241 132589 0) $
    .split (unitState 5 195 2558241 197994 0 .cone false (0)) (InternalStep.mk 2493309 197918 0) $
    .split (unitState 5 194 2493309 262850 0 .cone false (0)) (InternalStep.mk 2429365 262732 0) $
    .split (unitState 5 193 2429365 326676 0 .cone false (0)) (InternalStep.mk 2366373 326620 0) $
    .split (unitState 5 192 2366373 389612 0 .cone false (0)) (InternalStep.mk 2304336 389567 0) $
    .split (unitState 5 191 2304336 451604 0 .cone false (0)) (InternalStep.mk 2243295 451368 0) $
    .split (unitState 5 190 2243295 512409 0 .cone false (0)) (InternalStep.mk 2183138 512389 0) $
    .split (unitState 5 189 2183138 572546 0 .cone false (0)) (InternalStep.mk 2123982 572238 0) $
    .split (unitState 5 188 2123982 631394 0 .cone false (0)) (InternalStep.mk 2065697 631277 0) $
    .split (unitState 5 187 2065697 689562 0 .cone false (0)) (InternalStep.mk 2008380 689212 0) $
    .split (unitState 5 186 2008380 746529 0 .cone false (0)) (InternalStep.mk 1951884 746493 0) $
    .split (unitState 5 185 1951884 802989 0 .cone false (0)) (InternalStep.mk 1896287 802919 0) $
    .split (unitState 5 184 1896287 858516 0 .cone false (0)) (InternalStep.mk 1841564 858474 0) $
    .split (unitState 5 183 1841564 913197 0 .cone false (0)) (InternalStep.mk 1787727 913098 0) $
    .split (unitState 5 182 1787727 966935 0 .cone false (0)) (InternalStep.mk 1734733 966913 0) $
    .split (unitState 5 181 1734733 1019907 0 .cone false (0)) (InternalStep.mk 1682757 1019229 0) $
    .split (unitState 5 180 1682757 1071205 0 .cone false (0)) (InternalStep.mk 1631466 1071159 0) $
    .split (unitState 5 179 1631466 1122450 0 .cone false (0)) (InternalStep.mk 1581107 1122017 0) $
    .split (unitState 5 178 1581107 1172376 0 .cone false (0)) (InternalStep.mk 1531512 1172188 0) $
    .split (unitState 5 177 1531512 1221783 0 .cone false (0)) (InternalStep.mk 1482729 1221613 0) $
    .split (unitState 5 176 1482729 1270396 0 .cone false (0)) (InternalStep.mk 1434752 1270232 0) $
    .split (unitState 5 175 1434752 1318209 0 .cone false (0)) (InternalStep.mk 1387610 1317900 0) $
    .split (unitState 5 174 1387610 1365042 0 .cone false (0)) (InternalStep.mk 1341192 1364994 0) $
    .split (unitState 5 173 1341192 1411412 0 .cone false (0)) (InternalStep.mk 1295597 1411196 0) $
    .split (unitState 5 172 1295597 1456791 0 .cone false (0)) (InternalStep.mk 1250741 1456706 0) $
    .split (unitState 5 171 1250741 1501562 0 .cone false (0)) (InternalStep.mk 1206747 1501084 0) $
    .split (unitState 5 170 1206747 1545078 0 .cone false (0)) (InternalStep.mk 1163429 1544912 0) $
    .split (unitState 5 169 1163429 1588230 0 .cone false (0)) (InternalStep.mk 1120977 1587586 0) $
    .split (unitState 5 168 1120977 1630038 0 .cone false (0)) (InternalStep.mk 1079106 1630015 0) $
    .split (unitState 5 167 1079106 1671886 0 .cone false (0)) (InternalStep.mk 1038072 1671432 0) $
    .split (unitState 5 166 1038072 1712466 0 .cone false (0)) (InternalStep.mk 997660 1712402 0) $
    .split (unitState 5 165 997660 1752814 0 .cone false (0)) (InternalStep.mk 958023 1752498 0) $
    .split (unitState 5 164 958023 1792135 0 .cone false (0)) (InternalStep.mk 919015 1792114 0) $
    .split (unitState 5 163 919015 1831122 0 .cone false (0)) (InternalStep.mk 880852 1830504 0) $
    .split (unitState 5 162 880852 1868667 0 .cone false (0)) (InternalStep.mk 843291 1868385 0) $
    .split (unitState 5 161 843291 1905946 0 .cone false (0)) (InternalStep.mk 806449 1905502 0) $
    .split (unitState 5 160 806449 1942344 0 .cone false (0)) (InternalStep.mk 770192 1942238 0) $
    .split (unitState 5 159 770192 1978495 0 .cone false (0)) (InternalStep.mk 734580 1978456 0) $
    .split (unitState 5 158 734580 2014068 0 .cone false (0)) (InternalStep.mk 699624 2014020 0) $
    .split (unitState 5 157 699624 2048976 0 .cone false (0)) (InternalStep.mk 665366 2048720 0) $
    .split (unitState 5 156 665366 2082978 0 .cone false (0)) (InternalStep.mk 631683 2082971 0) $
    .split (unitState 5 155 631683 2116654 0 .cone false (0)) (InternalStep.mk 598641 2116602 0) $
    .split (unitState 5 154 598641 2149644 0 .cone false (0)) (InternalStep.mk 566258 2149444 0) $
    .split (unitState 5 153 566258 2181827 0 .cone false (0)) (InternalStep.mk 534582 2181257 0) $
    .split (unitState 5 152 534582 2212933 0 .cone false (0)) (InternalStep.mk 503386 2212864 0) $
    .split (unitState 5 151 503386 2244060 0 .cone false (0)) (InternalStep.mk 472781 2244020 0) $
    .split (unitState 5 150 472781 2274625 0 .cone false (0)) (InternalStep.mk 442830 2274333 0) $
    .split (unitState 5 149 442830 2304284 0 .cone false (0)) (InternalStep.mk 413475 2303940 0) $
    .split (unitState 5 148 413475 2333295 0 .cone false (0)) (InternalStep.mk 384615 2333270 0) $
    .split (unitState 5 147 384615 2362130 0 .cone false (0)) (InternalStep.mk 356328 2362084 0) $
    .split (unitState 5 146 356328 2390371 0 .cone false (0)) (InternalStep.mk 328646 2390147 0) $
    .split (unitState 5 145 328646 2417829 0 .cone false (0)) (InternalStep.mk 301484 2417735 0) $
    .split (unitState 5 144 301484 2444897 0 .cone false (0)) (InternalStep.mk 274860 2444832 0) $
    .split (unitState 5 143 274860 2471456 0 .cone false (0)) (InternalStep.mk 248820 2471208 0) $
    .split (unitState 5 142 248820 2497248 0 .cone false (0)) (InternalStep.mk 223295 2497062 0) $
    .split (unitState 5 141 223295 2522587 0 .cone false (0)) (InternalStep.mk 198387 2522029 0) $
    .split (unitState 5 140 198387 2546937 0 .cone false (0)) (InternalStep.mk 173873 2546864 0) $
    .split (unitState 5 139 173873 2571378 0 .cone false (0)) (InternalStep.mk 149981 2570856 0) $
    .split (unitState 5 138 149981 2594748 0 .cone false (0)) (InternalStep.mk 126477 2594678 0) $
    .split (unitState 5 137 126477 2618182 0 .cone false (0)) (InternalStep.mk 103572 2617698 0) $
    .split (unitState 5 136 103572 2640603 0 .cone false (0)) (InternalStep.mk 81056 2640511 0) $
    .split (unitState 5 135 81056 2663027 0 .cone false (0)) (InternalStep.mk 59022 2662930 0) $
    .split (unitState 5 134 59022 2684964 0 .cone false (0)) (InternalStep.mk 37453 2684902 0) $
    .split (unitState 5 133 37453 2706471 0 .cone false (0)) (InternalStep.mk 16359 2706377 0) $
    .terminal (unitState 5 132 16359 2727471 0 .cone false (0)) (.paired 2710407 0 17064)
  right :=
    .split (unitState 198 4 65913 2690547 677 .tangent true (0)) (InternalStep.mk 4 264790 0) $
    .split (unitState 198 3 4 330699 677 .cone true (0)) (InternalStep.mk 1 6498 0) $
    .terminal (unitState 198 2 1 6501 0 .cone true (0)) .square

def root_198_2758492 : RootRecord where
  key := ⟨5, 198, 2758492⟩
  split := ⟨false, 2690548, 67944, unitBlocks 682, (582), 0⟩
  left :=
    .split (unitState 5 197 2690548 65898 682 .enhanced false (582)) (InternalStep.mk 2623646 65764 0) $
    .split (unitState 5 196 2623646 132666 682 .cone false (0)) (InternalStep.mk 2558241 132589 0) $
    .split (unitState 5 195 2558241 197994 0 .cone false (0)) (InternalStep.mk 2493309 197918 0) $
    .split (unitState 5 194 2493309 262850 0 .cone false (0)) (InternalStep.mk 2429365 262732 0) $
    .split (unitState 5 193 2429365 326676 0 .cone false (0)) (InternalStep.mk 2366373 326620 0) $
    .split (unitState 5 192 2366373 389612 0 .cone false (0)) (InternalStep.mk 2304336 389567 0) $
    .split (unitState 5 191 2304336 451604 0 .cone false (0)) (InternalStep.mk 2243295 451368 0) $
    .split (unitState 5 190 2243295 512409 0 .cone false (0)) (InternalStep.mk 2183138 512389 0) $
    .split (unitState 5 189 2183138 572546 0 .cone false (0)) (InternalStep.mk 2123982 572238 0) $
    .split (unitState 5 188 2123982 631394 0 .cone false (0)) (InternalStep.mk 2065697 631277 0) $
    .split (unitState 5 187 2065697 689562 0 .cone false (0)) (InternalStep.mk 2008380 689212 0) $
    .split (unitState 5 186 2008380 746529 0 .cone false (0)) (InternalStep.mk 1951884 746493 0) $
    .split (unitState 5 185 1951884 802989 0 .cone false (0)) (InternalStep.mk 1896287 802919 0) $
    .split (unitState 5 184 1896287 858516 0 .cone false (0)) (InternalStep.mk 1841564 858474 0) $
    .split (unitState 5 183 1841564 913197 0 .cone false (0)) (InternalStep.mk 1787727 913098 0) $
    .split (unitState 5 182 1787727 966935 0 .cone false (0)) (InternalStep.mk 1734733 966913 0) $
    .split (unitState 5 181 1734733 1019907 0 .cone false (0)) (InternalStep.mk 1682757 1019229 0) $
    .split (unitState 5 180 1682757 1071205 0 .cone false (0)) (InternalStep.mk 1631466 1071159 0) $
    .split (unitState 5 179 1631466 1122450 0 .cone false (0)) (InternalStep.mk 1581107 1122017 0) $
    .split (unitState 5 178 1581107 1172376 0 .cone false (0)) (InternalStep.mk 1531512 1172188 0) $
    .split (unitState 5 177 1531512 1221783 0 .cone false (0)) (InternalStep.mk 1482729 1221613 0) $
    .split (unitState 5 176 1482729 1270396 0 .cone false (0)) (InternalStep.mk 1434752 1270232 0) $
    .split (unitState 5 175 1434752 1318209 0 .cone false (0)) (InternalStep.mk 1387610 1317900 0) $
    .split (unitState 5 174 1387610 1365042 0 .cone false (0)) (InternalStep.mk 1341192 1364994 0) $
    .split (unitState 5 173 1341192 1411412 0 .cone false (0)) (InternalStep.mk 1295597 1411196 0) $
    .split (unitState 5 172 1295597 1456791 0 .cone false (0)) (InternalStep.mk 1250741 1456706 0) $
    .split (unitState 5 171 1250741 1501562 0 .cone false (0)) (InternalStep.mk 1206747 1501084 0) $
    .split (unitState 5 170 1206747 1545078 0 .cone false (0)) (InternalStep.mk 1163429 1544912 0) $
    .split (unitState 5 169 1163429 1588230 0 .cone false (0)) (InternalStep.mk 1120977 1587586 0) $
    .split (unitState 5 168 1120977 1630038 0 .cone false (0)) (InternalStep.mk 1079106 1630015 0) $
    .split (unitState 5 167 1079106 1671886 0 .cone false (0)) (InternalStep.mk 1038072 1671432 0) $
    .split (unitState 5 166 1038072 1712466 0 .cone false (0)) (InternalStep.mk 997660 1712402 0) $
    .split (unitState 5 165 997660 1752814 0 .cone false (0)) (InternalStep.mk 958023 1752498 0) $
    .split (unitState 5 164 958023 1792135 0 .cone false (0)) (InternalStep.mk 919015 1792114 0) $
    .split (unitState 5 163 919015 1831122 0 .cone false (0)) (InternalStep.mk 880852 1830504 0) $
    .split (unitState 5 162 880852 1868667 0 .cone false (0)) (InternalStep.mk 843291 1868385 0) $
    .split (unitState 5 161 843291 1905946 0 .cone false (0)) (InternalStep.mk 806449 1905502 0) $
    .split (unitState 5 160 806449 1942344 0 .cone false (0)) (InternalStep.mk 770192 1942238 0) $
    .split (unitState 5 159 770192 1978495 0 .cone false (0)) (InternalStep.mk 734580 1978456 0) $
    .split (unitState 5 158 734580 2014068 0 .cone false (0)) (InternalStep.mk 699624 2014020 0) $
    .split (unitState 5 157 699624 2048976 0 .cone false (0)) (InternalStep.mk 665366 2048720 0) $
    .split (unitState 5 156 665366 2082978 0 .cone false (0)) (InternalStep.mk 631683 2082971 0) $
    .split (unitState 5 155 631683 2116654 0 .cone false (0)) (InternalStep.mk 598641 2116602 0) $
    .split (unitState 5 154 598641 2149644 0 .cone false (0)) (InternalStep.mk 566258 2149444 0) $
    .split (unitState 5 153 566258 2181827 0 .cone false (0)) (InternalStep.mk 534582 2181257 0) $
    .split (unitState 5 152 534582 2212933 0 .cone false (0)) (InternalStep.mk 503386 2212864 0) $
    .split (unitState 5 151 503386 2244060 0 .cone false (0)) (InternalStep.mk 472781 2244020 0) $
    .split (unitState 5 150 472781 2274625 0 .cone false (0)) (InternalStep.mk 442830 2274333 0) $
    .split (unitState 5 149 442830 2304284 0 .cone false (0)) (InternalStep.mk 413475 2303940 0) $
    .split (unitState 5 148 413475 2333295 0 .cone false (0)) (InternalStep.mk 384615 2333270 0) $
    .split (unitState 5 147 384615 2362130 0 .cone false (0)) (InternalStep.mk 356328 2362084 0) $
    .split (unitState 5 146 356328 2390371 0 .cone false (0)) (InternalStep.mk 328646 2390147 0) $
    .split (unitState 5 145 328646 2417829 0 .cone false (0)) (InternalStep.mk 301484 2417735 0) $
    .split (unitState 5 144 301484 2444897 0 .cone false (0)) (InternalStep.mk 274860 2444832 0) $
    .split (unitState 5 143 274860 2471456 0 .cone false (0)) (InternalStep.mk 248820 2471208 0) $
    .split (unitState 5 142 248820 2497248 0 .cone false (0)) (InternalStep.mk 223295 2497062 0) $
    .split (unitState 5 141 223295 2522587 0 .cone false (0)) (InternalStep.mk 198387 2522029 0) $
    .split (unitState 5 140 198387 2546937 0 .cone false (0)) (InternalStep.mk 173873 2546864 0) $
    .split (unitState 5 139 173873 2571378 0 .cone false (0)) (InternalStep.mk 149981 2570856 0) $
    .split (unitState 5 138 149981 2594748 0 .cone false (0)) (InternalStep.mk 126477 2594678 0) $
    .split (unitState 5 137 126477 2618182 0 .cone false (0)) (InternalStep.mk 103572 2617698 0) $
    .split (unitState 5 136 103572 2640603 0 .cone false (0)) (InternalStep.mk 81056 2640511 0) $
    .split (unitState 5 135 81056 2663027 0 .cone false (0)) (InternalStep.mk 59022 2662930 0) $
    .split (unitState 5 134 59022 2684964 0 .cone false (0)) (InternalStep.mk 37453 2684902 0) $
    .split (unitState 5 133 37453 2706471 0 .cone false (0)) (InternalStep.mk 16359 2706377 0) $
    .terminal (unitState 5 132 16359 2727471 0 .cone false (0)) (.paired 2710407 0 17064)
  right :=
    .split (unitState 198 4 65898 2690548 682 .tangent true (0)) (InternalStep.mk 4 264790 0) $
    .split (unitState 198 3 4 330684 682 .cone true (0)) (InternalStep.mk 1 6498 0) $
    .terminal (unitState 198 2 1 6501 0 .cone true (0)) .square

def root_199_2813604 : RootRecord where
  key := ⟨5, 199, 2813604⟩
  split := ⟨false, 2744643, 68961, unitBlocks 82, (-456), 0⟩
  left :=
    .split (unitState 5 198 2744643 68715 82 .enhanced false (-456)) (InternalStep.mk 2676762 68469 0) $
    .split (unitState 5 197 2676762 136350 82 .cone false (0)) (InternalStep.mk 2610053 135692 0) $
    .split (unitState 5 196 2610053 202401 0 .cone false (0)) (InternalStep.mk 2544129 202342 0) $
    .split (unitState 5 195 2544129 268266 0 .cone false (0)) (InternalStep.mk 2479269 267902 0) $
    .split (unitState 5 194 2479269 332762 0 .cone false (0)) (InternalStep.mk 2415300 332742 0) $
    .split (unitState 5 193 2415300 396711 0 .cone false (0)) (InternalStep.mk 2352477 395981 0) $
    .split (unitState 5 192 2352477 458804 0 .cone false (0)) (InternalStep.mk 2290464 458662 0) $
    .split (unitState 5 191 2290464 520675 0 .cone false (0)) (InternalStep.mk 2229543 519960 0) $
    .split (unitState 5 190 2229543 580881 0 .cone false (0)) (InternalStep.mk 2169458 580573 0) $
    .split (unitState 5 189 2169458 640658 0 .cone false (0)) (InternalStep.mk 2110374 640062 0) $
    .split (unitState 5 188 2110374 699146 0 .cone false (0)) (InternalStep.mk 2052067 699115 0) $
    .split (unitState 5 187 2052067 757422 0 .cone false (0)) (InternalStep.mk 1994729 757154 0) $
    .split (unitState 5 186 1994729 814492 0 .cone false (0)) (InternalStep.mk 1938306 814164 0) $
    .split (unitState 5 185 1938306 870587 0 .cone false (0)) (InternalStep.mk 1882782 870225 0) $
    .split (unitState 5 184 1882782 925749 0 .cone false (0)) (InternalStep.mk 1828086 925598 0) $
    .split (unitState 5 183 1828086 980294 0 .cone false (0)) (InternalStep.mk 1774368 979720 0) $
    .split (unitState 5 182 1774368 1033438 0 .cone false (0)) (InternalStep.mk 1721447 1033124 0) $
    .split (unitState 5 181 1721447 1086045 0 .cone false (0)) (InternalStep.mk 1669363 1085795 0) $
    .split (unitState 5 180 1669363 1137879 0 .cone false (0)) (InternalStep.mk 1618101 1137716 0) $
    .split (unitState 5 179 1618101 1188978 0 .cone false (0)) (InternalStep.mk 1567682 1188782 0) $
    .split (unitState 5 178 1567682 1239201 0 .cone false (0)) (InternalStep.mk 1518073 1239067 0) $
    .split (unitState 5 177 1518073 1288676 0 .cone false (0)) (InternalStep.mk 1469277 1288556 0) $
    .split (unitState 5 176 1469277 1337352 0 .cone false (0)) (InternalStep.mk 1421288 1337234 0) $
    .split (unitState 5 175 1421288 1385223 0 .cone false (0)) (InternalStep.mk 1374135 1384956 0) $
    .split (unitState 5 174 1374135 1432109 0 .cone false (0)) (InternalStep.mk 1327707 1432099 0) $
    .split (unitState 5 173 1327707 1478527 0 .cone false (0)) (InternalStep.mk 1282103 1478345 0) $
    .split (unitState 5 172 1282103 1523949 0 .cone false (0)) (InternalStep.mk 1237239 1523894 0) $
    .split (unitState 5 171 1237239 1568758 0 .cone false (0)) (InternalStep.mk 1193238 1568306 0) $
    .split (unitState 5 170 1193238 1612307 0 .cone false (0)) (InternalStep.mk 1149914 1612163 0) $
    .split (unitState 5 169 1149914 1655487 0 .cone false (0)) (InternalStep.mk 1107457 1654861 0) $
    .split (unitState 5 168 1107457 1697318 0 .cone false (0)) (InternalStep.mk 1065582 1697309 0) $
    .split (unitState 5 167 1065582 1739184 0 .cone false (0)) (InternalStep.mk 1024545 1738740 0) $
    .split (unitState 5 166 1024545 1779777 0 .cone false (0)) (InternalStep.mk 984131 1779719 0) $
    .split (unitState 5 165 984131 1820133 0 .cone false (0)) (InternalStep.mk 944493 1819819 0) $
    .split (unitState 5 164 944493 1859457 0 .cone false (0)) (InternalStep.mk 905485 1859434 0) $
    .split (unitState 5 163 905485 1898442 0 .cone false (0)) (InternalStep.mk 867323 1897818 0) $
    .split (unitState 5 162 867323 1935980 0 .cone false (0)) (InternalStep.mk 829764 1935688 0) $
    .split (unitState 5 161 829764 1973247 0 .cone false (0)) (InternalStep.mk 792925 1972789 0) $
    .split (unitState 5 160 792925 2009628 0 .cone false (0)) (InternalStep.mk 756672 2009504 0) $
    .split (unitState 5 159 756672 2045757 0 .cone false (0)) (InternalStep.mk 721065 2045696 0) $
    .split (unitState 5 158 721065 2081303 0 .cone false (0)) (InternalStep.mk 686115 2081229 0) $
    .split (unitState 5 157 686115 2116179 0 .cone false (0)) (InternalStep.mk 651864 2115893 0) $
    .split (unitState 5 156 651864 2150144 0 .cone false (0)) (InternalStep.mk 618189 2150103 0) $
    .split (unitState 5 155 618189 2183778 0 .cone false (0)) (InternalStep.mk 585156 2183688 0) $
    .split (unitState 5 154 585156 2216721 0 .cone false (0)) (InternalStep.mk 552783 2216479 0) $
    .split (unitState 5 153 552783 2248852 0 .cone false (0)) (InternalStep.mk 520965 2248844 0) $
    .split (unitState 5 152 520965 2280662 0 .cone false (0)) (InternalStep.mk 489782 2280539 0) $
    .split (unitState 5 151 489782 2311722 0 .cone false (0)) (InternalStep.mk 459191 2311624 0) $
    .split (unitState 5 150 459191 2342215 0 .cone false (0)) (InternalStep.mk 429180 2342159 0) $
    .split (unitState 5 149 429180 2372170 0 .cone false (0)) (InternalStep.mk 399767 2372054 0) $
    .split (unitState 5 148 399767 2401467 0 .cone false (0)) (InternalStep.mk 370925 2401368 0) $
    .split (unitState 5 147 370925 2430210 0 .cone false (0)) (InternalStep.mk 342657 2430086 0) $
    .split (unitState 5 146 342657 2458354 0 .cone false (0)) (InternalStep.mk 314922 2458338 0) $
    .split (unitState 5 145 314922 2486073 0 .cone false (0)) (InternalStep.mk 287854 2485603 0) $
    .split (unitState 5 144 287854 2512671 0 .cone false (0)) (InternalStep.mk 261216 2512659 0) $
    .split (unitState 5 143 261216 2539297 0 .cone false (0)) (InternalStep.mk 235235 2538812 0) $
    .split (unitState 5 142 235235 2564793 0 .cone false (0)) (InternalStep.mk 209663 2564791 0) $
    .split (unitState 5 141 209663 2590363 0 .cone false (0)) (InternalStep.mk 184710 2589981 0) $
    .split (unitState 5 140 184710 2614934 0 .cone false (0)) (InternalStep.mk 160188 2614890 0) $
    .split (unitState 5 139 160188 2639412 0 .cone false (0)) (InternalStep.mk 136220 2639189 0) $
    .split (unitState 5 138 136220 2663157 0 .cone false (0)) (InternalStep.mk 112746 2662965 0) $
    .split (unitState 5 137 112746 2686439 0 .cone false (0)) (InternalStep.mk 89735 2686373 0) $
    .split (unitState 5 136 89735 2709384 0 .cone false (0)) (InternalStep.mk 67218 2709293 0) $
    .split (unitState 5 135 67218 2731810 0 .cone false (0)) (InternalStep.mk 45252 2731440 0) $
    .split (unitState 5 134 45252 2753406 0 .cone false (0)) (InternalStep.mk 23718 2753202 0) $
    .split (unitState 5 133 23718 2774736 0 .cone false (0)) (InternalStep.mk 2660 2774496 0) $
    .terminal (unitState 5 132 2660 2795554 0 .cone false (0)) (.paired 2724106 0 71448)
  right :=
    .split (unitState 199 4 68715 2744643 82 .tangent true (0)) (InternalStep.mk 0 269389 0) $
    .split (unitState 199 3 0 338104 82 .cone true (0)) (InternalStep.mk 0 6700 0) $
    .terminal (unitState 199 2 0 6700 0 .cone true (0)) .square

def records30 : List RootRecord := [root_195_2598003, root_196_2650698, root_196_2650699, root_197_2704192, root_197_2704193, root_198_2758491, root_198_2758492, root_199_2813604]

set_option maxHeartbeats 6000000 in
private theorem records30_checked_impl : records30.all RootRecord.degreeFiveChecked = true := by decide +kernel

theorem records30_checked : records30.all RootRecord.degreeFiveChecked = true := records30_checked_impl

end
end BDD.GeneralDegree.DegreeFive.Bridge
