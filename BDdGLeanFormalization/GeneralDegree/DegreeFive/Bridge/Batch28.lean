module

public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Support

import all Mathlib.Data.List.Sort

namespace BDD.GeneralDegree.DegreeFive.Bridge

@[expose] public section
open UnitTransfer

set_option maxRecDepth 8192

def root_187_2204199 : RootRecord where
  key := ⟨5, 187, 2204199⟩
  split := ⟨false, 2146797, 57402, unitBlocks 738, (216), 0⟩
  left :=
    .split (unitState 5 186 2146797 55188 738 .enhanced false (216)) (InternalStep.mk 2090361 54932 0) $
    .split (unitState 5 185 2090361 111368 738 .cone false (0)) (InternalStep.mk 2035407 110970 0) $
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
    .split (unitState 187 4 55188 2146797 738 .tangent true (0)) (InternalStep.mk 0 223893 0) $
    .split (unitState 187 3 0 279081 738 .cone true (0)) (InternalStep.mk 0 5922 0) $
    .terminal (unitState 187 2 0 5922 0 .cone true (0)) .square

def root_188_2250797 : RootRecord where
  key := ⟨5, 188, 2250797⟩
  split := ⟨false, 2192486, 58311, unitBlocks 133, (-551), 0⟩
  left :=
    .split (unitState 5 187 2192486 57912 133 .enhanced false (-551)) (InternalStep.mk 2135166 57592 0) $
    .split (unitState 5 186 2135166 114912 133 .cone false (0)) (InternalStep.mk 2078829 114657 0) $
    .split (unitState 5 185 2078829 170994 0 .cone false (0)) (InternalStep.mk 2023382 170342 0) $
    .split (unitState 5 184 2023382 225789 0 .cone false (0)) (InternalStep.mk 1968662 225750 0) $
    .split (unitState 5 183 1968662 280470 0 .cone false (0)) (InternalStep.mk 1914912 280040 0) $
    .split (unitState 5 182 1914912 333790 0 .cone false (0)) (InternalStep.mk 1861951 333652 0) $
    .split (unitState 5 181 1861951 386613 0 .cone false (0)) (InternalStep.mk 1809819 386571 0) $
    .split (unitState 5 180 1809819 438703 0 .cone false (0)) (InternalStep.mk 1758546 438601 0) $
    .split (unitState 5 179 1758546 489874 0 .cone false (0)) (InternalStep.mk 1708197 489417 0) $
    .split (unitState 5 178 1708197 539766 0 .cone false (0)) (InternalStep.mk 1658604 539586 0) $
    .split (unitState 5 177 1658604 589179 0 .cone false (0)) (InternalStep.mk 1609815 589049 0) $
    .split (unitState 5 176 1609815 637838 0 .cone false (0)) (InternalStep.mk 1561824 637746 0) $
    .split (unitState 5 175 1561824 685737 0 .cone false (0)) (InternalStep.mk 1514660 685532 0) $
    .split (unitState 5 174 1514660 732696 0 .cone false (0)) (InternalStep.mk 1468299 732438 0) $
    .split (unitState 5 173 1468299 778799 0 .cone false (0)) (InternalStep.mk 1422752 778409 0) $
    .split (unitState 5 172 1422752 823956 0 .cone false (0)) (InternalStep.mk 1377892 823904 0) $
    .split (unitState 5 171 1377892 868764 0 .cone false (0)) (InternalStep.mk 1333800 868693 0) $
    .split (unitState 5 170 1333800 912785 0 .cone false (0)) (InternalStep.mk 1290504 912549 0) $
    .split (unitState 5 169 1290504 955845 0 .cone false (0)) (InternalStep.mk 1247896 955839 0) $
    .split (unitState 5 168 1247896 998447 0 .cone false (0)) (InternalStep.mk 1206030 998422 0) $
    .split (unitState 5 167 1206030 1040288 0 .cone false (0)) (InternalStep.mk 1164992 1039868 0) $
    .split (unitState 5 166 1164992 1080906 0 .cone false (0)) (InternalStep.mk 1124650 1080582 0) $
    .split (unitState 5 165 1124650 1120924 0 .cone false (0)) (InternalStep.mk 1085073 1120388 0) $
    .split (unitState 5 164 1085073 1159965 0 .cone false (0)) (InternalStep.mk 1046074 1159927 0) $
    .split (unitState 5 163 1046074 1198926 0 .cone false (0)) (InternalStep.mk 1007829 1198653 0) $
    .split (unitState 5 162 1007829 1236898 0 .cone false (0)) (InternalStep.mk 970218 1236834 0) $
    .split (unitState 5 161 970218 1274445 0 .cone false (0)) (InternalStep.mk 933317 1274255 0) $
    .split (unitState 5 160 933317 1311156 0 .cone false (0)) (InternalStep.mk 897072 1311022 0) $
    .split (unitState 5 159 897072 1347267 0 .cone false (0)) (InternalStep.mk 861462 1347240 0) $
    .split (unitState 5 158 861462 1382850 0 .cone false (0)) (InternalStep.mk 826577 1382540 0) $
    .split (unitState 5 157 826577 1417425 0 .cone false (0)) (InternalStep.mk 792379 1416951 0) $
    .split (unitState 5 156 792379 1451149 0 .cone false (0)) (InternalStep.mk 758706 1451123 0) $
    .split (unitState 5 155 758706 1484796 0 .cone false (0)) (InternalStep.mk 725741 1484459 0) $
    .split (unitState 5 154 725741 1517424 0 .cone false (0)) (InternalStep.mk 693385 1517138 0) $
    .split (unitState 5 153 693385 1549494 0 .cone false (0)) (InternalStep.mk 661572 1549490 0) $
    .split (unitState 5 152 661572 1581303 0 .cone false (0)) (InternalStep.mk 630382 1581232 0) $
    .split (unitState 5 151 630382 1612422 0 .cone false (0)) (InternalStep.mk 599923 1611824 0) $
    .split (unitState 5 150 599923 1642283 0 .cone false (0)) (InternalStep.mk 569955 1642081 0) $
    .split (unitState 5 149 569955 1672049 0 .cone false (0)) (InternalStep.mk 540572 1671839 0) $
    .split (unitState 5 148 540572 1701222 0 .cone false (0)) (InternalStep.mk 511747 1701081 0) $
    .split (unitState 5 147 511747 1729906 0 .cone false (0)) (InternalStep.mk 483483 1729792 0) $
    .split (unitState 5 146 483483 1758056 0 .cone false (0)) (InternalStep.mk 455812 1757812 0) $
    .split (unitState 5 145 455812 1785483 0 .cone false (0)) (InternalStep.mk 428649 1785417 0) $
    .split (unitState 5 144 428649 1812580 0 .cone false (0)) (InternalStep.mk 402048 1812448 0) $
    .split (unitState 5 143 402048 1839049 0 .cone false (0)) (InternalStep.mk 376090 1838500 0) $
    .split (unitState 5 142 376090 1864458 0 .cone false (0)) (InternalStep.mk 350527 1864448 0) $
    .split (unitState 5 141 350527 1890011 0 .cone false (0)) (InternalStep.mk 325569 1889677 0) $
    .split (unitState 5 140 325569 1914635 0 .cone false (0)) (InternalStep.mk 301063 1914556 0) $
    .split (unitState 5 139 301063 1939062 0 .cone false (0)) (InternalStep.mk 277166 1938586 0) $
    .split (unitState 5 138 277166 1962483 0 .cone false (0)) (InternalStep.mk 253713 1962237 0) $
    .split (unitState 5 137 253713 1985690 0 .cone false (0)) (InternalStep.mk 230708 1985630 0) $
    .split (unitState 5 136 230708 2008635 0 .cone false (0)) (InternalStep.mk 208182 2008610 0) $
    .split (unitState 5 135 208182 2031136 0 .cone false (0)) (InternalStep.mk 186192 2030892 0) $
    .split (unitState 5 134 186192 2052882 0 .cone false (0)) (InternalStep.mk 164619 2052864 0) $
    .split (unitState 5 133 164619 2074437 0 .cone false (0)) (InternalStep.mk 143640 2073915 0) $
    .split (unitState 5 132 143640 2094894 0 .cone false (0)) (InternalStep.mk 122991 2094889 0) $
    .split (unitState 5 131 122991 2115538 0 .cone false (0)) (InternalStep.mk 102835 2115376 0) $
    .split (unitState 5 130 102835 2135532 0 .cone false (0)) (InternalStep.mk 83096 2135488 0) $
    .split (unitState 5 129 83096 2155227 0 .cone false (0)) (InternalStep.mk 63855 2154953 0) $
    .split (unitState 5 128 63855 2174194 0 .cone false (0)) (InternalStep.mk 44992 2174140 0) $
    .split (unitState 5 127 44992 2193003 0 .cone false (0)) (InternalStep.mk 26543 2193000 0) $
    .split (unitState 5 126 26543 2211449 0 .cone false (0)) (InternalStep.mk 8568 2211233 0) $
    .terminal (unitState 5 125 8568 2229208 0 .cone false (0)) (.paired 2193307 25 35851)
  right :=
    .split (unitState 188 4 57912 2192486 133 .tangent true (0)) (InternalStep.mk 3 227052 0) $
    .split (unitState 188 3 3 284961 133 .cone true (0)) (InternalStep.mk 0 5982 0) $
    .terminal (unitState 188 2 0 5985 0 .cone true (0)) .square

def root_188_2250798 : RootRecord where
  key := ⟨5, 188, 2250798⟩
  split := ⟨false, 2192487, 58311, unitBlocks 138, (390), 0⟩
  left :=
    .split (unitState 5 187 2192487 57897 138 .enhanced false (390)) (InternalStep.mk 2135166 57576 0) $
    .split (unitState 5 186 2135166 114897 138 .cone false (0)) (InternalStep.mk 2078829 114657 0) $
    .split (unitState 5 185 2078829 170994 0 .cone false (0)) (InternalStep.mk 2023382 170342 0) $
    .split (unitState 5 184 2023382 225789 0 .cone false (0)) (InternalStep.mk 1968662 225750 0) $
    .split (unitState 5 183 1968662 280470 0 .cone false (0)) (InternalStep.mk 1914912 280040 0) $
    .split (unitState 5 182 1914912 333790 0 .cone false (0)) (InternalStep.mk 1861951 333652 0) $
    .split (unitState 5 181 1861951 386613 0 .cone false (0)) (InternalStep.mk 1809819 386571 0) $
    .split (unitState 5 180 1809819 438703 0 .cone false (0)) (InternalStep.mk 1758546 438601 0) $
    .split (unitState 5 179 1758546 489874 0 .cone false (0)) (InternalStep.mk 1708197 489417 0) $
    .split (unitState 5 178 1708197 539766 0 .cone false (0)) (InternalStep.mk 1658604 539586 0) $
    .split (unitState 5 177 1658604 589179 0 .cone false (0)) (InternalStep.mk 1609815 589049 0) $
    .split (unitState 5 176 1609815 637838 0 .cone false (0)) (InternalStep.mk 1561824 637746 0) $
    .split (unitState 5 175 1561824 685737 0 .cone false (0)) (InternalStep.mk 1514660 685532 0) $
    .split (unitState 5 174 1514660 732696 0 .cone false (0)) (InternalStep.mk 1468299 732438 0) $
    .split (unitState 5 173 1468299 778799 0 .cone false (0)) (InternalStep.mk 1422752 778409 0) $
    .split (unitState 5 172 1422752 823956 0 .cone false (0)) (InternalStep.mk 1377892 823904 0) $
    .split (unitState 5 171 1377892 868764 0 .cone false (0)) (InternalStep.mk 1333800 868693 0) $
    .split (unitState 5 170 1333800 912785 0 .cone false (0)) (InternalStep.mk 1290504 912549 0) $
    .split (unitState 5 169 1290504 955845 0 .cone false (0)) (InternalStep.mk 1247896 955839 0) $
    .split (unitState 5 168 1247896 998447 0 .cone false (0)) (InternalStep.mk 1206030 998422 0) $
    .split (unitState 5 167 1206030 1040288 0 .cone false (0)) (InternalStep.mk 1164992 1039868 0) $
    .split (unitState 5 166 1164992 1080906 0 .cone false (0)) (InternalStep.mk 1124650 1080582 0) $
    .split (unitState 5 165 1124650 1120924 0 .cone false (0)) (InternalStep.mk 1085073 1120388 0) $
    .split (unitState 5 164 1085073 1159965 0 .cone false (0)) (InternalStep.mk 1046074 1159927 0) $
    .split (unitState 5 163 1046074 1198926 0 .cone false (0)) (InternalStep.mk 1007829 1198653 0) $
    .split (unitState 5 162 1007829 1236898 0 .cone false (0)) (InternalStep.mk 970218 1236834 0) $
    .split (unitState 5 161 970218 1274445 0 .cone false (0)) (InternalStep.mk 933317 1274255 0) $
    .split (unitState 5 160 933317 1311156 0 .cone false (0)) (InternalStep.mk 897072 1311022 0) $
    .split (unitState 5 159 897072 1347267 0 .cone false (0)) (InternalStep.mk 861462 1347240 0) $
    .split (unitState 5 158 861462 1382850 0 .cone false (0)) (InternalStep.mk 826577 1382540 0) $
    .split (unitState 5 157 826577 1417425 0 .cone false (0)) (InternalStep.mk 792379 1416951 0) $
    .split (unitState 5 156 792379 1451149 0 .cone false (0)) (InternalStep.mk 758706 1451123 0) $
    .split (unitState 5 155 758706 1484796 0 .cone false (0)) (InternalStep.mk 725741 1484459 0) $
    .split (unitState 5 154 725741 1517424 0 .cone false (0)) (InternalStep.mk 693385 1517138 0) $
    .split (unitState 5 153 693385 1549494 0 .cone false (0)) (InternalStep.mk 661572 1549490 0) $
    .split (unitState 5 152 661572 1581303 0 .cone false (0)) (InternalStep.mk 630382 1581232 0) $
    .split (unitState 5 151 630382 1612422 0 .cone false (0)) (InternalStep.mk 599923 1611824 0) $
    .split (unitState 5 150 599923 1642283 0 .cone false (0)) (InternalStep.mk 569955 1642081 0) $
    .split (unitState 5 149 569955 1672049 0 .cone false (0)) (InternalStep.mk 540572 1671839 0) $
    .split (unitState 5 148 540572 1701222 0 .cone false (0)) (InternalStep.mk 511747 1701081 0) $
    .split (unitState 5 147 511747 1729906 0 .cone false (0)) (InternalStep.mk 483483 1729792 0) $
    .split (unitState 5 146 483483 1758056 0 .cone false (0)) (InternalStep.mk 455812 1757812 0) $
    .split (unitState 5 145 455812 1785483 0 .cone false (0)) (InternalStep.mk 428649 1785417 0) $
    .split (unitState 5 144 428649 1812580 0 .cone false (0)) (InternalStep.mk 402048 1812448 0) $
    .split (unitState 5 143 402048 1839049 0 .cone false (0)) (InternalStep.mk 376090 1838500 0) $
    .split (unitState 5 142 376090 1864458 0 .cone false (0)) (InternalStep.mk 350527 1864448 0) $
    .split (unitState 5 141 350527 1890011 0 .cone false (0)) (InternalStep.mk 325569 1889677 0) $
    .split (unitState 5 140 325569 1914635 0 .cone false (0)) (InternalStep.mk 301063 1914556 0) $
    .split (unitState 5 139 301063 1939062 0 .cone false (0)) (InternalStep.mk 277166 1938586 0) $
    .split (unitState 5 138 277166 1962483 0 .cone false (0)) (InternalStep.mk 253713 1962237 0) $
    .split (unitState 5 137 253713 1985690 0 .cone false (0)) (InternalStep.mk 230708 1985630 0) $
    .split (unitState 5 136 230708 2008635 0 .cone false (0)) (InternalStep.mk 208182 2008610 0) $
    .split (unitState 5 135 208182 2031136 0 .cone false (0)) (InternalStep.mk 186192 2030892 0) $
    .split (unitState 5 134 186192 2052882 0 .cone false (0)) (InternalStep.mk 164619 2052864 0) $
    .split (unitState 5 133 164619 2074437 0 .cone false (0)) (InternalStep.mk 143640 2073915 0) $
    .split (unitState 5 132 143640 2094894 0 .cone false (0)) (InternalStep.mk 122991 2094889 0) $
    .split (unitState 5 131 122991 2115538 0 .cone false (0)) (InternalStep.mk 102835 2115376 0) $
    .split (unitState 5 130 102835 2135532 0 .cone false (0)) (InternalStep.mk 83096 2135488 0) $
    .split (unitState 5 129 83096 2155227 0 .cone false (0)) (InternalStep.mk 63855 2154953 0) $
    .split (unitState 5 128 63855 2174194 0 .cone false (0)) (InternalStep.mk 44992 2174140 0) $
    .split (unitState 5 127 44992 2193003 0 .cone false (0)) (InternalStep.mk 26543 2193000 0) $
    .split (unitState 5 126 26543 2211449 0 .cone false (0)) (InternalStep.mk 8568 2211233 0) $
    .terminal (unitState 5 125 8568 2229208 0 .cone false (0)) (.paired 2193307 25 35851)
  right :=
    .split (unitState 188 4 57897 2192487 138 .tangent true (0)) (InternalStep.mk 3 227052 0) $
    .split (unitState 188 3 3 284946 138 .cone true (0)) (InternalStep.mk 0 5982 0) $
    .terminal (unitState 188 2 0 5985 0 .cone true (0)) .square

def root_189_2298131 : RootRecord where
  key := ⟨5, 189, 2298131⟩
  split := ⟨false, 2238900, 59231, unitBlocks 607, (-362), 0⟩
  left :=
    .split (unitState 5 188 2238900 57410 607 .enhanced false (-362)) (InternalStep.mk 2180612 57323 0) $
    .split (unitState 5 187 2180612 115611 607 .cone false (0)) (InternalStep.mk 2123759 115249 0) $
    .split (unitState 5 186 2123759 172102 0 .cone false (0)) (InternalStep.mk 2067297 171944 0) $
    .split (unitState 5 185 2067297 228406 0 .cone false (0)) (InternalStep.mk 2011727 228242 0) $
    .split (unitState 5 184 2011727 283812 0 .cone false (0)) (InternalStep.mk 1957024 283704 0) $
    .split (unitState 5 183 1957024 338407 0 .cone false (0)) (InternalStep.mk 1903200 338270 0) $
    .split (unitState 5 182 1903200 392094 0 .cone false (0)) (InternalStep.mk 1850212 392062 0) $
    .split (unitState 5 181 1850212 445050 0 .cone false (0)) (InternalStep.mk 1798235 444390 0) $
    .split (unitState 5 180 1798235 496367 0 .cone false (0)) (InternalStep.mk 1746936 496367 0) $
    .split (unitState 5 179 1746936 547666 0 .cone false (0)) (InternalStep.mk 1696562 547307 0) $
    .split (unitState 5 178 1696562 597681 0 .cone false (0)) (InternalStep.mk 1646945 597595 0) $
    .split (unitState 5 177 1646945 647212 0 .cone false (0)) (InternalStep.mk 1598133 647172 0) $
    .split (unitState 5 176 1598133 695984 0 .cone false (0)) (InternalStep.mk 1550120 695978 0) $
    .split (unitState 5 175 1550120 743991 0 .cone false (0)) (InternalStep.mk 1502935 743868 0) $
    .split (unitState 5 174 1502935 791053 0 .cone false (0)) (InternalStep.mk 1456554 790873 0) $
    .split (unitState 5 173 1456554 837254 0 .cone false (0)) (InternalStep.mk 1410988 836938 0) $
    .split (unitState 5 172 1410988 882504 0 .cone false (0)) (InternalStep.mk 1366153 882351 0) $
    .split (unitState 5 171 1366153 927186 0 .cone false (0)) (InternalStep.mk 1322172 926672 0) $
    .split (unitState 5 170 1322172 970653 0 .cone false (0)) (InternalStep.mk 1278859 970483 0) $
    .split (unitState 5 169 1278859 1013796 0 .cone false (0)) (InternalStep.mk 1236404 1013180 0) $
    .split (unitState 5 168 1236404 1055635 0 .cone false (0)) (InternalStep.mk 1194564 1055505 0) $
    .split (unitState 5 167 1194564 1097345 0 .cone false (0)) (InternalStep.mk 1153469 1097150 0) $
    .split (unitState 5 166 1153469 1138245 0 .cone false (0)) (InternalStep.mk 1113113 1137975 0) $
    .split (unitState 5 165 1113113 1178331 0 .cone false (0)) (InternalStep.mk 1073523 1177845 0) $
    .split (unitState 5 164 1073523 1217435 0 .cone false (0)) (InternalStep.mk 1034553 1217280 0) $
    .split (unitState 5 163 1034553 1256250 0 .cone false (0)) (InternalStep.mk 996256 1256182 0) $
    .split (unitState 5 162 996256 1294479 0 .cone false (0)) (InternalStep.mk 958635 1294453 0) $
    .split (unitState 5 161 958635 1332074 0 .cone false (0)) (InternalStep.mk 921725 1331918 0) $
    .split (unitState 5 160 921725 1368828 0 .cone false (0)) (InternalStep.mk 885472 1368724 0) $
    .split (unitState 5 159 885472 1404977 0 .cone false (0)) (InternalStep.mk 849855 1404976 0) $
    .split (unitState 5 158 849855 1440593 0 .cone false (0)) (InternalStep.mk 814964 1440305 0) $
    .split (unitState 5 157 814964 1475196 0 .cone false (0)) (InternalStep.mk 780761 1474740 0) $
    .split (unitState 5 156 780761 1508943 0 .cone false (0)) (InternalStep.mk 747084 1508931 0) $
    .split (unitState 5 155 747084 1542608 0 .cone false (0)) (InternalStep.mk 714116 1542281 0) $
    .split (unitState 5 154 714116 1575249 0 .cone false (0)) (InternalStep.mk 681758 1574969 0) $
    .split (unitState 5 153 681758 1607327 0 .cone false (0)) (InternalStep.mk 649944 1607325 0) $
    .split (unitState 5 152 649944 1639139 0 .cone false (0)) (InternalStep.mk 618754 1639066 0) $
    .split (unitState 5 151 618754 1670256 0 .cone false (0)) (InternalStep.mk 588145 1670252 0) $
    .split (unitState 5 150 588145 1700861 0 .cone false (0)) (InternalStep.mk 558180 1700645 0) $
    .split (unitState 5 149 558180 1730610 0 .cone false (0)) (InternalStep.mk 528801 1730382 0) $
    .split (unitState 5 148 528801 1759761 0 .cone false (0)) (InternalStep.mk 499944 1759745 0) $
    .split (unitState 5 147 499944 1788602 0 .cone false (0)) (InternalStep.mk 471723 1788315 0) $
    .split (unitState 5 146 471723 1816536 0 .cone false (0)) (InternalStep.mk 444059 1816262 0) $
    .split (unitState 5 145 444059 1843926 0 .cone false (0)) (InternalStep.mk 416904 1843826 0) $
    .split (unitState 5 144 416904 1870981 0 .cone false (0)) (InternalStep.mk 390276 1870954 0) $
    .split (unitState 5 143 390276 1897582 0 .cone false (0)) (InternalStep.mk 364221 1897416 0) $
    .split (unitState 5 142 364221 1923471 0 .cone false (0)) (InternalStep.mk 338670 1923411 0) $
    .split (unitState 5 141 338670 1948962 0 .cone false (0)) (InternalStep.mk 313725 1948574 0) $
    .split (unitState 5 140 313725 1973519 0 .cone false (0)) (InternalStep.mk 289233 1973382 0) $
    .split (unitState 5 139 289233 1997874 0 .cone false (0)) (InternalStep.mk 265351 1997336 0) $
    .split (unitState 5 138 265351 2021218 0 .cone false (0)) (InternalStep.mk 241845 2021180 0) $
    .split (unitState 5 137 241845 2044686 0 .cone false (0)) (InternalStep.mk 218926 2044282 0) $
    .split (unitState 5 136 218926 2067201 0 .cone false (0)) (InternalStep.mk 196418 2067102 0) $
    .split (unitState 5 135 196418 2089610 0 .cone false (0)) (InternalStep.mk 174447 2089288 0) $
    .split (unitState 5 134 174447 2111259 0 .cone false (0)) (InternalStep.mk 152894 2111159 0) $
    .split (unitState 5 133 152894 2132712 0 .cone false (0)) (InternalStep.mk 131803 2132632 0) $
    .split (unitState 5 132 131803 2153723 0 .cone false (0)) (InternalStep.mk 111177 2153624 0) $
    .split (unitState 5 131 111177 2174250 0 .cone false (0)) (InternalStep.mk 91045 2173990 0) $
    .split (unitState 5 130 91045 2194122 0 .cone false (0)) (InternalStep.mk 71331 2193976 0) $
    .split (unitState 5 129 71331 2213690 0 .cone false (0)) (InternalStep.mk 52116 2213310 0) $
    .split (unitState 5 128 52116 2232525 0 .cone false (0)) (InternalStep.mk 33248 2232488 0) $
    .split (unitState 5 127 33248 2251356 0 .cone false (0)) (InternalStep.mk 14859 2251112 0) $
    .terminal (unitState 5 126 14859 2269501 0 .cone false (0)) (.paired 2256917 0 12584)
  right :=
    .split (unitState 189 4 57410 2238900 607 .tangent true (0)) (InternalStep.mk 1 230948 0) $
    .split (unitState 189 3 1 288357 607 .cone true (0)) (InternalStep.mk 1 5922 0) $
    .terminal (unitState 189 2 1 5922 0 .cone true (0)) .square

def root_189_2298132 : RootRecord where
  key := ⟨5, 189, 2298132⟩
  split := ⟨false, 2238901, 59231, unitBlocks 612, (584), 0⟩
  left :=
    .split (unitState 5 188 2238901 57395 612 .enhanced false (584)) (InternalStep.mk 2180612 57307 0) $
    .split (unitState 5 187 2180612 115596 612 .cone false (0)) (InternalStep.mk 2123759 115249 0) $
    .split (unitState 5 186 2123759 172102 0 .cone false (0)) (InternalStep.mk 2067297 171944 0) $
    .split (unitState 5 185 2067297 228406 0 .cone false (0)) (InternalStep.mk 2011727 228242 0) $
    .split (unitState 5 184 2011727 283812 0 .cone false (0)) (InternalStep.mk 1957024 283704 0) $
    .split (unitState 5 183 1957024 338407 0 .cone false (0)) (InternalStep.mk 1903200 338270 0) $
    .split (unitState 5 182 1903200 392094 0 .cone false (0)) (InternalStep.mk 1850212 392062 0) $
    .split (unitState 5 181 1850212 445050 0 .cone false (0)) (InternalStep.mk 1798235 444390 0) $
    .split (unitState 5 180 1798235 496367 0 .cone false (0)) (InternalStep.mk 1746936 496367 0) $
    .split (unitState 5 179 1746936 547666 0 .cone false (0)) (InternalStep.mk 1696562 547307 0) $
    .split (unitState 5 178 1696562 597681 0 .cone false (0)) (InternalStep.mk 1646945 597595 0) $
    .split (unitState 5 177 1646945 647212 0 .cone false (0)) (InternalStep.mk 1598133 647172 0) $
    .split (unitState 5 176 1598133 695984 0 .cone false (0)) (InternalStep.mk 1550120 695978 0) $
    .split (unitState 5 175 1550120 743991 0 .cone false (0)) (InternalStep.mk 1502935 743868 0) $
    .split (unitState 5 174 1502935 791053 0 .cone false (0)) (InternalStep.mk 1456554 790873 0) $
    .split (unitState 5 173 1456554 837254 0 .cone false (0)) (InternalStep.mk 1410988 836938 0) $
    .split (unitState 5 172 1410988 882504 0 .cone false (0)) (InternalStep.mk 1366153 882351 0) $
    .split (unitState 5 171 1366153 927186 0 .cone false (0)) (InternalStep.mk 1322172 926672 0) $
    .split (unitState 5 170 1322172 970653 0 .cone false (0)) (InternalStep.mk 1278859 970483 0) $
    .split (unitState 5 169 1278859 1013796 0 .cone false (0)) (InternalStep.mk 1236404 1013180 0) $
    .split (unitState 5 168 1236404 1055635 0 .cone false (0)) (InternalStep.mk 1194564 1055505 0) $
    .split (unitState 5 167 1194564 1097345 0 .cone false (0)) (InternalStep.mk 1153469 1097150 0) $
    .split (unitState 5 166 1153469 1138245 0 .cone false (0)) (InternalStep.mk 1113113 1137975 0) $
    .split (unitState 5 165 1113113 1178331 0 .cone false (0)) (InternalStep.mk 1073523 1177845 0) $
    .split (unitState 5 164 1073523 1217435 0 .cone false (0)) (InternalStep.mk 1034553 1217280 0) $
    .split (unitState 5 163 1034553 1256250 0 .cone false (0)) (InternalStep.mk 996256 1256182 0) $
    .split (unitState 5 162 996256 1294479 0 .cone false (0)) (InternalStep.mk 958635 1294453 0) $
    .split (unitState 5 161 958635 1332074 0 .cone false (0)) (InternalStep.mk 921725 1331918 0) $
    .split (unitState 5 160 921725 1368828 0 .cone false (0)) (InternalStep.mk 885472 1368724 0) $
    .split (unitState 5 159 885472 1404977 0 .cone false (0)) (InternalStep.mk 849855 1404976 0) $
    .split (unitState 5 158 849855 1440593 0 .cone false (0)) (InternalStep.mk 814964 1440305 0) $
    .split (unitState 5 157 814964 1475196 0 .cone false (0)) (InternalStep.mk 780761 1474740 0) $
    .split (unitState 5 156 780761 1508943 0 .cone false (0)) (InternalStep.mk 747084 1508931 0) $
    .split (unitState 5 155 747084 1542608 0 .cone false (0)) (InternalStep.mk 714116 1542281 0) $
    .split (unitState 5 154 714116 1575249 0 .cone false (0)) (InternalStep.mk 681758 1574969 0) $
    .split (unitState 5 153 681758 1607327 0 .cone false (0)) (InternalStep.mk 649944 1607325 0) $
    .split (unitState 5 152 649944 1639139 0 .cone false (0)) (InternalStep.mk 618754 1639066 0) $
    .split (unitState 5 151 618754 1670256 0 .cone false (0)) (InternalStep.mk 588145 1670252 0) $
    .split (unitState 5 150 588145 1700861 0 .cone false (0)) (InternalStep.mk 558180 1700645 0) $
    .split (unitState 5 149 558180 1730610 0 .cone false (0)) (InternalStep.mk 528801 1730382 0) $
    .split (unitState 5 148 528801 1759761 0 .cone false (0)) (InternalStep.mk 499944 1759745 0) $
    .split (unitState 5 147 499944 1788602 0 .cone false (0)) (InternalStep.mk 471723 1788315 0) $
    .split (unitState 5 146 471723 1816536 0 .cone false (0)) (InternalStep.mk 444059 1816262 0) $
    .split (unitState 5 145 444059 1843926 0 .cone false (0)) (InternalStep.mk 416904 1843826 0) $
    .split (unitState 5 144 416904 1870981 0 .cone false (0)) (InternalStep.mk 390276 1870954 0) $
    .split (unitState 5 143 390276 1897582 0 .cone false (0)) (InternalStep.mk 364221 1897416 0) $
    .split (unitState 5 142 364221 1923471 0 .cone false (0)) (InternalStep.mk 338670 1923411 0) $
    .split (unitState 5 141 338670 1948962 0 .cone false (0)) (InternalStep.mk 313725 1948574 0) $
    .split (unitState 5 140 313725 1973519 0 .cone false (0)) (InternalStep.mk 289233 1973382 0) $
    .split (unitState 5 139 289233 1997874 0 .cone false (0)) (InternalStep.mk 265351 1997336 0) $
    .split (unitState 5 138 265351 2021218 0 .cone false (0)) (InternalStep.mk 241845 2021180 0) $
    .split (unitState 5 137 241845 2044686 0 .cone false (0)) (InternalStep.mk 218926 2044282 0) $
    .split (unitState 5 136 218926 2067201 0 .cone false (0)) (InternalStep.mk 196418 2067102 0) $
    .split (unitState 5 135 196418 2089610 0 .cone false (0)) (InternalStep.mk 174447 2089288 0) $
    .split (unitState 5 134 174447 2111259 0 .cone false (0)) (InternalStep.mk 152894 2111159 0) $
    .split (unitState 5 133 152894 2132712 0 .cone false (0)) (InternalStep.mk 131803 2132632 0) $
    .split (unitState 5 132 131803 2153723 0 .cone false (0)) (InternalStep.mk 111177 2153624 0) $
    .split (unitState 5 131 111177 2174250 0 .cone false (0)) (InternalStep.mk 91045 2173990 0) $
    .split (unitState 5 130 91045 2194122 0 .cone false (0)) (InternalStep.mk 71331 2193976 0) $
    .split (unitState 5 129 71331 2213690 0 .cone false (0)) (InternalStep.mk 52116 2213310 0) $
    .split (unitState 5 128 52116 2232525 0 .cone false (0)) (InternalStep.mk 33248 2232488 0) $
    .split (unitState 5 127 33248 2251356 0 .cone false (0)) (InternalStep.mk 14859 2251112 0) $
    .terminal (unitState 5 126 14859 2269501 0 .cone false (0)) (.paired 2256917 0 12584)
  right :=
    .split (unitState 189 4 57395 2238901 612 .tangent true (0)) (InternalStep.mk 1 230948 0) $
    .split (unitState 189 3 1 288342 612 .cone true (0)) (InternalStep.mk 1 5922 0) $
    .terminal (unitState 189 2 1 5922 0 .cone true (0)) .square

def root_190_2346207 : RootRecord where
  key := ⟨5, 190, 2346207⟩
  split := ⟨false, 2286047, 60160, unitBlocks 619, (-807), 0⟩
  left :=
    .split (unitState 5 189 2286047 58303 619 .enhanced false (-807)) (InternalStep.mk 2226987 57632 0) $
    .split (unitState 5 188 2226987 116692 619 .cone false (0)) (InternalStep.mk 2169144 116685 0) $
    .split (unitState 5 187 2169144 174528 0 .cone false (0)) (InternalStep.mk 2111791 174333 0) $
    .split (unitState 5 186 2111791 231686 0 .cone false (0)) (InternalStep.mk 2055300 231642 0) $
    .split (unitState 5 185 2055300 288133 0 .cone false (0)) (InternalStep.mk 1999702 288079 0) $
    .split (unitState 5 184 1999702 343677 0 .cone false (0)) (InternalStep.mk 1944972 343675 0) $
    .split (unitState 5 183 1944972 398405 0 .cone false (0)) (InternalStep.mk 1891122 398370 0) $
    .split (unitState 5 182 1891122 452220 0 .cone false (0)) (InternalStep.mk 1838200 451924 0) $
    .split (unitState 5 181 1838200 504846 0 .cone false (0)) (InternalStep.mk 1786108 504642 0) $
    .split (unitState 5 180 1786108 556734 0 .cone false (0)) (InternalStep.mk 1734831 556645 0) $
    .split (unitState 5 179 1734831 607922 0 .cone false (0)) (InternalStep.mk 1684390 607828 0) $
    .split (unitState 5 178 1684390 658269 0 .cone false (0)) (InternalStep.mk 1634752 658265 0) $
    .split (unitState 5 177 1634752 707903 0 .cone false (0)) (InternalStep.mk 1586097 707237 0) $
    .split (unitState 5 176 1586097 755892 0 .cone false (0)) (InternalStep.mk 1538108 755789 0) $
    .split (unitState 5 175 1538108 803778 0 .cone false (0)) (InternalStep.mk 1491035 803208 0) $
    .split (unitState 5 174 1491035 850281 0 .cone false (0)) (InternalStep.mk 1444635 850175 0) $
    .split (unitState 5 173 1444635 896575 0 .cone false (0)) (InternalStep.mk 1399051 896329 0) $
    .split (unitState 5 172 1399051 941913 0 .cone false (0)) (InternalStep.mk 1354199 941826 0) $
    .split (unitState 5 171 1354199 986678 0 .cone false (0)) (InternalStep.mk 1310202 986226 0) $
    .split (unitState 5 170 1310202 1030223 0 .cone false (0)) (InternalStep.mk 1266874 1030111 0) $
    .split (unitState 5 169 1266874 1073439 0 .cone false (0)) (InternalStep.mk 1224405 1072877 0) $
    .split (unitState 5 168 1224405 1115346 0 .cone false (0)) (InternalStep.mk 1182552 1115266 0) $
    .split (unitState 5 167 1182552 1157119 0 .cone false (0)) (InternalStep.mk 1141445 1156970 0) $
    .split (unitState 5 166 1141445 1198077 0 .cone false (0)) (InternalStep.mk 1101078 1197849 0) $
    .split (unitState 5 165 1101078 1238216 0 .cone false (0)) (InternalStep.mk 1061478 1237768 0) $
    .split (unitState 5 164 1061478 1277368 0 .cone false (0)) (InternalStep.mk 1022499 1277247 0) $
    .split (unitState 5 163 1022499 1316226 0 .cone false (0)) (InternalStep.mk 984194 1316188 0) $
    .split (unitState 5 162 984194 1354493 0 .cone false (0)) (InternalStep.mk 946566 1354493 0) $
    .split (unitState 5 161 946566 1392121 0 .cone false (0)) (InternalStep.mk 909650 1391987 0) $
    .split (unitState 5 160 909650 1428903 0 .cone false (0)) (InternalStep.mk 873392 1428817 0) $
    .split (unitState 5 159 873392 1465075 0 .cone false (0)) (InternalStep.mk 837930 1464456 0) $
    .split (unitState 5 158 837930 1499918 0 .cone false (0)) (InternalStep.mk 803035 1499644 0) $
    .split (unitState 5 157 803035 1534539 0 .cone false (0)) (InternalStep.mk 768829 1534093 0) $
    .split (unitState 5 156 768829 1568299 0 .cone false (0)) (InternalStep.mk 735150 1568293 0) $
    .split (unitState 5 155 735150 1601972 0 .cone false (0)) (InternalStep.mk 702181 1601647 0) $
    .split (unitState 5 154 702181 1634616 0 .cone false (0)) (InternalStep.mk 669823 1634334 0) $
    .split (unitState 5 153 669823 1666692 0 .cone false (0)) (InternalStep.mk 638010 1666684 0) $
    .split (unitState 5 152 638010 1698497 0 .cone false (0)) (InternalStep.mk 606822 1698414 0) $
    .split (unitState 5 151 606822 1729602 0 .cone false (0)) (InternalStep.mk 576216 1729584 0) $
    .split (unitState 5 150 576216 1760190 0 .cone false (0)) (InternalStep.mk 546255 1759956 0) $
    .split (unitState 5 149 546255 1789917 0 .cone false (0)) (InternalStep.mk 516881 1789667 0) $
    .split (unitState 5 148 516881 1819041 0 .cone false (0)) (InternalStep.mk 488030 1818999 0) $
    .split (unitState 5 147 488030 1847850 0 .cone false (0)) (InternalStep.mk 459816 1847533 0) $
    .split (unitState 5 146 459816 1875747 0 .cone false (0)) (InternalStep.mk 432087 1875729 0) $
    .split (unitState 5 145 432087 1903458 0 .cone false (0)) (InternalStep.mk 405014 1903030 0) $
    .split (unitState 5 144 405014 1930103 0 .cone false (0)) (InternalStep.mk 378396 1930034 0) $
    .split (unitState 5 143 378396 1956652 0 .cone false (0)) (InternalStep.mk 352352 1956440 0) $
    .split (unitState 5 142 352352 1982484 0 .cone false (0)) (InternalStep.mk 326813 1982374 0) $
    .split (unitState 5 141 326813 2007913 0 .cone false (0)) (InternalStep.mk 301881 2007471 0) $
    .split (unitState 5 140 301881 2032403 0 .cone false (0)) (InternalStep.mk 277368 2032347 0) $
    .split (unitState 5 139 277368 2056860 0 .cone false (0)) (InternalStep.mk 253397 2056673 0) $
    .split (unitState 5 138 253397 2080644 0 .cone false (0)) (InternalStep.mk 229908 2080536 0) $
    .split (unitState 5 137 229908 2104025 0 .cone false (0)) (InternalStep.mk 207007 2103547 0) $
    .split (unitState 5 136 207007 2126448 0 .cone false (0)) (InternalStep.mk 184484 2126406 0) $
    .split (unitState 5 135 184484 2148929 0 .cone false (0)) (InternalStep.mk 162432 2148926 0) $
    .split (unitState 5 134 162432 2170978 0 .cone false (0)) (InternalStep.mk 140901 2170788 0) $
    .split (unitState 5 133 140901 2192319 0 .cone false (0)) (InternalStep.mk 119833 2192145 0) $
    .split (unitState 5 132 119833 2213213 0 .cone false (0)) (InternalStep.mk 99198 2213147 0) $
    .split (unitState 5 131 99198 2233782 0 .cone false (0)) (InternalStep.mk 79124 2233289 0) $
    .split (unitState 5 130 79124 2253363 0 .cone false (0)) (InternalStep.mk 59436 2253111 0) $
    .split (unitState 5 129 59436 2272799 0 .cone false (0)) (InternalStep.mk 40248 2272309 0) $
    .split (unitState 5 128 40248 2291497 0 .cone false (0)) (InternalStep.mk 21376 2291473 0) $
    .split (unitState 5 127 21376 2310345 0 .cone false (0)) (InternalStep.mk 3048 2309856 0) $
    .terminal (unitState 5 126 3048 2328184 0 .cone false (0)) (.paired 2268728 0 59456)
  right :=
    .split (unitState 190 4 58303 2286047 619 .tangent true (0)) (InternalStep.mk 0 234744 0) $
    .split (unitState 190 3 0 293047 619 .cone true (0)) (InternalStep.mk 0 6112 0) $
    .terminal (unitState 190 2 0 6112 0 .cone true (0)) .square

def root_190_2346208 : RootRecord where
  key := ⟨5, 190, 2346208⟩
  split := ⟨false, 2286048, 60160, unitBlocks 624, (144), 0⟩
  left :=
    .split (unitState 5 189 2286048 58288 624 .enhanced false (144)) (InternalStep.mk 2226987 57616 0) $
    .split (unitState 5 188 2226987 116677 624 .cone false (0)) (InternalStep.mk 2169191 116498 0) $
    .split (unitState 5 187 2169191 174294 0 .cone false (0)) (InternalStep.mk 2111791 174286 0) $
    .split (unitState 5 186 2111791 231686 0 .cone false (0)) (InternalStep.mk 2055300 231642 0) $
    .split (unitState 5 185 2055300 288133 0 .cone false (0)) (InternalStep.mk 1999702 288079 0) $
    .split (unitState 5 184 1999702 343677 0 .cone false (0)) (InternalStep.mk 1944972 343675 0) $
    .split (unitState 5 183 1944972 398405 0 .cone false (0)) (InternalStep.mk 1891122 398370 0) $
    .split (unitState 5 182 1891122 452220 0 .cone false (0)) (InternalStep.mk 1838200 451924 0) $
    .split (unitState 5 181 1838200 504846 0 .cone false (0)) (InternalStep.mk 1786108 504642 0) $
    .split (unitState 5 180 1786108 556734 0 .cone false (0)) (InternalStep.mk 1734831 556645 0) $
    .split (unitState 5 179 1734831 607922 0 .cone false (0)) (InternalStep.mk 1684390 607828 0) $
    .split (unitState 5 178 1684390 658269 0 .cone false (0)) (InternalStep.mk 1634752 658265 0) $
    .split (unitState 5 177 1634752 707903 0 .cone false (0)) (InternalStep.mk 1586097 707237 0) $
    .split (unitState 5 176 1586097 755892 0 .cone false (0)) (InternalStep.mk 1538108 755789 0) $
    .split (unitState 5 175 1538108 803778 0 .cone false (0)) (InternalStep.mk 1491035 803208 0) $
    .split (unitState 5 174 1491035 850281 0 .cone false (0)) (InternalStep.mk 1444635 850175 0) $
    .split (unitState 5 173 1444635 896575 0 .cone false (0)) (InternalStep.mk 1399051 896329 0) $
    .split (unitState 5 172 1399051 941913 0 .cone false (0)) (InternalStep.mk 1354199 941826 0) $
    .split (unitState 5 171 1354199 986678 0 .cone false (0)) (InternalStep.mk 1310202 986226 0) $
    .split (unitState 5 170 1310202 1030223 0 .cone false (0)) (InternalStep.mk 1266874 1030111 0) $
    .split (unitState 5 169 1266874 1073439 0 .cone false (0)) (InternalStep.mk 1224405 1072877 0) $
    .split (unitState 5 168 1224405 1115346 0 .cone false (0)) (InternalStep.mk 1182552 1115266 0) $
    .split (unitState 5 167 1182552 1157119 0 .cone false (0)) (InternalStep.mk 1141445 1156970 0) $
    .split (unitState 5 166 1141445 1198077 0 .cone false (0)) (InternalStep.mk 1101078 1197849 0) $
    .split (unitState 5 165 1101078 1238216 0 .cone false (0)) (InternalStep.mk 1061478 1237768 0) $
    .split (unitState 5 164 1061478 1277368 0 .cone false (0)) (InternalStep.mk 1022499 1277247 0) $
    .split (unitState 5 163 1022499 1316226 0 .cone false (0)) (InternalStep.mk 984194 1316188 0) $
    .split (unitState 5 162 984194 1354493 0 .cone false (0)) (InternalStep.mk 946566 1354493 0) $
    .split (unitState 5 161 946566 1392121 0 .cone false (0)) (InternalStep.mk 909650 1391987 0) $
    .split (unitState 5 160 909650 1428903 0 .cone false (0)) (InternalStep.mk 873392 1428817 0) $
    .split (unitState 5 159 873392 1465075 0 .cone false (0)) (InternalStep.mk 837930 1464456 0) $
    .split (unitState 5 158 837930 1499918 0 .cone false (0)) (InternalStep.mk 803035 1499644 0) $
    .split (unitState 5 157 803035 1534539 0 .cone false (0)) (InternalStep.mk 768829 1534093 0) $
    .split (unitState 5 156 768829 1568299 0 .cone false (0)) (InternalStep.mk 735150 1568293 0) $
    .split (unitState 5 155 735150 1601972 0 .cone false (0)) (InternalStep.mk 702181 1601647 0) $
    .split (unitState 5 154 702181 1634616 0 .cone false (0)) (InternalStep.mk 669823 1634334 0) $
    .split (unitState 5 153 669823 1666692 0 .cone false (0)) (InternalStep.mk 638010 1666684 0) $
    .split (unitState 5 152 638010 1698497 0 .cone false (0)) (InternalStep.mk 606822 1698414 0) $
    .split (unitState 5 151 606822 1729602 0 .cone false (0)) (InternalStep.mk 576216 1729584 0) $
    .split (unitState 5 150 576216 1760190 0 .cone false (0)) (InternalStep.mk 546255 1759956 0) $
    .split (unitState 5 149 546255 1789917 0 .cone false (0)) (InternalStep.mk 516881 1789667 0) $
    .split (unitState 5 148 516881 1819041 0 .cone false (0)) (InternalStep.mk 488030 1818999 0) $
    .split (unitState 5 147 488030 1847850 0 .cone false (0)) (InternalStep.mk 459816 1847533 0) $
    .split (unitState 5 146 459816 1875747 0 .cone false (0)) (InternalStep.mk 432087 1875729 0) $
    .split (unitState 5 145 432087 1903458 0 .cone false (0)) (InternalStep.mk 405014 1903030 0) $
    .split (unitState 5 144 405014 1930103 0 .cone false (0)) (InternalStep.mk 378396 1930034 0) $
    .split (unitState 5 143 378396 1956652 0 .cone false (0)) (InternalStep.mk 352352 1956440 0) $
    .split (unitState 5 142 352352 1982484 0 .cone false (0)) (InternalStep.mk 326813 1982374 0) $
    .split (unitState 5 141 326813 2007913 0 .cone false (0)) (InternalStep.mk 301881 2007471 0) $
    .split (unitState 5 140 301881 2032403 0 .cone false (0)) (InternalStep.mk 277368 2032347 0) $
    .split (unitState 5 139 277368 2056860 0 .cone false (0)) (InternalStep.mk 253397 2056673 0) $
    .split (unitState 5 138 253397 2080644 0 .cone false (0)) (InternalStep.mk 229908 2080536 0) $
    .split (unitState 5 137 229908 2104025 0 .cone false (0)) (InternalStep.mk 207007 2103547 0) $
    .split (unitState 5 136 207007 2126448 0 .cone false (0)) (InternalStep.mk 184484 2126406 0) $
    .split (unitState 5 135 184484 2148929 0 .cone false (0)) (InternalStep.mk 162432 2148926 0) $
    .split (unitState 5 134 162432 2170978 0 .cone false (0)) (InternalStep.mk 140901 2170788 0) $
    .split (unitState 5 133 140901 2192319 0 .cone false (0)) (InternalStep.mk 119833 2192145 0) $
    .split (unitState 5 132 119833 2213213 0 .cone false (0)) (InternalStep.mk 99198 2213147 0) $
    .split (unitState 5 131 99198 2233782 0 .cone false (0)) (InternalStep.mk 79124 2233289 0) $
    .split (unitState 5 130 79124 2253363 0 .cone false (0)) (InternalStep.mk 59436 2253111 0) $
    .split (unitState 5 129 59436 2272799 0 .cone false (0)) (InternalStep.mk 40248 2272309 0) $
    .split (unitState 5 128 40248 2291497 0 .cone false (0)) (InternalStep.mk 21376 2291473 0) $
    .split (unitState 5 127 21376 2310345 0 .cone false (0)) (InternalStep.mk 3048 2309856 0) $
    .terminal (unitState 5 126 3048 2328184 0 .cone false (0)) (.paired 2268728 0 59456)
  right :=
    .split (unitState 190 4 58288 2286048 624 .tangent true (0)) (InternalStep.mk 0 234744 0) $
    .split (unitState 190 3 0 293032 624 .cone true (0)) (InternalStep.mk 0 6112 0) $
    .terminal (unitState 190 2 0 6112 0 .cone true (0)) .square

def root_191_2395034 : RootRecord where
  key := ⟨5, 191, 2395034⟩
  split := ⟨false, 2333936, 61098, unitBlocks 130, (-680), 0⟩
  left :=
    .split (unitState 5 190 2333936 60708 130 .enhanced false (-680)) (InternalStep.mk 2273863 60368 0) $
    .split (unitState 5 189 2273863 120441 130 .cone false (0)) (InternalStep.mk 2214891 119801 0) $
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
    .split (unitState 191 4 60708 2333936 130 .tangent true (0)) (InternalStep.mk 0 238438 0) $
    .split (unitState 191 3 0 299146 130 .cone true (0)) (InternalStep.mk 0 6176 0) $
    .terminal (unitState 191 2 0 6176 0 .cone true (0)) .square

def records28 : List RootRecord := [root_187_2204199, root_188_2250797, root_188_2250798, root_189_2298131, root_189_2298132, root_190_2346207, root_190_2346208, root_191_2395034]

set_option maxHeartbeats 6000000 in
private theorem records28_checked_impl : records28.all RootRecord.degreeFiveChecked = true := by decide +kernel

theorem records28_checked : records28.all RootRecord.degreeFiveChecked = true := records28_checked_impl

end
end BDD.GeneralDegree.DegreeFive.Bridge
