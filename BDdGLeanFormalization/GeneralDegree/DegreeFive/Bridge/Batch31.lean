module

public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Support

import all Mathlib.Data.List.Sort

namespace BDD.GeneralDegree.DegreeFive.Bridge

@[expose] public section
open UnitTransfer

set_option maxRecDepth 8192

def root_199_2813605 : RootRecord where
  key := ⟨5, 199, 2813605⟩
  split := ⟨false, 2744644, 68961, unitBlocks 87, (540), 0⟩
  left :=
    .split (unitState 5 198 2744644 68700 87 .enhanced false (540)) (InternalStep.mk 2676762 68453 0) $
    .split (unitState 5 197 2676762 136335 87 .cone false (0)) (InternalStep.mk 2610053 135692 0) $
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
    .split (unitState 199 4 68700 2744644 87 .tangent true (0)) (InternalStep.mk 0 269389 0) $
    .split (unitState 199 3 0 338089 87 .cone true (0)) (InternalStep.mk 0 6700 0) $
    .terminal (unitState 199 2 0 6700 0 .cone true (0)) .square

def records31 : List RootRecord := [root_199_2813605]

set_option maxHeartbeats 6000000 in
private theorem records31_checked_impl : records31.all RootRecord.degreeFiveChecked = true := by decide +kernel

theorem records31_checked : records31.all RootRecord.degreeFiveChecked = true := records31_checked_impl

end
end BDD.GeneralDegree.DegreeFive.Bridge
