module

public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Support

import all Mathlib.Data.List.Sort

namespace BDD.GeneralDegree.DegreeFive.Bridge

@[expose] public section
open UnitTransfer

set_option maxRecDepth 8192

def root_103_216026 : RootRecord where
  key := ⟨5, 103, 216026⟩
  split := ⟨false, 206024, 10002, unitBlocks 336, (240), 0⟩
  left :=
    .split (unitState 5 102 206024 8994 336 .enhanced false (240)) (InternalStep.mk 196350 8806 0) $
    .split (unitState 5 101 196350 18480 336 .cone false (0)) (InternalStep.mk 187254 18096 0) $
    .split (unitState 5 100 187254 27192 0 .cone false (0)) (InternalStep.mk 178095 27115 0) $
    .split (unitState 5 99 178095 36274 0 .cone false (0)) (InternalStep.mk 169191 36232 0) $
    .split (unitState 5 98 169191 45136 0 .cone false (0)) (InternalStep.mk 160573 44986 0) $
    .split (unitState 5 97 160573 53604 0 .cone false (0)) (InternalStep.mk 152193 53516 0) $
    .split (unitState 5 96 152193 61896 0 .cone false (0)) (InternalStep.mk 144048 61862 0) $
    .split (unitState 5 95 144048 70007 0 .cone false (0)) (InternalStep.mk 136154 69944 0) $
    .split (unitState 5 94 136154 77838 0 .cone false (0)) (InternalStep.mk 128498 77778 0) $
    .split (unitState 5 93 128498 85434 0 .cone false (0)) (InternalStep.mk 121086 85334 0) $
    .split (unitState 5 92 121086 92746 0 .cone false (0)) (InternalStep.mk 113896 92674 0) $
    .split (unitState 5 91 113896 99864 0 .cone false (0)) (InternalStep.mk 106925 99813 0) $
    .split (unitState 5 90 106925 106784 0 .cone false (0)) (InternalStep.mk 100188 106676 0) $
    .split (unitState 5 89 100188 113413 0 .cone false (0)) (InternalStep.mk 93717 113103 0) $
    .split (unitState 5 88 93717 119574 0 .cone false (0)) (InternalStep.mk 87384 119550 0) $
    .split (unitState 5 87 87384 125883 0 .cone false (0)) (InternalStep.mk 81258 125854 0) $
    .split (unitState 5 86 81258 131980 0 .cone false (0)) (InternalStep.mk 75336 131940 0) $
    .split (unitState 5 85 75336 137862 0 .cone false (0)) (InternalStep.mk 69632 137738 0) $
    .split (unitState 5 84 69632 143442 0 .cone false (0)) (InternalStep.mk 64092 143430 0) $
    .split (unitState 5 83 64092 148970 0 .cone false (0)) (InternalStep.mk 58764 148863 0) $
    .split (unitState 5 82 58764 154191 0 .cone false (0)) (InternalStep.mk 53628 154051 0) $
    .split (unitState 5 81 53628 159187 0 .cone false (0)) (InternalStep.mk 48681 159009 0) $
    .split (unitState 5 80 48681 163956 0 .cone false (0)) (InternalStep.mk 43876 163909 0) $
    .split (unitState 5 79 43876 168714 0 .cone false (0)) (InternalStep.mk 39263 168584 0) $
    .split (unitState 5 78 39263 173197 0 .cone false (0)) (InternalStep.mk 34788 173181 0) $
    .split (unitState 5 77 34788 177656 0 .cone false (0)) (InternalStep.mk 30492 177576 0) $
    .split (unitState 5 76 30492 181872 0 .cone false (0)) (InternalStep.mk 26353 181799 0) $
    .split (unitState 5 75 26353 185938 0 .cone false (0)) (InternalStep.mk 22365 185880 0) $
    .split (unitState 5 74 22365 189868 0 .cone false (0)) (InternalStep.mk 18537 189774 0) $
    .split (unitState 5 73 18537 193602 0 .cone false (0)) (InternalStep.mk 14892 193366 0) $
    .split (unitState 5 72 14892 197011 0 .cone false (0)) (InternalStep.mk 11340 196973 0) $
    .split (unitState 5 71 11340 200525 0 .cone false (0)) (InternalStep.mk 7952 200390 0) $
    .split (unitState 5 70 7952 203778 0 .cone false (0)) (InternalStep.mk 4669 203764 0) $
    .split (unitState 5 69 4669 207047 0 .cone false (0)) (InternalStep.mk 1518 207033 0) $
    .terminal (unitState 5 68 1518 210184 0 .cone false (0)) (.paired 204240 0 5944)
  right :=
    .split (unitState 103 4 8994 206024 336 .tangent true (0)) (InternalStep.mk 0 38228 0) $
    .split (unitState 103 3 0 47222 336 .cone true (0)) (InternalStep.mk 0 1820 0) $
    .terminal (unitState 103 2 0 1820 0 .cone true (0)) .square

def root_104_224238 : RootRecord where
  key := ⟨5, 104, 224238⟩
  split := ⟨false, 213951, 10287, unitBlocks 339, (-273), 0⟩
  left :=
    .split (unitState 5 103 213951 9270 339 .enhanced false (-273)) (InternalStep.mk 204043 8906 0) $
    .split (unitState 5 102 204043 18814 339 .cone false (0)) (InternalStep.mk 194616 18663 0) $
    .split (unitState 5 101 194616 28090 0 .cone false (0)) (InternalStep.mk 185234 27830 0) $
    .split (unitState 5 100 185234 37212 0 .cone false (0)) (InternalStep.mk 176070 37154 0) $
    .split (unitState 5 99 176070 46318 0 .cone false (0)) (InternalStep.mk 167211 46097 0) $
    .split (unitState 5 98 167211 54956 0 .cone false (0)) (InternalStep.mk 158564 54920 0) $
    .split (unitState 5 97 158564 63567 0 .cone false (0)) (InternalStep.mk 150253 63205 0) $
    .split (unitState 5 96 150253 71516 0 .cone false (0)) (InternalStep.mk 142104 71497 0) $
    .split (unitState 5 95 142104 79646 0 .cone false (0)) (InternalStep.mk 134254 79408 0) $
    .split (unitState 5 94 134254 87258 0 .cone false (0)) (InternalStep.mk 126618 87118 0) $
    .split (unitState 5 93 126618 94754 0 .cone false (0)) (InternalStep.mk 119226 94574 0) $
    .split (unitState 5 92 119226 101966 0 .cone false (0)) (InternalStep.mk 112033 101905 0) $
    .split (unitState 5 91 112033 109098 0 .cone false (0)) (InternalStep.mk 105105 108876 0) $
    .split (unitState 5 90 105105 115804 0 .cone false (0)) (InternalStep.mk 98343 115794 0) $
    .split (unitState 5 89 98343 122556 0 .cone false (0)) (InternalStep.mk 91848 122340 0) $
    .split (unitState 5 88 91848 128835 0 .cone false (0)) (InternalStep.mk 85514 128814 0) $
    .split (unitState 5 87 85514 135148 0 .cone false (0)) (InternalStep.mk 79431 134948 0) $
    .split (unitState 5 86 79431 141031 0 .cone false (0)) (InternalStep.mk 73530 140907 0) $
    .split (unitState 5 85 73530 146808 0 .cone false (0)) (InternalStep.mk 67847 146600 0) $
    .split (unitState 5 84 67847 152283 0 .cone false (0)) (InternalStep.mk 62307 152270 0) $
    .split (unitState 5 83 62307 157810 0 .cone false (0)) (InternalStep.mk 57021 157536 0) $
    .split (unitState 5 82 57021 162822 0 .cone false (0)) (InternalStep.mk 51865 162760 0) $
    .split (unitState 5 81 51865 167916 0 .cone false (0)) (InternalStep.mk 46899 167812 0) $
    .split (unitState 5 80 46899 172778 0 .cone false (0)) (InternalStep.mk 42096 172722 0) $
    .split (unitState 5 79 42096 177525 0 .cone false (0)) (InternalStep.mk 37525 177228 0) $
    .split (unitState 5 78 37525 181799 0 .cone false (0)) (InternalStep.mk 33072 181695 0) $
    .split (unitState 5 77 33072 186148 0 .cone false (0)) (InternalStep.mk 28798 185980 0) $
    .split (unitState 5 76 28798 190254 0 .cone false (0)) (InternalStep.mk 24643 190243 0) $
    .split (unitState 5 75 24643 194398 0 .cone false (0)) (InternalStep.mk 20640 194398 0) $
    .split (unitState 5 74 20640 198401 0 .cone false (0)) (InternalStep.mk 16798 198361 0) $
    .split (unitState 5 73 16798 202203 0 .cone false (0)) (InternalStep.mk 13140 202017 0) $
    .split (unitState 5 72 13140 205675 0 .cone false (0)) (InternalStep.mk 9594 205612 0) $
    .split (unitState 5 71 9594 209158 0 .cone false (0)) (InternalStep.mk 6177 209136 0) $
    .split (unitState 5 70 6177 212553 0 .cone false (0)) (InternalStep.mk 2919 212439 0) $
    .terminal (unitState 5 69 2919 215697 0 .cone false (0)) (.paired 214767 0 930)
  right :=
    .split (unitState 104 4 9270 213951 339 .tangent true (0)) (InternalStep.mk 1 39257 0) $
    .split (unitState 104 3 1 48526 339 .cone true (0)) (InternalStep.mk 0 1854 0) $
    .terminal (unitState 104 2 0 1855 0 .cone true (0)) .square

def root_104_224239 : RootRecord where
  key := ⟨5, 104, 224239⟩
  split := ⟨false, 213952, 10287, unitBlocks 344, (248), 0⟩
  left :=
    .split (unitState 5 103 213952 9255 344 .enhanced false (248)) (InternalStep.mk 204043 8890 0) $
    .split (unitState 5 102 204043 18799 344 .cone false (0)) (InternalStep.mk 194616 18663 0) $
    .split (unitState 5 101 194616 28090 0 .cone false (0)) (InternalStep.mk 185234 27830 0) $
    .split (unitState 5 100 185234 37212 0 .cone false (0)) (InternalStep.mk 176070 37154 0) $
    .split (unitState 5 99 176070 46318 0 .cone false (0)) (InternalStep.mk 167211 46097 0) $
    .split (unitState 5 98 167211 54956 0 .cone false (0)) (InternalStep.mk 158564 54920 0) $
    .split (unitState 5 97 158564 63567 0 .cone false (0)) (InternalStep.mk 150253 63205 0) $
    .split (unitState 5 96 150253 71516 0 .cone false (0)) (InternalStep.mk 142104 71497 0) $
    .split (unitState 5 95 142104 79646 0 .cone false (0)) (InternalStep.mk 134254 79408 0) $
    .split (unitState 5 94 134254 87258 0 .cone false (0)) (InternalStep.mk 126618 87118 0) $
    .split (unitState 5 93 126618 94754 0 .cone false (0)) (InternalStep.mk 119226 94574 0) $
    .split (unitState 5 92 119226 101966 0 .cone false (0)) (InternalStep.mk 112033 101905 0) $
    .split (unitState 5 91 112033 109098 0 .cone false (0)) (InternalStep.mk 105105 108876 0) $
    .split (unitState 5 90 105105 115804 0 .cone false (0)) (InternalStep.mk 98343 115794 0) $
    .split (unitState 5 89 98343 122556 0 .cone false (0)) (InternalStep.mk 91848 122340 0) $
    .split (unitState 5 88 91848 128835 0 .cone false (0)) (InternalStep.mk 85514 128814 0) $
    .split (unitState 5 87 85514 135148 0 .cone false (0)) (InternalStep.mk 79431 134948 0) $
    .split (unitState 5 86 79431 141031 0 .cone false (0)) (InternalStep.mk 73530 140907 0) $
    .split (unitState 5 85 73530 146808 0 .cone false (0)) (InternalStep.mk 67847 146600 0) $
    .split (unitState 5 84 67847 152283 0 .cone false (0)) (InternalStep.mk 62307 152270 0) $
    .split (unitState 5 83 62307 157810 0 .cone false (0)) (InternalStep.mk 57021 157536 0) $
    .split (unitState 5 82 57021 162822 0 .cone false (0)) (InternalStep.mk 51865 162760 0) $
    .split (unitState 5 81 51865 167916 0 .cone false (0)) (InternalStep.mk 46899 167812 0) $
    .split (unitState 5 80 46899 172778 0 .cone false (0)) (InternalStep.mk 42096 172722 0) $
    .split (unitState 5 79 42096 177525 0 .cone false (0)) (InternalStep.mk 37525 177228 0) $
    .split (unitState 5 78 37525 181799 0 .cone false (0)) (InternalStep.mk 33072 181695 0) $
    .split (unitState 5 77 33072 186148 0 .cone false (0)) (InternalStep.mk 28798 185980 0) $
    .split (unitState 5 76 28798 190254 0 .cone false (0)) (InternalStep.mk 24643 190243 0) $
    .split (unitState 5 75 24643 194398 0 .cone false (0)) (InternalStep.mk 20640 194398 0) $
    .split (unitState 5 74 20640 198401 0 .cone false (0)) (InternalStep.mk 16798 198361 0) $
    .split (unitState 5 73 16798 202203 0 .cone false (0)) (InternalStep.mk 13140 202017 0) $
    .split (unitState 5 72 13140 205675 0 .cone false (0)) (InternalStep.mk 9594 205612 0) $
    .split (unitState 5 71 9594 209158 0 .cone false (0)) (InternalStep.mk 6177 209136 0) $
    .split (unitState 5 70 6177 212553 0 .cone false (0)) (InternalStep.mk 2919 212439 0) $
    .terminal (unitState 5 69 2919 215697 0 .cone false (0)) (.paired 214767 0 930)
  right :=
    .split (unitState 104 4 9255 213952 344 .tangent true (0)) (InternalStep.mk 1 39257 0) $
    .split (unitState 104 3 1 48511 344 .cone true (0)) (InternalStep.mk 0 1854 0) $
    .terminal (unitState 104 2 0 1855 0 .cone true (0)) .square

def root_105_232683 : RootRecord where
  key := ⟨5, 105, 232683⟩
  split := ⟨false, 222106, 10577, unitBlocks 196, (-264), 0⟩
  left :=
    .split (unitState 5 104 222106 9989 196 .enhanced false (-264)) (InternalStep.mk 211822 9984 0) $
    .split (unitState 5 103 211822 20268 196 .cone false (0)) (InternalStep.mk 201983 20212 0) $
    .split (unitState 5 102 201983 30051 0 .cone false (0)) (InternalStep.mk 192270 30015 0) $
    .split (unitState 5 101 192270 39728 0 .cone false (0)) (InternalStep.mk 182911 39376 0) $
    .split (unitState 5 100 182911 48735 0 .cone false (0)) (InternalStep.mk 173745 48684 0) $
    .split (unitState 5 99 173745 57850 0 .cone false (0)) (InternalStep.mk 164835 57830 0) $
    .split (unitState 5 98 164835 66740 0 .cone false (0)) (InternalStep.mk 156212 66608 0) $
    .split (unitState 5 97 156212 75231 0 .cone false (0)) (InternalStep.mk 147828 75157 0) $
    .split (unitState 5 96 147828 83541 0 .cone false (0)) (InternalStep.mk 139680 83517 0) $
    .split (unitState 5 95 139680 91665 0 .cone false (0)) (InternalStep.mk 131784 91608 0) $
    .split (unitState 5 94 131784 99504 0 .cone false (0)) (InternalStep.mk 124127 99446 0) $
    .split (unitState 5 93 124127 107103 0 .cone false (0)) (InternalStep.mk 116715 107001 0) $
    .split (unitState 5 92 116715 114413 0 .cone false (0)) (InternalStep.mk 109526 114335 0) $
    .split (unitState 5 91 109526 121524 0 .cone false (0)) (InternalStep.mk 102557 121463 0) $
    .split (unitState 5 90 102557 128432 0 .cone false (0)) (InternalStep.mk 95823 128310 0) $
    .split (unitState 5 89 95823 135044 0 .cone false (0)) (InternalStep.mk 89356 134716 0) $
    .split (unitState 5 88 89356 141183 0 .cone false (0)) (InternalStep.mk 83028 141137 0) $
    .split (unitState 5 87 83028 147465 0 .cone false (0)) (InternalStep.mk 76908 147410 0) $
    .split (unitState 5 86 76908 153530 0 .cone false (0)) (InternalStep.mk 70993 153460 0) $
    .split (unitState 5 85 70993 159375 0 .cone false (0)) (InternalStep.mk 65297 159217 0) $
    .split (unitState 5 84 65297 164913 0 .cone false (0)) (InternalStep.mk 59766 164863 0) $
    .split (unitState 5 83 59766 170394 0 .cone false (0)) (InternalStep.mk 54448 170245 0) $
    .split (unitState 5 82 54448 175563 0 .cone false (0)) (InternalStep.mk 49282 175539 0) $
    .split (unitState 5 81 49282 180705 0 .cone false (0)) (InternalStep.mk 44307 180635 0) $
    .split (unitState 5 80 44307 185610 0 .cone false (0)) (InternalStep.mk 39496 185584 0) $
    .split (unitState 5 79 39496 190395 0 .cone false (0)) (InternalStep.mk 34918 190124 0) $
    .split (unitState 5 78 34918 194702 0 .cone false (0)) (InternalStep.mk 30459 194620 0) $
    .split (unitState 5 77 30459 199079 0 .cone false (0)) (InternalStep.mk 26180 198929 0) $
    .split (unitState 5 76 26180 203208 0 .cone false (0)) (InternalStep.mk 22040 203136 0) $
    .split (unitState 5 75 22040 207276 0 .cone false (0)) (InternalStep.mk 18090 207065 0) $
    .split (unitState 5 74 18090 211015 0 .cone false (0)) (InternalStep.mk 14245 210985 0) $
    .split (unitState 5 73 14245 214830 0 .cone false (0)) (InternalStep.mk 10585 214650 0) $
    .split (unitState 5 72 10585 218310 0 .cone false (0)) (InternalStep.mk 7038 218249 0) $
    .split (unitState 5 71 7038 221796 0 .cone false (0)) (InternalStep.mk 3621 221772 0) $
    .split (unitState 5 70 3621 225189 0 .cone false (0)) (InternalStep.mk 364 225069 0) $
    .terminal (unitState 5 69 364 228326 0 .cone false (0)) (.paired 217322 0 11004)
  right :=
    .split (unitState 105 4 9989 222106 196 .tangent true (0)) (InternalStep.mk 1 40384 0) $
    .split (unitState 105 3 1 50372 196 .cone true (0)) (InternalStep.mk 1 1820 0) $
    .terminal (unitState 105 2 1 1820 0 .cone true (0)) .square

def root_105_232684 : RootRecord where
  key := ⟨5, 105, 232684⟩
  split := ⟨false, 222107, 10577, unitBlocks 201, (262), 0⟩
  left :=
    .split (unitState 5 104 222107 9974 201 .enhanced false (262)) (InternalStep.mk 211822 9968 0) $
    .split (unitState 5 103 211822 20253 201 .cone false (0)) (InternalStep.mk 201983 20212 0) $
    .split (unitState 5 102 201983 30051 0 .cone false (0)) (InternalStep.mk 192270 30015 0) $
    .split (unitState 5 101 192270 39728 0 .cone false (0)) (InternalStep.mk 182911 39376 0) $
    .split (unitState 5 100 182911 48735 0 .cone false (0)) (InternalStep.mk 173745 48684 0) $
    .split (unitState 5 99 173745 57850 0 .cone false (0)) (InternalStep.mk 164835 57830 0) $
    .split (unitState 5 98 164835 66740 0 .cone false (0)) (InternalStep.mk 156212 66608 0) $
    .split (unitState 5 97 156212 75231 0 .cone false (0)) (InternalStep.mk 147828 75157 0) $
    .split (unitState 5 96 147828 83541 0 .cone false (0)) (InternalStep.mk 139680 83517 0) $
    .split (unitState 5 95 139680 91665 0 .cone false (0)) (InternalStep.mk 131784 91608 0) $
    .split (unitState 5 94 131784 99504 0 .cone false (0)) (InternalStep.mk 124127 99446 0) $
    .split (unitState 5 93 124127 107103 0 .cone false (0)) (InternalStep.mk 116715 107001 0) $
    .split (unitState 5 92 116715 114413 0 .cone false (0)) (InternalStep.mk 109526 114335 0) $
    .split (unitState 5 91 109526 121524 0 .cone false (0)) (InternalStep.mk 102557 121463 0) $
    .split (unitState 5 90 102557 128432 0 .cone false (0)) (InternalStep.mk 95823 128310 0) $
    .split (unitState 5 89 95823 135044 0 .cone false (0)) (InternalStep.mk 89356 134716 0) $
    .split (unitState 5 88 89356 141183 0 .cone false (0)) (InternalStep.mk 83028 141137 0) $
    .split (unitState 5 87 83028 147465 0 .cone false (0)) (InternalStep.mk 76908 147410 0) $
    .split (unitState 5 86 76908 153530 0 .cone false (0)) (InternalStep.mk 70993 153460 0) $
    .split (unitState 5 85 70993 159375 0 .cone false (0)) (InternalStep.mk 65297 159217 0) $
    .split (unitState 5 84 65297 164913 0 .cone false (0)) (InternalStep.mk 59766 164863 0) $
    .split (unitState 5 83 59766 170394 0 .cone false (0)) (InternalStep.mk 54448 170245 0) $
    .split (unitState 5 82 54448 175563 0 .cone false (0)) (InternalStep.mk 49282 175539 0) $
    .split (unitState 5 81 49282 180705 0 .cone false (0)) (InternalStep.mk 44307 180635 0) $
    .split (unitState 5 80 44307 185610 0 .cone false (0)) (InternalStep.mk 39496 185584 0) $
    .split (unitState 5 79 39496 190395 0 .cone false (0)) (InternalStep.mk 34918 190124 0) $
    .split (unitState 5 78 34918 194702 0 .cone false (0)) (InternalStep.mk 30459 194620 0) $
    .split (unitState 5 77 30459 199079 0 .cone false (0)) (InternalStep.mk 26180 198929 0) $
    .split (unitState 5 76 26180 203208 0 .cone false (0)) (InternalStep.mk 22040 203136 0) $
    .split (unitState 5 75 22040 207276 0 .cone false (0)) (InternalStep.mk 18090 207065 0) $
    .split (unitState 5 74 18090 211015 0 .cone false (0)) (InternalStep.mk 14245 210985 0) $
    .split (unitState 5 73 14245 214830 0 .cone false (0)) (InternalStep.mk 10585 214650 0) $
    .split (unitState 5 72 10585 218310 0 .cone false (0)) (InternalStep.mk 7038 218249 0) $
    .split (unitState 5 71 7038 221796 0 .cone false (0)) (InternalStep.mk 3621 221772 0) $
    .split (unitState 5 70 3621 225189 0 .cone false (0)) (InternalStep.mk 364 225069 0) $
    .terminal (unitState 5 69 364 228326 0 .cone false (0)) (.paired 217322 0 11004)
  right :=
    .split (unitState 105 4 9974 222107 201 .tangent true (0)) (InternalStep.mk 1 40384 0) $
    .split (unitState 105 3 1 50357 201 .cone true (0)) (InternalStep.mk 1 1820 0) $
    .terminal (unitState 105 2 1 1820 0 .cone true (0)) .square

def root_106_241364 : RootRecord where
  key := ⟨5, 106, 241364⟩
  split := ⟨false, 230491, 10873, unitBlocks 295, (-423), 0⟩
  left :=
    .split (unitState 5 105 230491 9988 295 .enhanced false (-423)) (InternalStep.mk 219996 9671 0) $
    .split (unitState 5 104 219996 20166 295 .cone false (0)) (InternalStep.mk 209950 20098 0) $
    .split (unitState 5 103 209950 30144 0 .cone false (0)) (InternalStep.mk 200026 29836 0) $
    .split (unitState 5 102 200026 39760 0 .cone false (0)) (InternalStep.mk 190332 39648 0) $
    .split (unitState 5 101 190332 49342 0 .cone false (0)) (InternalStep.mk 180891 49314 0) $
    .split (unitState 5 100 180891 58755 0 .cone false (0)) (InternalStep.mk 171720 58723 0) $
    .split (unitState 5 99 171720 67894 0 .cone false (0)) (InternalStep.mk 162855 67695 0) $
    .split (unitState 5 98 162855 76560 0 .cone false (0)) (InternalStep.mk 154203 76542 0) $
    .split (unitState 5 97 154203 85194 0 .cone false (0)) (InternalStep.mk 145888 84846 0) $
    .split (unitState 5 96 145888 93161 0 .cone false (0)) (InternalStep.mk 137736 93152 0) $
    .split (unitState 5 95 137736 101304 0 .cone false (0)) (InternalStep.mk 129884 101072 0) $
    .split (unitState 5 94 129884 108924 0 .cone false (0)) (InternalStep.mk 122247 108786 0) $
    .split (unitState 5 93 122247 116423 0 .cone false (0)) (InternalStep.mk 114855 116241 0) $
    .split (unitState 5 92 114855 123633 0 .cone false (0)) (InternalStep.mk 107663 123566 0) $
    .split (unitState 5 91 107663 130758 0 .cone false (0)) (InternalStep.mk 100737 130526 0) $
    .split (unitState 5 90 100737 137452 0 .cone false (0)) (InternalStep.mk 93978 137428 0) $
    .split (unitState 5 89 93978 144187 0 .cone false (0)) (InternalStep.mk 87487 143953 0) $
    .split (unitState 5 88 87487 150444 0 .cone false (0)) (InternalStep.mk 81158 150401 0) $
    .split (unitState 5 87 81158 156730 0 .cone false (0)) (InternalStep.mk 75081 156504 0) $
    .split (unitState 5 86 75081 162581 0 .cone false (0)) (InternalStep.mk 69187 162427 0) $
    .split (unitState 5 85 69187 168321 0 .cone false (0)) (InternalStep.mk 63512 168079 0) $
    .split (unitState 5 84 63512 173754 0 .cone false (0)) (InternalStep.mk 57981 173703 0) $
    .split (unitState 5 83 57981 179234 0 .cone false (0)) (InternalStep.mk 52705 178918 0) $
    .split (unitState 5 82 52705 184194 0 .cone false (0)) (InternalStep.mk 47560 184086 0) $
    .split (unitState 5 81 47560 189231 0 .cone false (0)) (InternalStep.mk 42606 189077 0) $
    .split (unitState 5 80 42606 194031 0 .cone false (0)) (InternalStep.mk 37796 194000 0) $
    .split (unitState 5 79 37796 198810 0 .cone false (0)) (InternalStep.mk 33180 198688 0) $
    .split (unitState 5 78 33180 203304 0 .cone false (0)) (InternalStep.mk 28704 203288 0) $
    .split (unitState 5 77 28704 207764 0 .cone false (0)) (InternalStep.mk 24409 207676 0) $
    .split (unitState 5 76 24409 211971 0 .cone false (0)) (InternalStep.mk 20254 211957 0) $
    .split (unitState 5 75 20254 216112 0 .cone false (0)) (InternalStep.mk 16290 215955 0) $
    .split (unitState 5 74 16290 219919 0 .cone false (0)) (InternalStep.mk 12469 219793 0) $
    .split (unitState 5 73 12469 223614 0 .cone false (0)) (InternalStep.mk 8833 223338 0) $
    .split (unitState 5 72 8833 226974 0 .cone false (0)) (InternalStep.mk 5274 226959 0) $
    .split (unitState 5 71 5274 230518 0 .cone false (0)) (InternalStep.mk 1917 230256 0) $
    .terminal (unitState 5 70 1917 233613 0 .cone false (0)) (.paired 228208 14 5377)
  right :=
    .split (unitState 106 4 9988 230491 295 .tangent true (0)) (InternalStep.mk 2 41453 0) $
    .split (unitState 106 3 2 51439 295 .cone true (0)) (InternalStep.mk 0 1924 0) $
    .terminal (unitState 106 2 0 1926 0 .cone true (0)) .square

def root_106_241365 : RootRecord where
  key := ⟨5, 106, 241365⟩
  split := ⟨false, 230492, 10873, unitBlocks 300, (108), 0⟩
  left :=
    .split (unitState 5 105 230492 9973 300 .enhanced false (108)) (InternalStep.mk 219996 9655 0) $
    .split (unitState 5 104 219996 20151 300 .cone false (0)) (InternalStep.mk 209950 20098 0) $
    .split (unitState 5 103 209950 30144 0 .cone false (0)) (InternalStep.mk 200026 29836 0) $
    .split (unitState 5 102 200026 39760 0 .cone false (0)) (InternalStep.mk 190332 39648 0) $
    .split (unitState 5 101 190332 49342 0 .cone false (0)) (InternalStep.mk 180891 49314 0) $
    .split (unitState 5 100 180891 58755 0 .cone false (0)) (InternalStep.mk 171720 58723 0) $
    .split (unitState 5 99 171720 67894 0 .cone false (0)) (InternalStep.mk 162855 67695 0) $
    .split (unitState 5 98 162855 76560 0 .cone false (0)) (InternalStep.mk 154203 76542 0) $
    .split (unitState 5 97 154203 85194 0 .cone false (0)) (InternalStep.mk 145888 84846 0) $
    .split (unitState 5 96 145888 93161 0 .cone false (0)) (InternalStep.mk 137736 93152 0) $
    .split (unitState 5 95 137736 101304 0 .cone false (0)) (InternalStep.mk 129884 101072 0) $
    .split (unitState 5 94 129884 108924 0 .cone false (0)) (InternalStep.mk 122247 108786 0) $
    .split (unitState 5 93 122247 116423 0 .cone false (0)) (InternalStep.mk 114855 116241 0) $
    .split (unitState 5 92 114855 123633 0 .cone false (0)) (InternalStep.mk 107663 123566 0) $
    .split (unitState 5 91 107663 130758 0 .cone false (0)) (InternalStep.mk 100737 130526 0) $
    .split (unitState 5 90 100737 137452 0 .cone false (0)) (InternalStep.mk 93978 137428 0) $
    .split (unitState 5 89 93978 144187 0 .cone false (0)) (InternalStep.mk 87487 143953 0) $
    .split (unitState 5 88 87487 150444 0 .cone false (0)) (InternalStep.mk 81158 150401 0) $
    .split (unitState 5 87 81158 156730 0 .cone false (0)) (InternalStep.mk 75081 156504 0) $
    .split (unitState 5 86 75081 162581 0 .cone false (0)) (InternalStep.mk 69187 162427 0) $
    .split (unitState 5 85 69187 168321 0 .cone false (0)) (InternalStep.mk 63512 168079 0) $
    .split (unitState 5 84 63512 173754 0 .cone false (0)) (InternalStep.mk 57981 173703 0) $
    .split (unitState 5 83 57981 179234 0 .cone false (0)) (InternalStep.mk 52705 178918 0) $
    .split (unitState 5 82 52705 184194 0 .cone false (0)) (InternalStep.mk 47560 184086 0) $
    .split (unitState 5 81 47560 189231 0 .cone false (0)) (InternalStep.mk 42606 189077 0) $
    .split (unitState 5 80 42606 194031 0 .cone false (0)) (InternalStep.mk 37796 194000 0) $
    .split (unitState 5 79 37796 198810 0 .cone false (0)) (InternalStep.mk 33180 198688 0) $
    .split (unitState 5 78 33180 203304 0 .cone false (0)) (InternalStep.mk 28704 203288 0) $
    .split (unitState 5 77 28704 207764 0 .cone false (0)) (InternalStep.mk 24409 207676 0) $
    .split (unitState 5 76 24409 211971 0 .cone false (0)) (InternalStep.mk 20254 211957 0) $
    .split (unitState 5 75 20254 216112 0 .cone false (0)) (InternalStep.mk 16290 215955 0) $
    .split (unitState 5 74 16290 219919 0 .cone false (0)) (InternalStep.mk 12469 219793 0) $
    .split (unitState 5 73 12469 223614 0 .cone false (0)) (InternalStep.mk 8833 223338 0) $
    .split (unitState 5 72 8833 226974 0 .cone false (0)) (InternalStep.mk 5274 226959 0) $
    .split (unitState 5 71 5274 230518 0 .cone false (0)) (InternalStep.mk 1917 230256 0) $
    .terminal (unitState 5 70 1917 233613 0 .cone false (0)) (.paired 228208 14 5377)
  right :=
    .split (unitState 106 4 9973 230492 300 .tangent true (0)) (InternalStep.mk 2 41453 0) $
    .split (unitState 106 3 2 51424 300 .cone true (0)) (InternalStep.mk 0 1924 0) $
    .terminal (unitState 106 2 0 1926 0 .cone true (0)) .square

def root_107_250286 : RootRecord where
  key := ⟨5, 107, 250286⟩
  split := ⟨false, 239112, 11174, unitBlocks 201, (-416), 0⟩
  left :=
    .split (unitState 5 106 239112 10571 201 .enhanced false (-416)) (InternalStep.mk 228271 10452 0) $
    .split (unitState 5 105 228271 21293 201 .cone false (0)) (InternalStep.mk 217896 21096 0) $
    .split (unitState 5 104 217896 31471 0 .cone false (0)) (InternalStep.mk 207610 31468 0) $
    .split (unitState 5 103 207610 41754 0 .cone false (0)) (InternalStep.mk 197657 41560 0) $
    .split (unitState 5 102 197657 51513 0 .cone false (0)) (InternalStep.mk 187935 51511 0) $
    .split (unitState 5 101 187935 61233 0 .cone false (0)) (InternalStep.mk 178568 60911 0) $
    .split (unitState 5 100 178568 70278 0 .cone false (0)) (InternalStep.mk 169395 70253 0) $
    .split (unitState 5 99 169395 79426 0 .cone false (0)) (InternalStep.mk 160578 79036 0) $
    .split (unitState 5 98 160578 87853 0 .cone false (0)) (InternalStep.mk 151949 87743 0) $
    .split (unitState 5 97 151949 96372 0 .cone false (0)) (InternalStep.mk 143560 96316 0) $
    .split (unitState 5 96 143560 104705 0 .cone false (0)) (InternalStep.mk 135408 104695 0) $
    .split (unitState 5 95 135408 112847 0 .cone false (0)) (InternalStep.mk 127509 112800 0) $
    .split (unitState 5 94 127509 120699 0 .cone false (0)) (InternalStep.mk 119850 120647 0) $
    .split (unitState 5 93 119850 128306 0 .cone false (0)) (InternalStep.mk 112437 128206 0) $
    .split (unitState 5 92 112437 135619 0 .cone false (0)) (InternalStep.mk 105248 135539 0) $
    .split (unitState 5 91 105248 142728 0 .cone false (0)) (InternalStep.mk 98280 142661 0) $
    .split (unitState 5 90 98280 149629 0 .cone false (0)) (InternalStep.mk 91548 149497 0) $
    .split (unitState 5 89 91548 156229 0 .cone false (0)) (InternalStep.mk 85084 155887 0) $
    .split (unitState 5 88 85084 162351 0 .cone false (0)) (InternalStep.mk 78760 162287 0) $
    .split (unitState 5 87 78760 168611 0 .cone false (0)) (InternalStep.mk 72645 168534 0) $
    .split (unitState 5 86 72645 174649 0 .cone false (0)) (InternalStep.mk 66736 174553 0) $
    .split (unitState 5 85 66736 180462 0 .cone false (0)) (InternalStep.mk 61047 180274 0) $
    .split (unitState 5 84 61047 185963 0 .cone false (0)) (InternalStep.mk 55503 185962 0) $
    .split (unitState 5 83 55503 191506 0 .cone false (0)) (InternalStep.mk 50215 191236 0) $
    .split (unitState 5 82 50215 196524 0 .cone false (0)) (InternalStep.mk 45059 196458 0) $
    .split (unitState 5 81 45059 201614 0 .cone false (0)) (InternalStep.mk 40095 201498 0) $
    .split (unitState 5 80 40095 206462 0 .cone false (0)) (InternalStep.mk 35296 206386 0) $
    .split (unitState 5 79 35296 211185 0 .cone false (0)) (InternalStep.mk 30652 211172 0) $
    .split (unitState 5 78 30652 215816 0 .cone false (0)) (InternalStep.mk 26208 215672 0) $
    .split (unitState 5 77 26208 220116 0 .cone false (0)) (InternalStep.mk 21945 219900 0) $
    .split (unitState 5 76 21945 224163 0 .cone false (0)) (InternalStep.mk 17803 224096 0) $
    .split (unitState 5 75 17803 228238 0 .cone false (0)) (InternalStep.mk 13815 228174 0) $
    .split (unitState 5 74 13815 232162 0 .cone false (0)) (InternalStep.mk 9990 232050 0) $
    .split (unitState 5 73 9990 235875 0 .cone false (0)) (InternalStep.mk 6351 235609 0) $
    .split (unitState 5 72 6351 239248 0 .cone false (0)) (InternalStep.mk 2790 239239 0) $
    .terminal (unitState 5 71 2790 242800 0 .cone false (0)) (.paired 240300 0 2500)
  right :=
    .split (unitState 107 4 10571 239112 201 .tangent true (0)) (InternalStep.mk 0 42781 0) $
    .split (unitState 107 3 0 53352 201 .cone true (0)) (InternalStep.mk 0 1962 0) $
    .terminal (unitState 107 2 0 1962 0 .cone true (0)) .square

def records07 : List RootRecord := [root_103_216026, root_104_224238, root_104_224239, root_105_232683, root_105_232684, root_106_241364, root_106_241365, root_107_250286]

set_option maxHeartbeats 6000000 in
private theorem records07_checked_impl : records07.all RootRecord.degreeFiveChecked = true := by decide +kernel

theorem records07_checked : records07.all RootRecord.degreeFiveChecked = true := records07_checked_impl

end
end BDD.GeneralDegree.DegreeFive.Bridge
