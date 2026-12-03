module

public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Support

import all Mathlib.Data.List.Sort

namespace BDD.GeneralDegree.DegreeFive.Bridge

@[expose] public section
open UnitTransfer

set_option maxRecDepth 8192

def root_111_288471 : RootRecord where
  key := ⟨5, 111, 288471⟩
  split := ⟨false, 276036, 12435, unitBlocks 415, (388), 0⟩
  left :=
    .split (unitState 5 110 276036 11190 415 .enhanced false (388)) (InternalStep.mk 263967 11025 0) $
    .split (unitState 5 109 263967 23094 415 .cone false (0)) (InternalStep.mk 252553 22837 0) $
    .split (unitState 5 108 252553 34251 0 .cone false (0)) (InternalStep.mk 241083 34208 0) $
    .split (unitState 5 107 241083 45678 0 .cone false (0)) (InternalStep.mk 229943 45542 0) $
    .split (unitState 5 106 229943 56682 0 .cone false (0)) (InternalStep.mk 219102 56554 0) $
    .split (unitState 5 105 219102 67395 0 .cone false (0)) (InternalStep.mk 208551 67289 0) $
    .split (unitState 5 104 208551 77840 0 .cone false (0)) (InternalStep.mk 198276 77790 0) $
    .split (unitState 5 103 198276 88065 0 .cone false (0)) (InternalStep.mk 188284 88022 0) $
    .split (unitState 5 102 188284 98014 0 .cone false (0)) (InternalStep.mk 178602 97850 0) $
    .split (unitState 5 101 178602 107532 0 .cone false (0)) (InternalStep.mk 169175 107444 0) $
    .split (unitState 5 100 169175 116871 0 .cone false (0)) (InternalStep.mk 159995 116870 0) $
    .split (unitState 5 99 159995 126050 0 .cone false (0)) (InternalStep.mk 151173 125676 0) $
    .split (unitState 5 98 151173 134498 0 .cone false (0)) (InternalStep.mk 142541 134396 0) $
    .split (unitState 5 97 142541 143028 0 .cone false (0)) (InternalStep.mk 134151 142972 0) $
    .split (unitState 5 96 134151 151362 0 .cone false (0)) (InternalStep.mk 126000 151344 0) $
    .split (unitState 5 95 126000 159495 0 .cone false (0)) (InternalStep.mk 118104 159432 0) $
    .split (unitState 5 94 118104 167328 0 .cone false (0)) (InternalStep.mk 110450 167252 0) $
    .split (unitState 5 93 110450 174906 0 .cone false (0)) (InternalStep.mk 103044 174774 0) $
    .split (unitState 5 92 103044 182180 0 .cone false (0)) (InternalStep.mk 95841 182151 0) $
    .split (unitState 5 91 95841 189354 0 .cone false (0)) (InternalStep.mk 88907 189148 0) $
    .split (unitState 5 90 88907 196082 0 .cone false (0)) (InternalStep.mk 82143 196072 0) $
    .split (unitState 5 89 82143 202836 0 .cone false (0)) (InternalStep.mk 75650 202604 0) $
    .split (unitState 5 88 75650 209097 0 .cone false (0)) (InternalStep.mk 69322 209044 0) $
    .split (unitState 5 87 69322 215372 0 .cone false (0)) (InternalStep.mk 63249 215124 0) $
    .split (unitState 5 86 63249 221197 0 .cone false (0)) (InternalStep.mk 57319 221179 0) $
    .split (unitState 5 85 57319 227109 0 .cone false (0)) (InternalStep.mk 51612 226987 0) $
    .split (unitState 5 84 51612 232694 0 .cone false (0)) (InternalStep.mk 46074 232664 0) $
    .split (unitState 5 83 46074 238202 0 .cone false (0)) (InternalStep.mk 40753 238057 0) $
    .split (unitState 5 82 40753 243378 0 .cone false (0)) (InternalStep.mk 35588 243342 0) $
    .split (unitState 5 81 35588 248507 0 .cone false (0)) (InternalStep.mk 30618 248409 0) $
    .split (unitState 5 80 30618 253379 0 .cone false (0)) (InternalStep.mk 25816 253309 0) $
    .split (unitState 5 79 25816 258111 0 .cone false (0)) (InternalStep.mk 21172 258092 0) $
    .split (unitState 5 78 21172 262736 0 .cone false (0)) (InternalStep.mk 16692 262728 0) $
    .split (unitState 5 77 16692 267208 0 .cone false (0)) (InternalStep.mk 12397 267112 0) $
    .split (unitState 5 76 12397 271407 0 .cone false (0)) (InternalStep.mk 8246 271369 0) $
    .split (unitState 5 75 8246 275520 0 .cone false (0)) (InternalStep.mk 4290 275323 0) $
    .split (unitState 5 74 4290 279279 0 .cone false (0)) (InternalStep.mk 444 279243 0) $
    .terminal (unitState 5 73 444 283089 0 .cone false (0)) (.paired 270211 0 12878)
  right :=
    .split (unitState 111 4 11190 276036 415 .tangent true (0)) (InternalStep.mk 2 47516 0) $
    .split (unitState 111 3 2 58704 415 .cone true (0)) (InternalStep.mk 1 2034 0) $
    .terminal (unitState 111 2 1 2035 0 .cone true (0)) .square

def root_112_298662 : RootRecord where
  key := ⟨5, 112, 298662⟩
  split := ⟨false, 285898, 12764, unitBlocks 281, (-351), 0⟩
  left :=
    .split (unitState 5 111 285898 11921 281 .enhanced false (-351)) (InternalStep.mk 273504 11767 0) $
    .split (unitState 5 110 273504 24161 281 .cone false (0)) (InternalStep.mk 261657 23958 0) $
    .split (unitState 5 109 261657 35805 0 .cone false (0)) (InternalStep.mk 249937 35515 0) $
    .split (unitState 5 108 249937 47235 0 .cone false (0)) (InternalStep.mk 238464 47203 0) $
    .split (unitState 5 107 238464 58676 0 .cone false (0)) (InternalStep.mk 227375 58337 0) $
    .split (unitState 5 106 227375 69426 0 .cone false (0)) (InternalStep.mk 216505 69412 0) $
    .split (unitState 5 105 216505 80282 0 .cone false (0)) (InternalStep.mk 206031 79870 0) $
    .split (unitState 5 104 206031 90344 0 .cone false (0)) (InternalStep.mk 195754 90301 0) $
    .split (unitState 5 103 195754 100578 0 .cone false (0)) (InternalStep.mk 185812 100336 0) $
    .split (unitState 5 102 185812 110278 0 .cone false (0)) (InternalStep.mk 176103 110220 0) $
    .split (unitState 5 101 176103 119929 0 .cone false (0)) (InternalStep.mk 166751 119543 0) $
    .split (unitState 5 100 166751 128895 0 .cone false (0)) (InternalStep.mk 157595 128798 0) $
    .split (unitState 5 99 157595 137954 0 .cone false (0)) (InternalStep.mk 148698 137876 0) $
    .split (unitState 5 98 148698 146773 0 .cone false (0)) (InternalStep.mk 140042 146765 0) $
    .split (unitState 5 97 140042 155421 0 .cone false (0)) (InternalStep.mk 131726 155071 0) $
    .split (unitState 5 96 131726 163387 0 .cone false (0)) (InternalStep.mk 123576 163364 0) $
    .split (unitState 5 95 123576 171514 0 .cone false (0)) (InternalStep.mk 115729 171256 0) $
    .split (unitState 5 94 115729 179103 0 .cone false (0)) (InternalStep.mk 108100 178927 0) $
    .split (unitState 5 93 108100 186556 0 .cone false (0)) (InternalStep.mk 100719 186324 0) $
    .split (unitState 5 92 100719 193705 0 .cone false (0)) (InternalStep.mk 93518 193667 0) $
    .split (unitState 5 91 93518 200868 0 .cone false (0)) (InternalStep.mk 86541 200831 0) $
    .split (unitState 5 90 86541 207808 0 .cone false (0)) (InternalStep.mk 79803 207694 0) $
    .split (unitState 5 89 79803 214432 0 .cone false (0)) (InternalStep.mk 73336 214096 0) $
    .split (unitState 5 88 73336 220563 0 .cone false (0)) (InternalStep.mk 67012 220493 0) $
    .split (unitState 5 87 67012 226817 0 .cone false (0)) (InternalStep.mk 60900 226722 0) $
    .split (unitState 5 86 60900 232834 0 .cone false (0)) (InternalStep.mk 54997 232708 0) $
    .split (unitState 5 85 54997 238611 0 .cone false (0)) (InternalStep.mk 49317 238381 0) $
    .split (unitState 5 84 49317 244061 0 .cone false (0)) (InternalStep.mk 43785 244006 0) $
    .split (unitState 5 83 43785 249538 0 .cone false (0)) (InternalStep.mk 38429 249530 0) $
    .split (unitState 5 82 38429 254886 0 .cone false (0)) (InternalStep.mk 33292 254738 0) $
    .split (unitState 5 81 33292 259875 0 .cone false (0)) (InternalStep.mk 28350 259665 0) $
    .split (unitState 5 80 28350 264607 0 .cone false (0)) (InternalStep.mk 23536 264583 0) $
    .split (unitState 5 79 23536 269397 0 .cone false (0)) (InternalStep.mk 18960 269108 0) $
    .split (unitState 5 78 18960 273684 0 .cone false (0)) (InternalStep.mk 14508 273564 0) $
    .split (unitState 5 77 14508 278016 0 .cone false (0)) (InternalStep.mk 10241 277808 0) $
    .split (unitState 5 76 10241 282075 0 .cone false (0)) (InternalStep.mk 6080 282075 0) $
    .split (unitState 5 75 6080 286236 0 .cone false (0)) (InternalStep.mk 2115 286073 0) $
    .terminal (unitState 5 74 2115 290038 0 .cone false (0)) (.paired 283170 0 6868)
  right :=
    .split (unitState 112 4 11921 285898 281 .tangent true (0)) (InternalStep.mk 1 48879 0) $
    .split (unitState 112 3 1 60799 281 .cone true (0)) (InternalStep.mk 0 2146 0) $
    .terminal (unitState 112 2 0 2147 0 .cone true (0)) .square

def root_112_298663 : RootRecord where
  key := ⟨5, 112, 298663⟩
  split := ⟨false, 285899, 12764, unitBlocks 286, (210), 0⟩
  left :=
    .split (unitState 5 111 285899 11906 286 .enhanced false (210)) (InternalStep.mk 273504 11751 0) $
    .split (unitState 5 110 273504 24146 286 .cone false (0)) (InternalStep.mk 261657 23958 0) $
    .split (unitState 5 109 261657 35805 0 .cone false (0)) (InternalStep.mk 249937 35515 0) $
    .split (unitState 5 108 249937 47235 0 .cone false (0)) (InternalStep.mk 238464 47203 0) $
    .split (unitState 5 107 238464 58676 0 .cone false (0)) (InternalStep.mk 227375 58337 0) $
    .split (unitState 5 106 227375 69426 0 .cone false (0)) (InternalStep.mk 216505 69412 0) $
    .split (unitState 5 105 216505 80282 0 .cone false (0)) (InternalStep.mk 206031 79870 0) $
    .split (unitState 5 104 206031 90344 0 .cone false (0)) (InternalStep.mk 195754 90301 0) $
    .split (unitState 5 103 195754 100578 0 .cone false (0)) (InternalStep.mk 185812 100336 0) $
    .split (unitState 5 102 185812 110278 0 .cone false (0)) (InternalStep.mk 176103 110220 0) $
    .split (unitState 5 101 176103 119929 0 .cone false (0)) (InternalStep.mk 166751 119543 0) $
    .split (unitState 5 100 166751 128895 0 .cone false (0)) (InternalStep.mk 157595 128798 0) $
    .split (unitState 5 99 157595 137954 0 .cone false (0)) (InternalStep.mk 148698 137876 0) $
    .split (unitState 5 98 148698 146773 0 .cone false (0)) (InternalStep.mk 140042 146765 0) $
    .split (unitState 5 97 140042 155421 0 .cone false (0)) (InternalStep.mk 131726 155071 0) $
    .split (unitState 5 96 131726 163387 0 .cone false (0)) (InternalStep.mk 123576 163364 0) $
    .split (unitState 5 95 123576 171514 0 .cone false (0)) (InternalStep.mk 115729 171256 0) $
    .split (unitState 5 94 115729 179103 0 .cone false (0)) (InternalStep.mk 108100 178927 0) $
    .split (unitState 5 93 108100 186556 0 .cone false (0)) (InternalStep.mk 100719 186324 0) $
    .split (unitState 5 92 100719 193705 0 .cone false (0)) (InternalStep.mk 93518 193667 0) $
    .split (unitState 5 91 93518 200868 0 .cone false (0)) (InternalStep.mk 86541 200831 0) $
    .split (unitState 5 90 86541 207808 0 .cone false (0)) (InternalStep.mk 79803 207694 0) $
    .split (unitState 5 89 79803 214432 0 .cone false (0)) (InternalStep.mk 73336 214096 0) $
    .split (unitState 5 88 73336 220563 0 .cone false (0)) (InternalStep.mk 67012 220493 0) $
    .split (unitState 5 87 67012 226817 0 .cone false (0)) (InternalStep.mk 60900 226722 0) $
    .split (unitState 5 86 60900 232834 0 .cone false (0)) (InternalStep.mk 54997 232708 0) $
    .split (unitState 5 85 54997 238611 0 .cone false (0)) (InternalStep.mk 49317 238381 0) $
    .split (unitState 5 84 49317 244061 0 .cone false (0)) (InternalStep.mk 43785 244006 0) $
    .split (unitState 5 83 43785 249538 0 .cone false (0)) (InternalStep.mk 38429 249530 0) $
    .split (unitState 5 82 38429 254886 0 .cone false (0)) (InternalStep.mk 33292 254738 0) $
    .split (unitState 5 81 33292 259875 0 .cone false (0)) (InternalStep.mk 28350 259665 0) $
    .split (unitState 5 80 28350 264607 0 .cone false (0)) (InternalStep.mk 23536 264583 0) $
    .split (unitState 5 79 23536 269397 0 .cone false (0)) (InternalStep.mk 18960 269108 0) $
    .split (unitState 5 78 18960 273684 0 .cone false (0)) (InternalStep.mk 14508 273564 0) $
    .split (unitState 5 77 14508 278016 0 .cone false (0)) (InternalStep.mk 10241 277808 0) $
    .split (unitState 5 76 10241 282075 0 .cone false (0)) (InternalStep.mk 6080 282075 0) $
    .split (unitState 5 75 6080 286236 0 .cone false (0)) (InternalStep.mk 2115 286073 0) $
    .terminal (unitState 5 74 2115 290038 0 .cone false (0)) (.paired 283170 0 6868)
  right :=
    .split (unitState 112 4 11906 285899 286 .tangent true (0)) (InternalStep.mk 1 48879 0) $
    .split (unitState 112 3 1 60784 286 .cone true (0)) (InternalStep.mk 0 2146 0) $
    .terminal (unitState 112 2 0 2147 0 .cone true (0)) .square

def root_113_309122 : RootRecord where
  key := ⟨5, 113, 309122⟩
  split := ⟨false, 296023, 13099, unitBlocks 257, (-386), 0⟩
  left :=
    .split (unitState 5 112 296023 12328 257 .enhanced false (-386)) (InternalStep.mk 283276 12268 0) $
    .split (unitState 5 111 283276 25015 257 .cone false (0)) (InternalStep.mk 271062 24912 0) $
    .split (unitState 5 110 271062 37126 0 .cone false (0)) (InternalStep.mk 258962 37082 0) $
    .split (unitState 5 109 258962 49182 0 .cone false (0)) (InternalStep.mk 247212 49010 0) $
    .split (unitState 5 108 247212 60760 0 .cone false (0)) (InternalStep.mk 235737 60735 0) $
    .split (unitState 5 107 235737 72210 0 .cone false (0)) (InternalStep.mk 224593 72088 0) $
    .split (unitState 5 106 224593 83232 0 .cone false (0)) (InternalStep.mk 213749 83114 0) $
    .split (unitState 5 105 213749 93958 0 .cone false (0)) (InternalStep.mk 203196 93858 0) $
    .split (unitState 5 104 203196 104411 0 .cone false (0)) (InternalStep.mk 192920 104363 0) $
    .split (unitState 5 103 192920 114639 0 .cone false (0)) (InternalStep.mk 182928 114594 0) $
    .split (unitState 5 102 182928 124586 0 .cone false (0)) (InternalStep.mk 173247 124416 0) $
    .split (unitState 5 101 173247 134097 0 .cone false (0)) (InternalStep.mk 163822 133999 0) $
    .split (unitState 5 100 163822 143424 0 .cone false (0)) (InternalStep.mk 154645 143409 0) $
    .split (unitState 5 99 154645 152586 0 .cone false (0)) (InternalStep.mk 145728 152586 0) $
    .split (unitState 5 98 145728 161503 0 .cone false (0)) (InternalStep.mk 137102 161375 0) $
    .split (unitState 5 97 137102 170001 0 .cone false (0)) (InternalStep.mk 128719 169915 0) $
    .split (unitState 5 96 128719 178298 0 .cone false (0)) (InternalStep.mk 120576 178246 0) $
    .split (unitState 5 95 120576 186389 0 .cone false (0)) (InternalStep.mk 112689 186288 0) $
    .split (unitState 5 94 112689 194175 0 .cone false (0)) (InternalStep.mk 105045 194057 0) $
    .split (unitState 5 93 105045 201701 0 .cone false (0)) (InternalStep.mk 97650 201523 0) $
    .split (unitState 5 92 97650 208918 0 .cone false (0)) (InternalStep.mk 90459 208839 0) $
    .split (unitState 5 91 90459 216030 0 .cone false (0)) (InternalStep.mk 83538 215770 0) $
    .split (unitState 5 90 83538 222691 0 .cone false (0)) (InternalStep.mk 76788 222623 0) $
    .split (unitState 5 89 76788 229373 0 .cone false (0)) (InternalStep.mk 70310 229079 0) $
    .split (unitState 5 88 70310 235557 0 .cone false (0)) (InternalStep.mk 63976 235525 0) $
    .split (unitState 5 87 63976 241859 0 .cone false (0)) (InternalStep.mk 57855 241798 0) $
    .split (unitState 5 86 57855 247919 0 .cone false (0)) (InternalStep.mk 51944 247823 0) $
    .split (unitState 5 85 51944 253734 0 .cone false (0)) (InternalStep.mk 46257 253530 0) $
    .split (unitState 5 84 46257 259217 0 .cone false (0)) (InternalStep.mk 40719 259184 0) $
    .split (unitState 5 83 40719 264722 0 .cone false (0)) (InternalStep.mk 35441 264404 0) $
    .split (unitState 5 82 35441 269682 0 .cone false (0)) (InternalStep.mk 30299 269552 0) $
    .split (unitState 5 81 30299 274694 0 .cone false (0)) (InternalStep.mk 25353 274498 0) $
    .split (unitState 5 80 25353 279444 0 .cone false (0)) (InternalStep.mk 20536 279430 0) $
    .split (unitState 5 79 20536 284247 0 .cone false (0)) (InternalStep.mk 15958 283964 0) $
    .split (unitState 5 78 15958 288542 0 .cone false (0)) (InternalStep.mk 11505 288424 0) $
    .split (unitState 5 77 11505 292877 0 .cone false (0)) (InternalStep.mk 7238 292667 0) $
    .split (unitState 5 76 7238 296934 0 .cone false (0)) (InternalStep.mk 3078 296928 0) $
    .terminal (unitState 5 75 3078 301088 0 .cone false (0)) (.paired 297422 15 3636)
  right :=
    .split (unitState 113 4 12328 296023 257 .tangent true (0)) (InternalStep.mk 0 50266 0) $
    .split (unitState 113 3 0 62594 257 .cone true (0)) (InternalStep.mk 0 2185 0) $
    .terminal (unitState 113 2 0 2185 0 .cone true (0)) .square

def root_113_309123 : RootRecord where
  key := ⟨5, 113, 309123⟩
  split := ⟨false, 296024, 13099, unitBlocks 262, (180), 0⟩
  left :=
    .split (unitState 5 112 296024 12313 262 .enhanced false (180)) (InternalStep.mk 283276 12252 0) $
    .split (unitState 5 111 283276 25000 262 .cone false (0)) (InternalStep.mk 271062 24912 0) $
    .split (unitState 5 110 271062 37126 0 .cone false (0)) (InternalStep.mk 258962 37082 0) $
    .split (unitState 5 109 258962 49182 0 .cone false (0)) (InternalStep.mk 247212 49010 0) $
    .split (unitState 5 108 247212 60760 0 .cone false (0)) (InternalStep.mk 235737 60735 0) $
    .split (unitState 5 107 235737 72210 0 .cone false (0)) (InternalStep.mk 224593 72088 0) $
    .split (unitState 5 106 224593 83232 0 .cone false (0)) (InternalStep.mk 213749 83114 0) $
    .split (unitState 5 105 213749 93958 0 .cone false (0)) (InternalStep.mk 203196 93858 0) $
    .split (unitState 5 104 203196 104411 0 .cone false (0)) (InternalStep.mk 192920 104363 0) $
    .split (unitState 5 103 192920 114639 0 .cone false (0)) (InternalStep.mk 182928 114594 0) $
    .split (unitState 5 102 182928 124586 0 .cone false (0)) (InternalStep.mk 173247 124416 0) $
    .split (unitState 5 101 173247 134097 0 .cone false (0)) (InternalStep.mk 163822 133999 0) $
    .split (unitState 5 100 163822 143424 0 .cone false (0)) (InternalStep.mk 154645 143409 0) $
    .split (unitState 5 99 154645 152586 0 .cone false (0)) (InternalStep.mk 145728 152586 0) $
    .split (unitState 5 98 145728 161503 0 .cone false (0)) (InternalStep.mk 137102 161375 0) $
    .split (unitState 5 97 137102 170001 0 .cone false (0)) (InternalStep.mk 128719 169915 0) $
    .split (unitState 5 96 128719 178298 0 .cone false (0)) (InternalStep.mk 120576 178246 0) $
    .split (unitState 5 95 120576 186389 0 .cone false (0)) (InternalStep.mk 112689 186288 0) $
    .split (unitState 5 94 112689 194175 0 .cone false (0)) (InternalStep.mk 105045 194057 0) $
    .split (unitState 5 93 105045 201701 0 .cone false (0)) (InternalStep.mk 97650 201523 0) $
    .split (unitState 5 92 97650 208918 0 .cone false (0)) (InternalStep.mk 90459 208839 0) $
    .split (unitState 5 91 90459 216030 0 .cone false (0)) (InternalStep.mk 83538 215770 0) $
    .split (unitState 5 90 83538 222691 0 .cone false (0)) (InternalStep.mk 76788 222623 0) $
    .split (unitState 5 89 76788 229373 0 .cone false (0)) (InternalStep.mk 70310 229079 0) $
    .split (unitState 5 88 70310 235557 0 .cone false (0)) (InternalStep.mk 63976 235525 0) $
    .split (unitState 5 87 63976 241859 0 .cone false (0)) (InternalStep.mk 57855 241798 0) $
    .split (unitState 5 86 57855 247919 0 .cone false (0)) (InternalStep.mk 51944 247823 0) $
    .split (unitState 5 85 51944 253734 0 .cone false (0)) (InternalStep.mk 46257 253530 0) $
    .split (unitState 5 84 46257 259217 0 .cone false (0)) (InternalStep.mk 40719 259184 0) $
    .split (unitState 5 83 40719 264722 0 .cone false (0)) (InternalStep.mk 35441 264404 0) $
    .split (unitState 5 82 35441 269682 0 .cone false (0)) (InternalStep.mk 30299 269552 0) $
    .split (unitState 5 81 30299 274694 0 .cone false (0)) (InternalStep.mk 25353 274498 0) $
    .split (unitState 5 80 25353 279444 0 .cone false (0)) (InternalStep.mk 20536 279430 0) $
    .split (unitState 5 79 20536 284247 0 .cone false (0)) (InternalStep.mk 15958 283964 0) $
    .split (unitState 5 78 15958 288542 0 .cone false (0)) (InternalStep.mk 11505 288424 0) $
    .split (unitState 5 77 11505 292877 0 .cone false (0)) (InternalStep.mk 7238 292667 0) $
    .split (unitState 5 76 7238 296934 0 .cone false (0)) (InternalStep.mk 3078 296928 0) $
    .terminal (unitState 5 75 3078 301088 0 .cone false (0)) (.paired 297422 15 3636)
  right :=
    .split (unitState 113 4 12313 296024 262 .tangent true (0)) (InternalStep.mk 0 50266 0) $
    .split (unitState 113 3 0 62579 262 .cone true (0)) (InternalStep.mk 0 2185 0) $
    .terminal (unitState 113 2 0 2185 0 .cone true (0)) .square

def root_114_319855 : RootRecord where
  key := ⟨5, 114, 319855⟩
  split := ⟨false, 306415, 13440, unitBlocks 320, (-68), 0⟩
  left :=
    .split (unitState 5 113 306415 12480 320 .enhanced false (-68)) (InternalStep.mk 293348 12358 0) $
    .split (unitState 5 112 293348 25425 320 .cone false (0)) (InternalStep.mk 280840 25371 0) $
    .split (unitState 5 111 280840 37879 0 .cone false (0)) (InternalStep.mk 268509 37468 0) $
    .split (unitState 5 110 268509 49799 0 .cone false (0)) (InternalStep.mk 256432 49663 0) $
    .split (unitState 5 109 256432 61740 0 .cone false (0)) (InternalStep.mk 244705 61476 0) $
    .split (unitState 5 108 244705 73203 0 .cone false (0)) (InternalStep.mk 233226 73193 0) $
    .split (unitState 5 107 233226 84672 0 .cone false (0)) (InternalStep.mk 222132 84351 0) $
    .split (unitState 5 106 222132 95445 0 .cone false (0)) (InternalStep.mk 211258 95445 0) $
    .split (unitState 5 105 211258 106319 0 .cone false (0)) (InternalStep.mk 200781 105917 0) $
    .split (unitState 5 104 200781 116394 0 .cone false (0)) (InternalStep.mk 190502 116357 0) $
    .split (unitState 5 103 190502 126636 0 .cone false (0)) (InternalStep.mk 180559 126396 0) $
    .split (unitState 5 102 180559 136339 0 .cone false (0)) (InternalStep.mk 170850 136279 0) $
    .split (unitState 5 101 170850 145988 0 .cone false (0)) (InternalStep.mk 161499 145596 0) $
    .split (unitState 5 100 161499 154947 0 .cone false (0)) (InternalStep.mk 152320 154939 0) $
    .split (unitState 5 99 152320 164118 0 .cone false (0)) (InternalStep.mk 143451 163927 0) $
    .split (unitState 5 98 143451 172796 0 .cone false (0)) (InternalStep.mk 134799 172770 0) $
    .split (unitState 5 97 134799 181422 0 .cone false (0)) (InternalStep.mk 126488 181050 0) $
    .split (unitState 5 96 126488 189361 0 .cone false (0)) (InternalStep.mk 118344 189312 0) $
    .split (unitState 5 95 118344 197456 0 .cone false (0)) (InternalStep.mk 110504 197168 0) $
    .split (unitState 5 94 110504 205008 0 .cone false (0)) (InternalStep.mk 102836 204984 0) $
    .split (unitState 5 93 102836 212652 0 .cone false (0)) (InternalStep.mk 95418 212564 0) $
    .split (unitState 5 92 95418 219982 0 .cone false (0)) (InternalStep.mk 88228 219898 0) $
    .split (unitState 5 91 88228 227088 0 .cone false (0)) (InternalStep.mk 81263 227001 0) $
    .split (unitState 5 90 81263 233966 0 .cone false (0)) (InternalStep.mk 74538 233798 0) $
    .split (unitState 5 89 74538 240523 0 .cone false (0)) (InternalStep.mk 67996 240481 0) $
    .split (unitState 5 88 67996 247023 0 .cone false (0)) (InternalStep.mk 61666 246974 0) $
    .split (unitState 5 87 61666 253304 0 .cone false (0)) (InternalStep.mk 55593 253052 0) $
    .split (unitState 5 86 55593 259125 0 .cone false (0)) (InternalStep.mk 49665 259095 0) $
    .split (unitState 5 85 49665 265023 0 .cone false (0)) (InternalStep.mk 43962 264881 0) $
    .split (unitState 5 84 43962 270584 0 .cone false (0)) (InternalStep.mk 38430 270526 0) $
    .split (unitState 5 83 38430 276058 0 .cone false (0)) (InternalStep.mk 33117 275877 0) $
    .split (unitState 5 82 33117 281190 0 .cone false (0)) (InternalStep.mk 27962 281110 0) $
    .split (unitState 5 81 27962 286265 0 .cone false (0)) (InternalStep.mk 23004 286115 0) $
    .split (unitState 5 80 23004 291073 0 .cone false (0)) (InternalStep.mk 18196 291022 0) $
    .split (unitState 5 79 18196 295830 0 .cone false (0)) (InternalStep.mk 13588 295664 0) $
    .split (unitState 5 78 13588 300272 0 .cone false (0)) (InternalStep.mk 9126 300188 0) $
    .split (unitState 5 77 9126 304650 0 .cone false (0)) (InternalStep.mk 4851 304470 0) $
    .split (unitState 5 76 4851 308745 0 .cone false (0)) (InternalStep.mk 703 308690 0) $
    .terminal (unitState 5 75 703 312838 0 .cone false (0)) (.paired 299797 15 13011)
  right :=
    .split (unitState 114 4 12480 306415 320 .tangent true (0)) (InternalStep.mk 2 51423 0) $
    .split (unitState 114 3 2 63901 320 .cone true (0)) (InternalStep.mk 1 2146 0) $
    .terminal (unitState 114 2 1 2147 0 .cone true (0)) .square

def root_114_319856 : RootRecord where
  key := ⟨5, 114, 319856⟩
  split := ⟨false, 306416, 13440, unitBlocks 325, (503), 0⟩
  left :=
    .split (unitState 5 113 306416 12465 325 .enhanced false (503)) (InternalStep.mk 293348 12342 0) $
    .split (unitState 5 112 293348 25410 325 .cone false (0)) (InternalStep.mk 280840 25371 0) $
    .split (unitState 5 111 280840 37879 0 .cone false (0)) (InternalStep.mk 268509 37468 0) $
    .split (unitState 5 110 268509 49799 0 .cone false (0)) (InternalStep.mk 256432 49663 0) $
    .split (unitState 5 109 256432 61740 0 .cone false (0)) (InternalStep.mk 244705 61476 0) $
    .split (unitState 5 108 244705 73203 0 .cone false (0)) (InternalStep.mk 233226 73193 0) $
    .split (unitState 5 107 233226 84672 0 .cone false (0)) (InternalStep.mk 222132 84351 0) $
    .split (unitState 5 106 222132 95445 0 .cone false (0)) (InternalStep.mk 211258 95445 0) $
    .split (unitState 5 105 211258 106319 0 .cone false (0)) (InternalStep.mk 200781 105917 0) $
    .split (unitState 5 104 200781 116394 0 .cone false (0)) (InternalStep.mk 190502 116357 0) $
    .split (unitState 5 103 190502 126636 0 .cone false (0)) (InternalStep.mk 180559 126396 0) $
    .split (unitState 5 102 180559 136339 0 .cone false (0)) (InternalStep.mk 170850 136279 0) $
    .split (unitState 5 101 170850 145988 0 .cone false (0)) (InternalStep.mk 161499 145596 0) $
    .split (unitState 5 100 161499 154947 0 .cone false (0)) (InternalStep.mk 152320 154939 0) $
    .split (unitState 5 99 152320 164118 0 .cone false (0)) (InternalStep.mk 143451 163927 0) $
    .split (unitState 5 98 143451 172796 0 .cone false (0)) (InternalStep.mk 134799 172770 0) $
    .split (unitState 5 97 134799 181422 0 .cone false (0)) (InternalStep.mk 126488 181050 0) $
    .split (unitState 5 96 126488 189361 0 .cone false (0)) (InternalStep.mk 118344 189312 0) $
    .split (unitState 5 95 118344 197456 0 .cone false (0)) (InternalStep.mk 110504 197168 0) $
    .split (unitState 5 94 110504 205008 0 .cone false (0)) (InternalStep.mk 102836 204984 0) $
    .split (unitState 5 93 102836 212652 0 .cone false (0)) (InternalStep.mk 95418 212564 0) $
    .split (unitState 5 92 95418 219982 0 .cone false (0)) (InternalStep.mk 88228 219898 0) $
    .split (unitState 5 91 88228 227088 0 .cone false (0)) (InternalStep.mk 81263 227001 0) $
    .split (unitState 5 90 81263 233966 0 .cone false (0)) (InternalStep.mk 74538 233798 0) $
    .split (unitState 5 89 74538 240523 0 .cone false (0)) (InternalStep.mk 67996 240481 0) $
    .split (unitState 5 88 67996 247023 0 .cone false (0)) (InternalStep.mk 61666 246974 0) $
    .split (unitState 5 87 61666 253304 0 .cone false (0)) (InternalStep.mk 55593 253052 0) $
    .split (unitState 5 86 55593 259125 0 .cone false (0)) (InternalStep.mk 49665 259095 0) $
    .split (unitState 5 85 49665 265023 0 .cone false (0)) (InternalStep.mk 43962 264881 0) $
    .split (unitState 5 84 43962 270584 0 .cone false (0)) (InternalStep.mk 38430 270526 0) $
    .split (unitState 5 83 38430 276058 0 .cone false (0)) (InternalStep.mk 33117 275877 0) $
    .split (unitState 5 82 33117 281190 0 .cone false (0)) (InternalStep.mk 27962 281110 0) $
    .split (unitState 5 81 27962 286265 0 .cone false (0)) (InternalStep.mk 23004 286115 0) $
    .split (unitState 5 80 23004 291073 0 .cone false (0)) (InternalStep.mk 18196 291022 0) $
    .split (unitState 5 79 18196 295830 0 .cone false (0)) (InternalStep.mk 13588 295664 0) $
    .split (unitState 5 78 13588 300272 0 .cone false (0)) (InternalStep.mk 9126 300188 0) $
    .split (unitState 5 77 9126 304650 0 .cone false (0)) (InternalStep.mk 4851 304470 0) $
    .split (unitState 5 76 4851 308745 0 .cone false (0)) (InternalStep.mk 703 308690 0) $
    .terminal (unitState 5 75 703 312838 0 .cone false (0)) (.paired 299797 15 13011)
  right :=
    .split (unitState 114 4 12465 306416 325 .tangent true (0)) (InternalStep.mk 2 51423 0) $
    .split (unitState 114 3 2 63886 325 .cone true (0)) (InternalStep.mk 1 2146 0) $
    .terminal (unitState 114 2 1 2147 0 .cone true (0)) .square

def root_115_330864 : RootRecord where
  key := ⟨5, 115, 330864⟩
  split := ⟨false, 317077, 13787, unitBlocks 441, (-360), 0⟩
  left :=
    .split (unitState 5 114 317077 12464 441 .enhanced false (-360)) (InternalStep.mk 303696 12239 0) $
    .split (unitState 5 113 303696 25620 441 .cone false (0)) (InternalStep.mk 290975 25445 0) $
    .split (unitState 5 112 290975 38166 0 .cone false (0)) (InternalStep.mk 278236 38067 0) $
    .split (unitState 5 111 278236 50806 0 .cone false (0)) (InternalStep.mk 265845 50632 0) $
    .split (unitState 5 110 265845 63023 0 .cone false (0)) (InternalStep.mk 253737 63009 0) $
    .split (unitState 5 109 253737 75117 0 .cone false (0)) (InternalStep.mk 241980 74971 0) $
    .split (unitState 5 108 241980 86728 0 .cone false (0)) (InternalStep.mk 230499 86725 0) $
    .split (unitState 5 107 230499 98206 0 .cone false (0)) (InternalStep.mk 219350 98102 0) $
    .split (unitState 5 106 219350 109251 0 .cone false (0)) (InternalStep.mk 208502 109147 0) $
    .split (unitState 5 105 208502 119995 0 .cone false (0)) (InternalStep.mk 197946 119905 0) $
    .split (unitState 5 104 197946 130461 0 .cone false (0)) (InternalStep.mk 187668 130419 0) $
    .split (unitState 5 103 187668 140697 0 .cone false (0)) (InternalStep.mk 177675 140654 0) $
    .split (unitState 5 102 177675 150647 0 .cone false (0)) (InternalStep.mk 167994 150475 0) $
    .split (unitState 5 101 167994 160156 0 .cone false (0)) (InternalStep.mk 158570 160052 0) $
    .split (unitState 5 100 158570 169476 0 .cone false (0)) (InternalStep.mk 149395 169451 0) $
    .split (unitState 5 99 149395 178626 0 .cone false (0)) (InternalStep.mk 140481 178612 0) $
    .split (unitState 5 98 140481 187526 0 .cone false (0)) (InternalStep.mk 131859 187380 0) $
    .split (unitState 5 97 131859 196002 0 .cone false (0)) (InternalStep.mk 123481 195894 0) $
    .split (unitState 5 96 123481 204272 0 .cone false (0)) (InternalStep.mk 115344 204194 0) $
    .split (unitState 5 95 115344 212331 0 .cone false (0)) (InternalStep.mk 107464 212200 0) $
    .split (unitState 5 94 107464 220080 0 .cone false (0)) (InternalStep.mk 99828 219928 0) $
    .split (unitState 5 93 99828 227564 0 .cone false (0)) (InternalStep.mk 92442 227348 0) $
    .split (unitState 5 92 92442 234734 0 .cone false (0)) (InternalStep.mk 85238 234704 0) $
    .split (unitState 5 91 85238 241908 0 .cone false (0)) (InternalStep.mk 78260 241871 0) $
    .split (unitState 5 90 78260 248849 0 .cone false (0)) (InternalStep.mk 71523 248727 0) $
    .split (unitState 5 89 71523 255464 0 .cone false (0)) (InternalStep.mk 64970 255464 0) $
    .split (unitState 5 88 64970 262017 0 .cone false (0)) (InternalStep.mk 58630 262006 0) $
    .split (unitState 5 87 58630 268346 0 .cone false (0)) (InternalStep.mk 52548 268128 0) $
    .split (unitState 5 86 52548 274210 0 .cone false (0)) (InternalStep.mk 46612 274210 0) $
    .split (unitState 5 85 46612 280146 0 .cone false (0)) (InternalStep.mk 40902 280030 0) $
    .split (unitState 5 84 40902 285740 0 .cone false (0)) (InternalStep.mk 35364 285704 0) $
    .split (unitState 5 83 35364 291242 0 .cone false (0)) (InternalStep.mk 30046 291079 0) $
    .split (unitState 5 82 30046 296397 0 .cone false (0)) (InternalStep.mk 24887 296331 0) $
    .split (unitState 5 81 24887 301490 0 .cone false (0)) (InternalStep.mk 19926 301350 0) $
    .split (unitState 5 80 19926 306311 0 .cone false (0)) (InternalStep.mk 15116 306266 0) $
    .split (unitState 5 79 15116 311076 0 .cone false (0)) (InternalStep.mk 10507 310912 0) $
    .split (unitState 5 78 10507 315521 0 .cone false (0)) (InternalStep.mk 6045 315435 0) $
    .split (unitState 5 77 6045 319897 0 .cone false (0)) (InternalStep.mk 1771 319711 0) $
    .terminal (unitState 5 76 1771 323985 0 .cone false (0)) (.paired 314545 0 9440)
  right :=
    .split (unitState 115 4 12464 317077 441 .tangent true (0)) (InternalStep.mk 0 52942 0) $
    .split (unitState 115 3 0 65406 441 .cone true (0)) (InternalStep.mk 0 2262 0) $
    .terminal (unitState 115 2 0 2262 0 .cone true (0)) .square

def records09 : List RootRecord := [root_111_288471, root_112_298662, root_112_298663, root_113_309122, root_113_309123, root_114_319855, root_114_319856, root_115_330864]

set_option maxHeartbeats 6000000 in
private theorem records09_checked_impl : records09.all RootRecord.degreeFiveChecked = true := by decide +kernel

theorem records09_checked : records09.all RootRecord.degreeFiveChecked = true := records09_checked_impl

end
end BDD.GeneralDegree.DegreeFive.Bridge
