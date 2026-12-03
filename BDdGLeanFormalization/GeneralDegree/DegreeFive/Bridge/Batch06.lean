module

public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Support

import all Mathlib.Data.List.Sort

namespace BDD.GeneralDegree.DegreeFive.Bridge

@[expose] public section
open UnitTransfer

set_option maxRecDepth 8192

def root_99_185409 : RootRecord where
  key := ⟨5, 99, 185409⟩
  split := ⟨false, 176495, 8914, unitBlocks 58, (344), 0⟩
  left :=
    .split (unitState 5 98 176495 8740 58 .enhanced false (344)) (InternalStep.mk 167874 8602 0) $
    .split (unitState 5 97 167874 17223 58 .cone false (0)) (InternalStep.mk 159565 17031 0) $
    .split (unitState 5 96 159565 25340 0 .cone false (0)) (InternalStep.mk 151416 25325 0) $
    .split (unitState 5 95 151416 33474 0 .cone false (0)) (InternalStep.mk 143564 33248 0) $
    .split (unitState 5 94 143564 41100 0 .cone false (0)) (InternalStep.mk 135924 40980 0) $
    .split (unitState 5 93 135924 48620 0 .cone false (0)) (InternalStep.mk 128526 48468 0) $
    .split (unitState 5 92 128526 55866 0 .cone false (0)) (InternalStep.mk 121325 55841 0) $
    .split (unitState 5 91 121325 63042 0 .cone false (0)) (InternalStep.mk 114387 62864 0) $
    .split (unitState 5 90 114387 69802 0 .cone false (0)) (InternalStep.mk 107658 69666 0) $
    .split (unitState 5 89 107658 76395 0 .cone false (0)) (InternalStep.mk 101193 76065 0) $
    .split (unitState 5 88 101193 82530 0 .cone false (0)) (InternalStep.mk 94864 82494 0) $
    .split (unitState 5 87 94864 88823 0 .cone false (0)) (InternalStep.mk 88740 88790 0) $
    .split (unitState 5 86 88740 94914 0 .cone false (0)) (InternalStep.mk 82818 94878 0) $
    .split (unitState 5 85 82818 100800 0 .cone false (0)) (InternalStep.mk 77112 100688 0) $
    .split (unitState 5 84 77112 106394 0 .cone false (0)) (InternalStep.mk 71589 106319 0) $
    .split (unitState 5 83 71589 111842 0 .cone false (0)) (InternalStep.mk 66317 111518 0) $
    .split (unitState 5 82 66317 116790 0 .cone false (0)) (InternalStep.mk 61172 116690 0) $
    .split (unitState 5 81 61172 121835 0 .cone false (0)) (InternalStep.mk 56214 121705 0) $
    .split (unitState 5 80 56214 126663 0 .cone false (0)) (InternalStep.mk 51416 126593 0) $
    .split (unitState 5 79 51416 131391 0 .cone false (0)) (InternalStep.mk 46847 131092 0) $
    .split (unitState 5 78 46847 135661 0 .cone false (0)) (InternalStep.mk 42393 135567 0) $
    .split (unitState 5 77 42393 140021 0 .cone false (0)) (InternalStep.mk 38115 139875 0) $
    .split (unitState 5 76 38115 144153 0 .cone false (0)) (InternalStep.mk 33972 144101 0) $
    .split (unitState 5 75 33972 148244 0 .cone false (0)) (InternalStep.mk 30015 148069 0) $
    .split (unitState 5 74 30015 152026 0 .cone false (0)) (InternalStep.mk 26196 151902 0) $
    .split (unitState 5 73 26196 155721 0 .cone false (0)) (InternalStep.mk 22557 155467 0) $
    .split (unitState 5 72 22557 159106 0 .cone false (0)) (InternalStep.mk 19008 159062 0) $
    .split (unitState 5 71 19008 162611 0 .cone false (0)) (InternalStep.mk 15620 162482 0) $
    .split (unitState 5 70 15620 165870 0 .cone false (0)) (InternalStep.mk 12369 165736 0) $
    .split (unitState 5 69 12369 168987 0 .cone false (0)) (InternalStep.mk 9246 168869 0) $
    .split (unitState 5 68 9246 171992 0 .cone false (0)) (InternalStep.mk 6222 171990 0) $
    .split (unitState 5 67 6222 175014 0 .cone false (0)) (InternalStep.mk 3350 174905 0) $
    .split (unitState 5 66 3350 177777 0 .cone false (0)) (InternalStep.mk 594 177689 0) $
    .terminal (unitState 5 65 594 180445 0 .cone false (0)) (.paired 172306 13 8113)
  right :=
    .split (unitState 99 4 8740 176495 58 .tangent true (0)) (InternalStep.mk 2 33864 0) $
    .split (unitState 99 3 2 42602 58 .cone true (0)) (InternalStep.mk 1 1616 0) $
    .terminal (unitState 99 2 1 1617 0 .cone true (0)) .square

def root_100_192735 : RootRecord where
  key := ⟨5, 100, 192735⟩
  split := ⟨false, 183557, 9178, unitBlocks 37, (-411), 0⟩
  left :=
    .split (unitState 5 99 183557 9067 37 .enhanced false (-411)) (InternalStep.mk 174735 8707 0) $
    .split (unitState 5 98 174735 17529 37 .cone false (0)) (InternalStep.mk 166110 17520 0) $
    .split (unitState 5 97 166110 26145 0 .cone false (0)) (InternalStep.mk 157722 26091 0) $
    .split (unitState 5 96 157722 34479 0 .cone false (0)) (InternalStep.mk 149592 34388 0) $
    .split (unitState 5 95 149592 42518 0 .cone false (0)) (InternalStep.mk 141759 42216 0) $
    .split (unitState 5 94 141759 50049 0 .cone false (0)) (InternalStep.mk 134091 50039 0) $
    .split (unitState 5 93 134091 57707 0 .cone false (0)) (InternalStep.mk 126666 57661 0) $
    .split (unitState 5 92 126666 65086 0 .cone false (0)) (InternalStep.mk 119462 65072 0) $
    .split (unitState 5 91 119462 72276 0 .cone false (0)) (InternalStep.mk 112567 71927 0) $
    .split (unitState 5 90 112567 78822 0 .cone false (0)) (InternalStep.mk 105813 78784 0) $
    .split (unitState 5 89 105813 85538 0 .cone false (0)) (InternalStep.mk 99324 85302 0) $
    .split (unitState 5 88 99324 91791 0 .cone false (0)) (InternalStep.mk 92994 91758 0) $
    .split (unitState 5 87 92994 98088 0 .cone false (0)) (InternalStep.mk 86913 97884 0) $
    .split (unitState 5 86 86913 103965 0 .cone false (0)) (InternalStep.mk 81012 103845 0) $
    .split (unitState 5 85 81012 109746 0 .cone false (0)) (InternalStep.mk 75327 109550 0) $
    .split (unitState 5 84 75327 115235 0 .cone false (0)) (InternalStep.mk 69804 115159 0) $
    .split (unitState 5 83 69804 120682 0 .cone false (0)) (InternalStep.mk 64491 120519 0) $
    .split (unitState 5 82 64491 125832 0 .cone false (0)) (InternalStep.mk 59327 125806 0) $
    .split (unitState 5 81 59327 130970 0 .cone false (0)) (InternalStep.mk 54351 130910 0) $
    .split (unitState 5 80 54351 135886 0 .cone false (0)) (InternalStep.mk 49536 135882 0) $
    .split (unitState 5 79 49536 140697 0 .cone false (0)) (InternalStep.mk 44951 140460 0) $
    .split (unitState 5 78 44951 145045 0 .cone false (0)) (InternalStep.mk 40482 145009 0) $
    .split (unitState 5 77 40482 149478 0 .cone false (0)) (InternalStep.mk 36190 149386 0) $
    .split (unitState 5 76 36190 153678 0 .cone false (0)) (InternalStep.mk 32034 153676 0) $
    .split (unitState 5 75 32034 157832 0 .cone false (0)) (InternalStep.mk 28065 157703 0) $
    .split (unitState 5 74 28065 161672 0 .cone false (0)) (InternalStep.mk 24235 161590 0) $
    .split (unitState 5 73 24235 165420 0 .cone false (0)) (InternalStep.mk 20586 165204 0) $
    .split (unitState 5 72 20586 168853 0 .cone false (0)) (InternalStep.mk 17028 168843 0) $
    .split (unitState 5 71 17028 172401 0 .cone false (0)) (InternalStep.mk 13632 172302 0) $
    .split (unitState 5 70 13632 175698 0 .cone false (0)) (InternalStep.mk 10374 175590 0) $
    .split (unitState 5 69 10374 178848 0 .cone false (0)) (InternalStep.mk 7245 178752 0) $
    .split (unitState 5 68 7245 181881 0 .cone false (0)) (InternalStep.mk 4233 181830 0) $
    .split (unitState 5 67 4233 184842 0 .cone false (0)) (InternalStep.mk 1340 184814 0) $
    .terminal (unitState 5 66 1340 187707 0 .cone false (0)) (.paired 182039 0 5668)
  right :=
    .split (unitState 100 4 9067 183557 37 .tangent true (0)) (InternalStep.mk 3 34812 0) $
    .split (unitState 100 3 3 43876 37 .cone true (0)) (InternalStep.mk 0 1714 0) $
    .terminal (unitState 100 2 0 1717 0 .cone true (0)) .square

def root_100_192736 : RootRecord where
  key := ⟨5, 100, 192736⟩
  split := ⟨false, 183558, 9178, unitBlocks 42, (90), 0⟩
  left :=
    .split (unitState 5 99 183558 9052 42 .enhanced false (90)) (InternalStep.mk 174735 8691 0) $
    .split (unitState 5 98 174735 17514 42 .cone false (0)) (InternalStep.mk 166159 17326 0) $
    .split (unitState 5 97 166159 25902 0 .cone false (0)) (InternalStep.mk 157819 25658 0) $
    .split (unitState 5 96 157819 33998 0 .cone false (0)) (InternalStep.mk 149688 33911 0) $
    .split (unitState 5 95 149688 42042 0 .cone false (0)) (InternalStep.mk 141854 41744 0) $
    .split (unitState 5 94 141854 49578 0 .cone false (0)) (InternalStep.mk 134185 49572 0) $
    .split (unitState 5 93 134185 57241 0 .cone false (0)) (InternalStep.mk 126759 57199 0) $
    .split (unitState 5 92 126759 64625 0 .cone false (0)) (InternalStep.mk 119554 64615 0) $
    .split (unitState 5 91 119554 71820 0 .cone false (0)) (InternalStep.mk 112658 71475 0) $
    .split (unitState 5 90 112658 78371 0 .cone false (0)) (InternalStep.mk 105903 78337 0) $
    .split (unitState 5 89 105903 85092 0 .cone false (0)) (InternalStep.mk 99413 84860 0) $
    .split (unitState 5 88 99413 91350 0 .cone false (0)) (InternalStep.mk 93082 91321 0) $
    .split (unitState 5 87 93082 97652 0 .cone false (0)) (InternalStep.mk 87000 97452 0) $
    .split (unitState 5 86 87000 103534 0 .cone false (0)) (InternalStep.mk 81098 103418 0) $
    .split (unitState 5 85 81098 109320 0 .cone false (0)) (InternalStep.mk 75412 109128 0) $
    .split (unitState 5 84 75412 114814 0 .cone false (0)) (InternalStep.mk 69888 114742 0) $
    .split (unitState 5 83 69888 120266 0 .cone false (0)) (InternalStep.mk 64574 120107 0) $
    .split (unitState 5 82 64574 125421 0 .cone false (0)) (InternalStep.mk 59409 125399 0) $
    .split (unitState 5 81 59409 130564 0 .cone false (0)) (InternalStep.mk 54432 130508 0) $
    .split (unitState 5 80 54432 135485 0 .cone false (0)) (InternalStep.mk 49616 135485 0) $
    .split (unitState 5 79 49616 140301 0 .cone false (0)) (InternalStep.mk 45030 140068 0) $
    .split (unitState 5 78 45030 144654 0 .cone false (0)) (InternalStep.mk 40560 144622 0) $
    .split (unitState 5 77 40560 149092 0 .cone false (0)) (InternalStep.mk 36267 149004 0) $
    .split (unitState 5 76 36267 153297 0 .cone false (0)) (InternalStep.mk 32129 153224 0) $
    .split (unitState 5 75 32129 157362 0 .cone false (0)) (InternalStep.mk 28140 157312 0) $
    .split (unitState 5 74 28140 161301 0 .cone false (0)) (InternalStep.mk 24309 161223 0) $
    .split (unitState 5 73 24309 165054 0 .cone false (0)) (InternalStep.mk 20659 164842 0) $
    .split (unitState 5 72 20659 168492 0 .cone false (0)) (InternalStep.mk 17100 168486 0) $
    .split (unitState 5 71 17100 172045 0 .cone false (0)) (InternalStep.mk 13703 171950 0) $
    .split (unitState 5 70 13703 175347 0 .cone false (0)) (InternalStep.mk 10444 175243 0) $
    .split (unitState 5 69 10444 178502 0 .cone false (0)) (InternalStep.mk 7314 178410 0) $
    .split (unitState 5 68 7314 181540 0 .cone false (0)) (InternalStep.mk 4301 181493 0) $
    .split (unitState 5 67 4301 184506 0 .cone false (0)) (InternalStep.mk 1407 184482 0) $
    .terminal (unitState 5 66 1407 187376 0 .cone false (0)) (.paired 181972 0 5404)
  right :=
    .split (unitState 100 4 9052 183558 42 .tangent true (0)) (InternalStep.mk 3 34812 0) $
    .split (unitState 100 3 3 43861 42 .cone true (0)) (InternalStep.mk 0 1714 0) $
    .terminal (unitState 100 2 0 1717 0 .cone true (0)) .square

def root_101_200278 : RootRecord where
  key := ⟨5, 101, 200278⟩
  split := ⟨false, 190830, 9448, unitBlocks 360, (-208), 0⟩
  left :=
    .split (unitState 5 100 190830 8368 360 .enhanced false (-208)) (InternalStep.mk 181670 8302 0) $
    .split (unitState 5 99 181670 17462 360 .cone false (0)) (InternalStep.mk 173052 17369 0) $
    .split (unitState 5 98 173052 25987 0 .cone false (0)) (InternalStep.mk 164444 25799 0) $
    .split (unitState 5 97 164444 34407 0 .cone false (0)) (InternalStep.mk 156073 34285 0) $
    .split (unitState 5 96 156073 42656 0 .cone false (0)) (InternalStep.mk 147936 42592 0) $
    .split (unitState 5 95 147936 50729 0 .cone false (0)) (InternalStep.mk 140049 50640 0) $
    .split (unitState 5 94 140049 58527 0 .cone false (0)) (InternalStep.mk 132399 58445 0) $
    .split (unitState 5 93 132399 66095 0 .cone false (0)) (InternalStep.mk 124992 65977 0) $
    .split (unitState 5 92 124992 73384 0 .cone false (0)) (InternalStep.mk 117806 73298 0) $
    .split (unitState 5 91 117806 80484 0 .cone false (0)) (InternalStep.mk 110838 80423 0) $
    .split (unitState 5 90 110838 87391 0 .cone false (0)) (InternalStep.mk 104103 87277 0) $
    .split (unitState 5 89 104103 94012 0 .cone false (0)) (InternalStep.mk 97633 93700 0) $
    .split (unitState 5 88 97633 100170 0 .cone false (0)) (InternalStep.mk 91300 100148 0) $
    .split (unitState 5 87 91300 106481 0 .cone false (0)) (InternalStep.mk 85173 106458 0) $
    .split (unitState 5 86 85173 112585 0 .cone false (0)) (InternalStep.mk 79249 112555 0) $
    .split (unitState 5 85 79249 118479 0 .cone false (0)) (InternalStep.mk 73542 118369 0) $
    .split (unitState 5 84 73542 124076 0 .cone false (0)) (InternalStep.mk 68019 123999 0) $
    .split (unitState 5 83 68019 129522 0 .cone false (0)) (InternalStep.mk 62665 129520 0) $
    .split (unitState 5 82 62665 134874 0 .cone false (0)) (InternalStep.mk 57523 134760 0) $
    .split (unitState 5 81 57523 139902 0 .cone false (0)) (InternalStep.mk 52569 139754 0) $
    .split (unitState 5 80 52569 144708 0 .cone false (0)) (InternalStep.mk 47756 144695 0) $
    .split (unitState 5 79 47756 149508 0 .cone false (0)) (InternalStep.mk 43134 149416 0) $
    .split (unitState 5 78 43134 154038 0 .cone false (0)) (InternalStep.mk 38688 153910 0) $
    .split (unitState 5 77 38688 158356 0 .cone false (0)) (InternalStep.mk 34419 158172 0) $
    .split (unitState 5 76 34419 162441 0 .cone false (0)) (InternalStep.mk 30267 162422 0) $
    .split (unitState 5 75 30267 166574 0 .cone false (0)) (InternalStep.mk 26265 166574 0) $
    .split (unitState 5 74 26265 170576 0 .cone false (0)) (InternalStep.mk 22422 170544 0) $
    .split (unitState 5 73 22422 174387 0 .cone false (0)) (InternalStep.mk 18761 174217 0) $
    .split (unitState 5 72 18761 177878 0 .cone false (0)) (InternalStep.mk 15210 177839 0) $
    .split (unitState 5 71 15210 181390 0 .cone false (0)) (InternalStep.mk 11857 181120 0) $
    .split (unitState 5 70 11857 184473 0 .cone false (0)) (InternalStep.mk 8589 184403 0) $
    .split (unitState 5 69 8589 187671 0 .cone false (0)) (InternalStep.mk 5451 187609 0) $
    .split (unitState 5 68 5451 190747 0 .cone false (0)) (InternalStep.mk 2431 190726 0) $
    .terminal (unitState 5 67 2431 193746 0 .cone false (0)) (.paired 191896 0 1850)
  right :=
    .split (unitState 101 4 8368 190830 360 .tangent true (0)) (InternalStep.mk 0 36078 0) $
    .split (unitState 101 3 0 44446 360 .cone true (0)) (InternalStep.mk 0 1751 0) $
    .terminal (unitState 101 2 0 1751 0 .cone true (0)) .square

def root_101_200279 : RootRecord where
  key := ⟨5, 101, 200279⟩
  split := ⟨false, 190831, 9448, unitBlocks 365, (298), 0⟩
  left :=
    .split (unitState 5 100 190831 8353 365 .enhanced false (298)) (InternalStep.mk 181670 8286 0) $
    .split (unitState 5 99 181670 17447 365 .cone false (0)) (InternalStep.mk 173052 17369 0) $
    .split (unitState 5 98 173052 25987 0 .cone false (0)) (InternalStep.mk 164444 25799 0) $
    .split (unitState 5 97 164444 34407 0 .cone false (0)) (InternalStep.mk 156073 34285 0) $
    .split (unitState 5 96 156073 42656 0 .cone false (0)) (InternalStep.mk 147936 42592 0) $
    .split (unitState 5 95 147936 50729 0 .cone false (0)) (InternalStep.mk 140049 50640 0) $
    .split (unitState 5 94 140049 58527 0 .cone false (0)) (InternalStep.mk 132399 58445 0) $
    .split (unitState 5 93 132399 66095 0 .cone false (0)) (InternalStep.mk 124992 65977 0) $
    .split (unitState 5 92 124992 73384 0 .cone false (0)) (InternalStep.mk 117806 73298 0) $
    .split (unitState 5 91 117806 80484 0 .cone false (0)) (InternalStep.mk 110838 80423 0) $
    .split (unitState 5 90 110838 87391 0 .cone false (0)) (InternalStep.mk 104103 87277 0) $
    .split (unitState 5 89 104103 94012 0 .cone false (0)) (InternalStep.mk 97633 93700 0) $
    .split (unitState 5 88 97633 100170 0 .cone false (0)) (InternalStep.mk 91300 100148 0) $
    .split (unitState 5 87 91300 106481 0 .cone false (0)) (InternalStep.mk 85173 106458 0) $
    .split (unitState 5 86 85173 112585 0 .cone false (0)) (InternalStep.mk 79249 112555 0) $
    .split (unitState 5 85 79249 118479 0 .cone false (0)) (InternalStep.mk 73542 118369 0) $
    .split (unitState 5 84 73542 124076 0 .cone false (0)) (InternalStep.mk 68019 123999 0) $
    .split (unitState 5 83 68019 129522 0 .cone false (0)) (InternalStep.mk 62665 129520 0) $
    .split (unitState 5 82 62665 134874 0 .cone false (0)) (InternalStep.mk 57523 134760 0) $
    .split (unitState 5 81 57523 139902 0 .cone false (0)) (InternalStep.mk 52569 139754 0) $
    .split (unitState 5 80 52569 144708 0 .cone false (0)) (InternalStep.mk 47756 144695 0) $
    .split (unitState 5 79 47756 149508 0 .cone false (0)) (InternalStep.mk 43134 149416 0) $
    .split (unitState 5 78 43134 154038 0 .cone false (0)) (InternalStep.mk 38688 153910 0) $
    .split (unitState 5 77 38688 158356 0 .cone false (0)) (InternalStep.mk 34419 158172 0) $
    .split (unitState 5 76 34419 162441 0 .cone false (0)) (InternalStep.mk 30267 162422 0) $
    .split (unitState 5 75 30267 166574 0 .cone false (0)) (InternalStep.mk 26265 166574 0) $
    .split (unitState 5 74 26265 170576 0 .cone false (0)) (InternalStep.mk 22422 170544 0) $
    .split (unitState 5 73 22422 174387 0 .cone false (0)) (InternalStep.mk 18761 174217 0) $
    .split (unitState 5 72 18761 177878 0 .cone false (0)) (InternalStep.mk 15210 177839 0) $
    .split (unitState 5 71 15210 181390 0 .cone false (0)) (InternalStep.mk 11857 181120 0) $
    .split (unitState 5 70 11857 184473 0 .cone false (0)) (InternalStep.mk 8589 184403 0) $
    .split (unitState 5 69 8589 187671 0 .cone false (0)) (InternalStep.mk 5451 187609 0) $
    .split (unitState 5 68 5451 190747 0 .cone false (0)) (InternalStep.mk 2431 190726 0) $
    .terminal (unitState 5 67 2431 193746 0 .cone false (0)) (.paired 191896 0 1850)
  right :=
    .split (unitState 101 4 8353 190831 365 .tangent true (0)) (InternalStep.mk 0 36078 0) $
    .split (unitState 101 3 0 44431 365 .cone true (0)) (InternalStep.mk 0 1751 0) $
    .terminal (unitState 101 2 0 1751 0 .cone true (0)) .square

def root_102_208040 : RootRecord where
  key := ⟨5, 102, 208040⟩
  split := ⟨false, 198318, 9722, unitBlocks 198, (-126), 0⟩
  left :=
    .split (unitState 5 101 198318 9128 198 .enhanced false (-126)) (InternalStep.mk 188971 8734 0) $
    .split (unitState 5 100 188971 18081 198 .cone false (0)) (InternalStep.mk 179945 18072 0) $
    .split (unitState 5 99 179945 27098 0 .cone false (0)) (InternalStep.mk 171072 26934 0) $
    .split (unitState 5 98 171072 35807 0 .cone false (0)) (InternalStep.mk 162435 35733 0) $
    .split (unitState 5 97 162435 44370 0 .cone false (0)) (InternalStep.mk 154036 44358 0) $
    .split (unitState 5 96 154036 52757 0 .cone false (0)) (InternalStep.mk 145896 52704 0) $
    .split (unitState 5 95 145896 60844 0 .cone false (0)) (InternalStep.mk 138054 60576 0) $
    .split (unitState 5 94 138054 68418 0 .cone false (0)) (InternalStep.mk 130425 68252 0) $
    .split (unitState 5 93 130425 75881 0 .cone false (0)) (InternalStep.mk 123039 75679 0) $
    .split (unitState 5 92 123039 83065 0 .cone false (0)) (InternalStep.mk 115851 82986 0) $
    .split (unitState 5 91 115851 90174 0 .cone false (0)) (InternalStep.mk 108927 89938 0) $
    .split (unitState 5 90 108927 96862 0 .cone false (0)) (InternalStep.mk 102168 96842 0) $
    .split (unitState 5 89 102168 103601 0 .cone false (0)) (InternalStep.mk 95675 103379 0) $
    .split (unitState 5 88 95675 109872 0 .cone false (0)) (InternalStep.mk 89342 109849 0) $
    .split (unitState 5 87 89342 116182 0 .cone false (0)) (InternalStep.mk 83259 115984 0) $
    .split (unitState 5 86 83259 122067 0 .cone false (0)) (InternalStep.mk 77357 121949 0) $
    .split (unitState 5 85 77357 127851 0 .cone false (0)) (InternalStep.mk 71672 127653 0) $
    .split (unitState 5 84 71672 133338 0 .cone false (0)) (InternalStep.mk 66150 133256 0) $
    .split (unitState 5 83 66150 138778 0 .cone false (0)) (InternalStep.mk 60839 138605 0) $
    .split (unitState 5 82 60839 143916 0 .cone false (0)) (InternalStep.mk 55678 143876 0) $
    .split (unitState 5 81 55678 149037 0 .cone false (0)) (InternalStep.mk 50706 148959 0) $
    .split (unitState 5 80 50706 153931 0 .cone false (0)) (InternalStep.mk 45896 153905 0) $
    .split (unitState 5 79 45896 158715 0 .cone false (0)) (InternalStep.mk 41317 158452 0) $
    .split (unitState 5 78 41317 163031 0 .cone false (0)) (InternalStep.mk 36855 162965 0) $
    .split (unitState 5 77 36855 167427 0 .cone false (0)) (InternalStep.mk 32571 167301 0) $
    .split (unitState 5 76 32571 171585 0 .cone false (0)) (InternalStep.mk 28424 171545 0) $
    .split (unitState 5 75 28424 175692 0 .cone false (0)) (InternalStep.mk 24465 175521 0) $
    .split (unitState 5 74 24465 179480 0 .cone false (0)) (InternalStep.mk 20646 179352 0) $
    .split (unitState 5 73 20646 183171 0 .cone false (0)) (InternalStep.mk 17009 182905 0) $
    .split (unitState 5 72 17009 186542 0 .cone false (0)) (InternalStep.mk 13464 186478 0) $
    .split (unitState 5 71 13464 190023 0 .cone false (0)) (InternalStep.mk 10082 189866 0) $
    .split (unitState 5 70 10082 193248 0 .cone false (0)) (InternalStep.mk 6804 193216 0) $
    .split (unitState 5 69 6804 196494 0 .cone false (0)) (InternalStep.mk 3657 196466 0) $
    .split (unitState 5 68 3657 199613 0 .cone false (0)) (InternalStep.mk 646 199555 0) $
    .terminal (unitState 5 67 646 202566 0 .cone false (0)) (.paired 193681 0 8885)
  right :=
    .split (unitState 102 4 9128 198318 198 .tangent true (0)) (InternalStep.mk 4 36840 0) $
    .split (unitState 102 3 4 45964 198 .cone true (0)) (InternalStep.mk 1 1714 0) $
    .terminal (unitState 102 2 1 1717 0 .cone true (0)) .square

def root_102_208041 : RootRecord where
  key := ⟨5, 102, 208041⟩
  split := ⟨false, 198319, 9722, unitBlocks 203, (385), 0⟩
  left :=
    .split (unitState 5 101 198319 9113 203 .enhanced false (385)) (InternalStep.mk 188971 8718 0) $
    .split (unitState 5 100 188971 18066 203 .cone false (0)) (InternalStep.mk 179970 17973 0) $
    .split (unitState 5 99 179970 26974 0 .cone false (0)) (InternalStep.mk 171072 26909 0) $
    .split (unitState 5 98 171072 35807 0 .cone false (0)) (InternalStep.mk 162435 35733 0) $
    .split (unitState 5 97 162435 44370 0 .cone false (0)) (InternalStep.mk 154036 44358 0) $
    .split (unitState 5 96 154036 52757 0 .cone false (0)) (InternalStep.mk 145896 52704 0) $
    .split (unitState 5 95 145896 60844 0 .cone false (0)) (InternalStep.mk 138054 60576 0) $
    .split (unitState 5 94 138054 68418 0 .cone false (0)) (InternalStep.mk 130425 68252 0) $
    .split (unitState 5 93 130425 75881 0 .cone false (0)) (InternalStep.mk 123039 75679 0) $
    .split (unitState 5 92 123039 83065 0 .cone false (0)) (InternalStep.mk 115851 82986 0) $
    .split (unitState 5 91 115851 90174 0 .cone false (0)) (InternalStep.mk 108927 89938 0) $
    .split (unitState 5 90 108927 96862 0 .cone false (0)) (InternalStep.mk 102168 96842 0) $
    .split (unitState 5 89 102168 103601 0 .cone false (0)) (InternalStep.mk 95675 103379 0) $
    .split (unitState 5 88 95675 109872 0 .cone false (0)) (InternalStep.mk 89342 109849 0) $
    .split (unitState 5 87 89342 116182 0 .cone false (0)) (InternalStep.mk 83259 115984 0) $
    .split (unitState 5 86 83259 122067 0 .cone false (0)) (InternalStep.mk 77357 121949 0) $
    .split (unitState 5 85 77357 127851 0 .cone false (0)) (InternalStep.mk 71672 127653 0) $
    .split (unitState 5 84 71672 133338 0 .cone false (0)) (InternalStep.mk 66150 133256 0) $
    .split (unitState 5 83 66150 138778 0 .cone false (0)) (InternalStep.mk 60839 138605 0) $
    .split (unitState 5 82 60839 143916 0 .cone false (0)) (InternalStep.mk 55678 143876 0) $
    .split (unitState 5 81 55678 149037 0 .cone false (0)) (InternalStep.mk 50706 148959 0) $
    .split (unitState 5 80 50706 153931 0 .cone false (0)) (InternalStep.mk 45896 153905 0) $
    .split (unitState 5 79 45896 158715 0 .cone false (0)) (InternalStep.mk 41317 158452 0) $
    .split (unitState 5 78 41317 163031 0 .cone false (0)) (InternalStep.mk 36855 162965 0) $
    .split (unitState 5 77 36855 167427 0 .cone false (0)) (InternalStep.mk 32571 167301 0) $
    .split (unitState 5 76 32571 171585 0 .cone false (0)) (InternalStep.mk 28424 171545 0) $
    .split (unitState 5 75 28424 175692 0 .cone false (0)) (InternalStep.mk 24465 175521 0) $
    .split (unitState 5 74 24465 179480 0 .cone false (0)) (InternalStep.mk 20646 179352 0) $
    .split (unitState 5 73 20646 183171 0 .cone false (0)) (InternalStep.mk 17009 182905 0) $
    .split (unitState 5 72 17009 186542 0 .cone false (0)) (InternalStep.mk 13464 186478 0) $
    .split (unitState 5 71 13464 190023 0 .cone false (0)) (InternalStep.mk 10082 189866 0) $
    .split (unitState 5 70 10082 193248 0 .cone false (0)) (InternalStep.mk 6804 193216 0) $
    .split (unitState 5 69 6804 196494 0 .cone false (0)) (InternalStep.mk 3657 196466 0) $
    .split (unitState 5 68 3657 199613 0 .cone false (0)) (InternalStep.mk 646 199555 0) $
    .terminal (unitState 5 67 646 202566 0 .cone false (0)) (.paired 193681 0 8885)
  right :=
    .split (unitState 102 4 9113 198319 203 .tangent true (0)) (InternalStep.mk 4 36840 0) $
    .split (unitState 102 3 4 45949 203 .cone true (0)) (InternalStep.mk 1 1714 0) $
    .terminal (unitState 102 2 1 1717 0 .cone true (0)) .square

def root_103_216025 : RootRecord where
  key := ⟨5, 103, 216025⟩
  split := ⟨false, 206023, 10002, unitBlocks 331, (-276), 0⟩
  left :=
    .split (unitState 5 102 206023 9009 331 .enhanced false (-276)) (InternalStep.mk 196350 8822 0) $
    .split (unitState 5 101 196350 18495 331 .cone false (0)) (InternalStep.mk 187254 18096 0) $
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
    .split (unitState 103 4 9009 206023 331 .tangent true (0)) (InternalStep.mk 0 38228 0) $
    .split (unitState 103 3 0 47237 331 .cone true (0)) (InternalStep.mk 0 1820 0) $
    .terminal (unitState 103 2 0 1820 0 .cone true (0)) .square

def records06 : List RootRecord := [root_99_185409, root_100_192735, root_100_192736, root_101_200278, root_101_200279, root_102_208040, root_102_208041, root_103_216025]

set_option maxHeartbeats 6000000 in
private theorem records06_checked_impl : records06.all RootRecord.degreeFiveChecked = true := by decide +kernel

theorem records06_checked : records06.all RootRecord.degreeFiveChecked = true := records06_checked_impl

end
end BDD.GeneralDegree.DegreeFive.Bridge
