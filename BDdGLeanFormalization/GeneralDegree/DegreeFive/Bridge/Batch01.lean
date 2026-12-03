module

public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Support

import all Mathlib.Data.List.Sort

namespace BDD.GeneralDegree.DegreeFive.Bridge

@[expose] public section
open UnitTransfer

set_option maxRecDepth 8192

def root_79_77959 : RootRecord where
  key := ⟨5, 79, 77959⟩
  split := ⟨false, 73318, 4641, unitBlocks 167, (-252), 0⟩
  left :=
    .split (unitState 5 78 73318 4140 167 .enhanced false (-252)) (InternalStep.mk 68874 4029 0) $
    .split (unitState 5 77 68874 8473 167 .cone false (0)) (InternalStep.mk 64757 8210 0) $
    .split (unitState 5 76 64757 12327 0 .cone false (0)) (InternalStep.mk 60610 12309 0) $
    .split (unitState 5 75 60610 16456 0 .cone false (0)) (InternalStep.mk 56640 16351 0) $
    .split (unitState 5 74 56640 20321 0 .cone false (0)) (InternalStep.mk 52799 20303 0) $
    .split (unitState 5 73 52799 24144 0 .cone false (0)) (InternalStep.mk 49129 24032 0) $
    .split (unitState 5 72 49129 27702 0 .cone false (0)) (InternalStep.mk 45576 27694 0) $
    .split (unitState 5 71 45576 31247 0 .cone false (0)) (InternalStep.mk 42174 31194 0) $
    .split (unitState 5 70 42174 34596 0 .cone false (0)) (InternalStep.mk 38899 34578 0) $
    .split (unitState 5 69 38899 37853 0 .cone false (0)) (InternalStep.mk 35811 37619 0) $
    .split (unitState 5 68 35811 40707 0 .cone false (0)) (InternalStep.mk 32793 40704 0) $
    .split (unitState 5 67 32793 43722 0 .cone false (0)) (InternalStep.mk 29949 43526 0) $
    .split (unitState 5 66 29949 46370 0 .cone false (0)) (InternalStep.mk 27192 46310 0) $
    .split (unitState 5 65 27192 49067 0 .cone false (0)) (InternalStep.mk 24583 48889 0) $
    .split (unitState 5 64 24583 51498 0 .cone false (0)) (InternalStep.mk 22048 51480 0) $
    .split (unitState 5 63 22048 54015 0 .cone false (0)) (InternalStep.mk 19656 53872 0) $
    .split (unitState 5 62 19656 56264 0 .cone false (0)) (InternalStep.mk 17360 56168 0) $
    .split (unitState 5 61 17360 58464 0 .cone false (0)) (InternalStep.mk 15189 58288 0) $
    .split (unitState 5 60 15189 60459 0 .cone false (0)) (InternalStep.mk 13077 60450 0) $
    .split (unitState 5 59 13077 62562 0 .cone false (0)) (InternalStep.mk 11092 62440 0) $
    .split (unitState 5 58 11092 64425 0 .cone false (0)) (InternalStep.mk 9193 64339 0) $
    .split (unitState 5 57 9193 66238 0 .cone false (0)) (InternalStep.mk 7410 66058 0) $
    .split (unitState 5 56 7410 67841 0 .cone false (0)) (InternalStep.mk 5684 67787 0) $
    .split (unitState 5 55 5684 69513 0 .cone false (0)) (InternalStep.mk 4081 69314 0) $
    .split (unitState 5 54 4081 70917 0 .cone false (0)) (InternalStep.mk 2511 70915 0) $
    .split (unitState 5 53 2511 72485 0 .cone false (0)) (InternalStep.mk 1060 72331 0) $
    .terminal (unitState 5 52 1060 73782 0 .cone false (0)) (.paired 72398 0 1384)
  right :=
    .split (unitState 79 4 4140 73318 167 .tangent true (0)) (InternalStep.mk 0 17499 0) $
    .split (unitState 79 3 0 21639 167 .cone true (0)) (InternalStep.mk 0 1080 0) $
    .terminal (unitState 79 2 0 1080 0 .cone true (0)) .square

def root_79_77960 : RootRecord where
  key := ⟨5, 79, 77960⟩
  split := ⟨false, 73319, 4641, unitBlocks 172, (144), 0⟩
  left :=
    .split (unitState 5 78 73319 4125 172 .enhanced false (144)) (InternalStep.mk 68874 4013 0) $
    .split (unitState 5 77 68874 8458 172 .cone false (0)) (InternalStep.mk 64757 8210 0) $
    .split (unitState 5 76 64757 12327 0 .cone false (0)) (InternalStep.mk 60610 12309 0) $
    .split (unitState 5 75 60610 16456 0 .cone false (0)) (InternalStep.mk 56640 16351 0) $
    .split (unitState 5 74 56640 20321 0 .cone false (0)) (InternalStep.mk 52799 20303 0) $
    .split (unitState 5 73 52799 24144 0 .cone false (0)) (InternalStep.mk 49129 24032 0) $
    .split (unitState 5 72 49129 27702 0 .cone false (0)) (InternalStep.mk 45576 27694 0) $
    .split (unitState 5 71 45576 31247 0 .cone false (0)) (InternalStep.mk 42174 31194 0) $
    .split (unitState 5 70 42174 34596 0 .cone false (0)) (InternalStep.mk 38899 34578 0) $
    .split (unitState 5 69 38899 37853 0 .cone false (0)) (InternalStep.mk 35811 37619 0) $
    .split (unitState 5 68 35811 40707 0 .cone false (0)) (InternalStep.mk 32793 40704 0) $
    .split (unitState 5 67 32793 43722 0 .cone false (0)) (InternalStep.mk 29949 43526 0) $
    .split (unitState 5 66 29949 46370 0 .cone false (0)) (InternalStep.mk 27192 46310 0) $
    .split (unitState 5 65 27192 49067 0 .cone false (0)) (InternalStep.mk 24583 48889 0) $
    .split (unitState 5 64 24583 51498 0 .cone false (0)) (InternalStep.mk 22048 51480 0) $
    .split (unitState 5 63 22048 54015 0 .cone false (0)) (InternalStep.mk 19656 53872 0) $
    .split (unitState 5 62 19656 56264 0 .cone false (0)) (InternalStep.mk 17360 56168 0) $
    .split (unitState 5 61 17360 58464 0 .cone false (0)) (InternalStep.mk 15189 58288 0) $
    .split (unitState 5 60 15189 60459 0 .cone false (0)) (InternalStep.mk 13077 60450 0) $
    .split (unitState 5 59 13077 62562 0 .cone false (0)) (InternalStep.mk 11092 62440 0) $
    .split (unitState 5 58 11092 64425 0 .cone false (0)) (InternalStep.mk 9193 64339 0) $
    .split (unitState 5 57 9193 66238 0 .cone false (0)) (InternalStep.mk 7410 66058 0) $
    .split (unitState 5 56 7410 67841 0 .cone false (0)) (InternalStep.mk 5684 67787 0) $
    .split (unitState 5 55 5684 69513 0 .cone false (0)) (InternalStep.mk 4081 69314 0) $
    .split (unitState 5 54 4081 70917 0 .cone false (0)) (InternalStep.mk 2511 70915 0) $
    .split (unitState 5 53 2511 72485 0 .cone false (0)) (InternalStep.mk 1060 72331 0) $
    .terminal (unitState 5 52 1060 73782 0 .cone false (0)) (.paired 72398 0 1384)
  right :=
    .split (unitState 79 4 4125 73319 172 .tangent true (0)) (InternalStep.mk 0 17499 0) $
    .split (unitState 79 3 0 21624 172 .cone true (0)) (InternalStep.mk 0 1080 0) $
    .terminal (unitState 79 2 0 1080 0 .cone true (0)) .square

def root_80_81799 : RootRecord where
  key := ⟨5, 80, 81799⟩
  split := ⟨false, 76987, 4812, unitBlocks 86, (-118), 0⟩
  left :=
    .split (unitState 5 79 76987 4554 86 .enhanced false (-118)) (InternalStep.mk 72364 4487 0) $
    .split (unitState 5 78 72364 9110 86 .cone false (0)) (InternalStep.mk 67977 9026 0) $
    .split (unitState 5 77 67977 13413 0 .cone false (0)) (InternalStep.mk 63679 13363 0) $
    .split (unitState 5 76 63679 17661 0 .cone false (0)) (InternalStep.mk 59546 17587 0) $
    .split (unitState 5 75 59546 21720 0 .cone false (0)) (InternalStep.mk 55590 21559 0) $
    .split (unitState 5 74 55590 25515 0 .cone false (0)) (InternalStep.mk 51763 25441 0) $
    .split (unitState 5 73 51763 29268 0 .cone false (0)) (InternalStep.mk 48107 29100 0) $
    .split (unitState 5 72 48107 32756 0 .cone false (0)) (InternalStep.mk 44568 32692 0) $
    .split (unitState 5 71 44568 36231 0 .cone false (0)) (InternalStep.mk 41180 36122 0) $
    .split (unitState 5 70 41180 39510 0 .cone false (0)) (InternalStep.mk 37919 39436 0) $
    .split (unitState 5 69 37919 42697 0 .cone false (0)) (InternalStep.mk 34776 42679 0) $
    .split (unitState 5 68 34776 45822 0 .cone false (0)) (InternalStep.mk 31773 45759 0) $
    .split (unitState 5 67 31773 48762 0 .cone false (0)) (InternalStep.mk 28944 48506 0) $
    .split (unitState 5 66 28944 51335 0 .cone false (0)) (InternalStep.mk 26202 51215 0) $
    .split (unitState 5 65 26202 53957 0 .cone false (0)) (InternalStep.mk 23608 53719 0) $
    .split (unitState 5 64 23608 56313 0 .cone false (0)) (InternalStep.mk 21072 56298 0) $
    .split (unitState 5 63 21072 58834 0 .cone false (0)) (InternalStep.mk 18648 58816 0) $
    .split (unitState 5 62 18648 61240 0 .cone false (0)) (InternalStep.mk 16337 61202 0) $
    .split (unitState 5 61 16337 63513 0 .cone false (0)) (InternalStep.mk 14152 63391 0) $
    .split (unitState 5 60 14152 65576 0 .cone false (0)) (InternalStep.mk 12042 65558 0) $
    .split (unitState 5 59 12042 67668 0 .cone false (0)) (InternalStep.mk 10030 67651 0) $
    .split (unitState 5 58 10030 69663 0 .cone false (0)) (InternalStep.mk 8120 69619 0) $
    .split (unitState 5 57 8120 71529 0 .cone false (0)) (InternalStep.mk 6327 71387 0) $
    .split (unitState 5 56 6327 73180 0 .cone false (0)) (InternalStep.mk 4592 73160 0) $
    .split (unitState 5 55 4592 74895 0 .cone false (0)) (InternalStep.mk 2981 74726 0) $
    .split (unitState 5 54 2981 76337 0 .cone false (0)) (InternalStep.mk 1431 76255 0) $
    .terminal (unitState 5 53 1431 77805 0 .cone false (0)) (.paired 77571 0 234)
  right :=
    .split (unitState 80 4 4554 76987 86 .tangent true (0)) (InternalStep.mk 1 18099 0) $
    .split (unitState 80 3 1 22652 86 .cone true (0)) (InternalStep.mk 0 1106 0) $
    .terminal (unitState 80 2 0 1107 0 .cone true (0)) .square

def root_80_81800 : RootRecord where
  key := ⟨5, 80, 81800⟩
  split := ⟨false, 76988, 4812, unitBlocks 91, (283), 0⟩
  left :=
    .split (unitState 5 79 76988 4539 91 .enhanced false (283)) (InternalStep.mk 72364 4471 0) $
    .split (unitState 5 78 72364 9095 91 .cone false (0)) (InternalStep.mk 67977 9026 0) $
    .split (unitState 5 77 67977 13413 0 .cone false (0)) (InternalStep.mk 63679 13363 0) $
    .split (unitState 5 76 63679 17661 0 .cone false (0)) (InternalStep.mk 59546 17587 0) $
    .split (unitState 5 75 59546 21720 0 .cone false (0)) (InternalStep.mk 55590 21559 0) $
    .split (unitState 5 74 55590 25515 0 .cone false (0)) (InternalStep.mk 51763 25441 0) $
    .split (unitState 5 73 51763 29268 0 .cone false (0)) (InternalStep.mk 48107 29100 0) $
    .split (unitState 5 72 48107 32756 0 .cone false (0)) (InternalStep.mk 44568 32692 0) $
    .split (unitState 5 71 44568 36231 0 .cone false (0)) (InternalStep.mk 41180 36122 0) $
    .split (unitState 5 70 41180 39510 0 .cone false (0)) (InternalStep.mk 37919 39436 0) $
    .split (unitState 5 69 37919 42697 0 .cone false (0)) (InternalStep.mk 34776 42679 0) $
    .split (unitState 5 68 34776 45822 0 .cone false (0)) (InternalStep.mk 31773 45759 0) $
    .split (unitState 5 67 31773 48762 0 .cone false (0)) (InternalStep.mk 28944 48506 0) $
    .split (unitState 5 66 28944 51335 0 .cone false (0)) (InternalStep.mk 26202 51215 0) $
    .split (unitState 5 65 26202 53957 0 .cone false (0)) (InternalStep.mk 23608 53719 0) $
    .split (unitState 5 64 23608 56313 0 .cone false (0)) (InternalStep.mk 21072 56298 0) $
    .split (unitState 5 63 21072 58834 0 .cone false (0)) (InternalStep.mk 18648 58816 0) $
    .split (unitState 5 62 18648 61240 0 .cone false (0)) (InternalStep.mk 16337 61202 0) $
    .split (unitState 5 61 16337 63513 0 .cone false (0)) (InternalStep.mk 14152 63391 0) $
    .split (unitState 5 60 14152 65576 0 .cone false (0)) (InternalStep.mk 12042 65558 0) $
    .split (unitState 5 59 12042 67668 0 .cone false (0)) (InternalStep.mk 10030 67651 0) $
    .split (unitState 5 58 10030 69663 0 .cone false (0)) (InternalStep.mk 8120 69619 0) $
    .split (unitState 5 57 8120 71529 0 .cone false (0)) (InternalStep.mk 6327 71387 0) $
    .split (unitState 5 56 6327 73180 0 .cone false (0)) (InternalStep.mk 4592 73160 0) $
    .split (unitState 5 55 4592 74895 0 .cone false (0)) (InternalStep.mk 2981 74726 0) $
    .split (unitState 5 54 2981 76337 0 .cone false (0)) (InternalStep.mk 1431 76255 0) $
    .terminal (unitState 5 53 1431 77805 0 .cone false (0)) (.paired 77571 0 234)
  right :=
    .split (unitState 80 4 4539 76988 91 .tangent true (0)) (InternalStep.mk 1 18099 0) $
    .split (unitState 80 3 1 22637 91 .cone true (0)) (InternalStep.mk 0 1106 0) $
    .terminal (unitState 80 2 0 1107 0 .cone true (0)) .square

def root_81_85779 : RootRecord where
  key := ⟨5, 81, 85779⟩
  split := ⟨false, 80791, 4988, unitBlocks 270, (-28), 0⟩
  left :=
    .split (unitState 5 80 80791 4178 270 .enhanced false (-28)) (InternalStep.mk 75996 4115 0) $
    .split (unitState 5 79 75996 8910 270 .cone false (0)) (InternalStep.mk 71574 8856 0) $
    .split (unitState 5 78 71574 13278 0 .cone false (0)) (InternalStep.mk 67119 13204 0) $
    .split (unitState 5 77 67119 17659 0 .cone false (0)) (InternalStep.mk 62832 17565 0) $
    .split (unitState 5 76 62832 21852 0 .cone false (0)) (InternalStep.mk 58691 21809 0) $
    .split (unitState 5 75 58691 25950 0 .cone false (0)) (InternalStep.mk 54765 25670 0) $
    .split (unitState 5 74 54765 29596 0 .cone false (0)) (InternalStep.mk 50949 29478 0) $
    .split (unitState 5 73 50949 33294 0 .cone false (0)) (InternalStep.mk 47304 33082 0) $
    .split (unitState 5 72 47304 36727 0 .cone false (0)) (InternalStep.mk 43758 36690 0) $
    .split (unitState 5 71 43758 40236 0 .cone false (0)) (InternalStep.mk 40399 40012 0) $
    .split (unitState 5 70 40399 43371 0 .cone false (0)) (InternalStep.mk 37149 43253 0) $
    .split (unitState 5 69 37149 46503 0 .cone false (0)) (InternalStep.mk 34017 46441 0) $
    .split (unitState 5 68 34017 49573 0 .cone false (0)) (InternalStep.mk 31008 49533 0) $
    .split (unitState 5 67 31008 52542 0 .cone false (0)) (InternalStep.mk 28140 52439 0) $
    .split (unitState 5 66 28140 55307 0 .cone false (0)) (InternalStep.mk 25377 55269 0) $
    .split (unitState 5 65 25377 58032 0 .cone false (0)) (InternalStep.mk 22763 57872 0) $
    .split (unitState 5 64 22763 60486 0 .cone false (0)) (InternalStep.mk 20224 60482 0) $
    .split (unitState 5 63 20224 63021 0 .cone false (0)) (InternalStep.mk 17829 62888 0) $
    .split (unitState 5 62 17829 65283 0 .cone false (0)) (InternalStep.mk 15531 65193 0) $
    .split (unitState 5 61 15531 67491 0 .cone false (0)) (InternalStep.mk 13359 67317 0) $
    .split (unitState 5 60 13359 69489 0 .cone false (0)) (InternalStep.mk 11247 69478 0) $
    .split (unitState 5 59 11247 71590 0 .cone false (0)) (InternalStep.mk 9263 71462 0) $
    .split (unitState 5 58 9263 73446 0 .cone false (0)) (InternalStep.mk 7366 73350 0) $
    .split (unitState 5 57 7366 75247 0 .cone false (0)) (InternalStep.mk 5586 75053 0) $
    .split (unitState 5 56 5586 76833 0 .cone false (0)) (InternalStep.mk 3850 76816 0) $
    .split (unitState 5 55 3850 78552 0 .cone false (0)) (InternalStep.mk 2211 78492 0) $
    .split (unitState 5 54 2211 80131 0 .cone false (0)) (InternalStep.mk 648 80099 0) $
    .terminal (unitState 5 53 648 81662 0 .cone false (0)) (.paired 78354 0 3308)
  right :=
    .split (unitState 81 4 4178 80791 270 .tangent true (0)) (InternalStep.mk 1 18773 0) $
    .split (unitState 81 3 1 22950 270 .cone true (0)) (InternalStep.mk 1 1080 0) $
    .terminal (unitState 81 2 1 1080 0 .cone true (0)) .square

def root_81_85780 : RootRecord where
  key := ⟨5, 81, 85780⟩
  split := ⟨false, 80792, 4988, unitBlocks 275, (378), 0⟩
  left :=
    .split (unitState 5 80 80792 4163 275 .enhanced false (378)) (InternalStep.mk 75996 4099 0) $
    .split (unitState 5 79 75996 8895 275 .cone false (0)) (InternalStep.mk 71574 8856 0) $
    .split (unitState 5 78 71574 13278 0 .cone false (0)) (InternalStep.mk 67119 13204 0) $
    .split (unitState 5 77 67119 17659 0 .cone false (0)) (InternalStep.mk 62832 17565 0) $
    .split (unitState 5 76 62832 21852 0 .cone false (0)) (InternalStep.mk 58691 21809 0) $
    .split (unitState 5 75 58691 25950 0 .cone false (0)) (InternalStep.mk 54765 25670 0) $
    .split (unitState 5 74 54765 29596 0 .cone false (0)) (InternalStep.mk 50949 29478 0) $
    .split (unitState 5 73 50949 33294 0 .cone false (0)) (InternalStep.mk 47304 33082 0) $
    .split (unitState 5 72 47304 36727 0 .cone false (0)) (InternalStep.mk 43758 36690 0) $
    .split (unitState 5 71 43758 40236 0 .cone false (0)) (InternalStep.mk 40399 40012 0) $
    .split (unitState 5 70 40399 43371 0 .cone false (0)) (InternalStep.mk 37149 43253 0) $
    .split (unitState 5 69 37149 46503 0 .cone false (0)) (InternalStep.mk 34017 46441 0) $
    .split (unitState 5 68 34017 49573 0 .cone false (0)) (InternalStep.mk 31008 49533 0) $
    .split (unitState 5 67 31008 52542 0 .cone false (0)) (InternalStep.mk 28140 52439 0) $
    .split (unitState 5 66 28140 55307 0 .cone false (0)) (InternalStep.mk 25377 55269 0) $
    .split (unitState 5 65 25377 58032 0 .cone false (0)) (InternalStep.mk 22763 57872 0) $
    .split (unitState 5 64 22763 60486 0 .cone false (0)) (InternalStep.mk 20224 60482 0) $
    .split (unitState 5 63 20224 63021 0 .cone false (0)) (InternalStep.mk 17829 62888 0) $
    .split (unitState 5 62 17829 65283 0 .cone false (0)) (InternalStep.mk 15531 65193 0) $
    .split (unitState 5 61 15531 67491 0 .cone false (0)) (InternalStep.mk 13359 67317 0) $
    .split (unitState 5 60 13359 69489 0 .cone false (0)) (InternalStep.mk 11247 69478 0) $
    .split (unitState 5 59 11247 71590 0 .cone false (0)) (InternalStep.mk 9263 71462 0) $
    .split (unitState 5 58 9263 73446 0 .cone false (0)) (InternalStep.mk 7366 73350 0) $
    .split (unitState 5 57 7366 75247 0 .cone false (0)) (InternalStep.mk 5586 75053 0) $
    .split (unitState 5 56 5586 76833 0 .cone false (0)) (InternalStep.mk 3850 76816 0) $
    .split (unitState 5 55 3850 78552 0 .cone false (0)) (InternalStep.mk 2211 78492 0) $
    .split (unitState 5 54 2211 80131 0 .cone false (0)) (InternalStep.mk 648 80099 0) $
    .terminal (unitState 5 53 648 81662 0 .cone false (0)) (.paired 78354 0 3308)
  right :=
    .split (unitState 81 4 4163 80792 275 .tangent true (0)) (InternalStep.mk 1 18773 0) $
    .split (unitState 81 3 1 22935 275 .cone true (0)) (InternalStep.mk 1 1080 0) $
    .terminal (unitState 81 2 1 1080 0 .cone true (0)) .square

def root_82_89902 : RootRecord where
  key := ⟨5, 82, 89902⟩
  split := ⟨false, 84735, 5167, unitBlocks 63, (-135), 0⟩
  left :=
    .split (unitState 5 81 84735 4978 63 .enhanced false (-135)) (InternalStep.mk 79785 4833 0) $
    .split (unitState 5 80 79785 9783 63 .cone false (0)) (InternalStep.mk 75036 9723 0) $
    .split (unitState 5 79 75036 14472 0 .cone false (0)) (InternalStep.mk 70468 14184 0) $
    .split (unitState 5 78 70468 18752 0 .cone false (0)) (InternalStep.mk 66027 18622 0) $
    .split (unitState 5 77 66027 23063 0 .cone false (0)) (InternalStep.mk 61754 22913 0) $
    .split (unitState 5 76 61754 27186 0 .cone false (0)) (InternalStep.mk 57608 27162 0) $
    .split (unitState 5 75 57608 31308 0 .cone false (0)) (InternalStep.mk 53640 31193 0) $
    .split (unitState 5 74 53640 35161 0 .cone false (0)) (InternalStep.mk 49802 35129 0) $
    .split (unitState 5 73 49802 38967 0 .cone false (0)) (InternalStep.mk 46136 38837 0) $
    .split (unitState 5 72 46136 42503 0 .cone false (0)) (InternalStep.mk 42588 42473 0) $
    .split (unitState 5 71 42588 46021 0 .cone false (0)) (InternalStep.mk 39192 45942 0) $
    .split (unitState 5 70 39192 49338 0 .cone false (0)) (InternalStep.mk 35924 49290 0) $
    .split (unitState 5 69 35924 52558 0 .cone false (0)) (InternalStep.mk 32844 52290 0) $
    .split (unitState 5 68 32844 55370 0 .cone false (0)) (InternalStep.mk 29835 55329 0) $
    .split (unitState 5 67 29835 58338 0 .cone false (0)) (InternalStep.mk 27001 58100 0) $
    .split (unitState 5 66 27001 60934 0 .cone false (0)) (InternalStep.mk 24255 60828 0) $
    .split (unitState 5 65 24255 63574 0 .cone false (0)) (InternalStep.mk 21658 63346 0) $
    .split (unitState 5 64 21658 65943 0 .cone false (0)) (InternalStep.mk 19120 65934 0) $
    .split (unitState 5 63 19120 68472 0 .cone false (0)) (InternalStep.mk 16695 68456 0) $
    .split (unitState 5 62 16695 70881 0 .cone false (0)) (InternalStep.mk 14384 70841 0) $
    .split (unitState 5 61 14384 73152 0 .cone false (0)) (InternalStep.mk 12200 73024 0) $
    .split (unitState 5 60 12200 75208 0 .cone false (0)) (InternalStep.mk 10092 75180 0) $
    .split (unitState 5 59 10092 77288 0 .cone false (0)) (InternalStep.mk 8083 77257 0) $
    .split (unitState 5 58 8083 79266 0 .cone false (0)) (InternalStep.mk 6177 79204 0) $
    .split (unitState 5 57 6177 81110 0 .cone false (0)) (InternalStep.mk 4389 80946 0) $
    .split (unitState 5 56 4389 82734 0 .cone false (0)) (InternalStep.mk 2660 82688 0) $
    .split (unitState 5 55 2660 84417 0 .cone false (0)) (InternalStep.mk 1056 84218 0) $
    .terminal (unitState 5 54 1056 85822 0 .cone false (0)) (.paired 83798 0 2024)
  right :=
    .split (unitState 82 4 4978 84735 63 .tangent true (0)) (InternalStep.mk 2 19404 0) $
    .split (unitState 82 3 2 24380 63 .cone true (0)) (InternalStep.mk 0 1160 0) $
    .terminal (unitState 82 2 0 1162 0 .cone true (0)) .square

def root_82_89903 : RootRecord where
  key := ⟨5, 82, 89903⟩
  split := ⟨false, 84736, 5167, unitBlocks 68, (276), 0⟩
  left :=
    .split (unitState 5 81 84736 4963 68 .enhanced false (276)) (InternalStep.mk 79785 4817 0) $
    .split (unitState 5 80 79785 9768 68 .cone false (0)) (InternalStep.mk 75036 9723 0) $
    .split (unitState 5 79 75036 14472 0 .cone false (0)) (InternalStep.mk 70468 14184 0) $
    .split (unitState 5 78 70468 18752 0 .cone false (0)) (InternalStep.mk 66027 18622 0) $
    .split (unitState 5 77 66027 23063 0 .cone false (0)) (InternalStep.mk 61754 22913 0) $
    .split (unitState 5 76 61754 27186 0 .cone false (0)) (InternalStep.mk 57608 27162 0) $
    .split (unitState 5 75 57608 31308 0 .cone false (0)) (InternalStep.mk 53640 31193 0) $
    .split (unitState 5 74 53640 35161 0 .cone false (0)) (InternalStep.mk 49802 35129 0) $
    .split (unitState 5 73 49802 38967 0 .cone false (0)) (InternalStep.mk 46136 38837 0) $
    .split (unitState 5 72 46136 42503 0 .cone false (0)) (InternalStep.mk 42588 42473 0) $
    .split (unitState 5 71 42588 46021 0 .cone false (0)) (InternalStep.mk 39192 45942 0) $
    .split (unitState 5 70 39192 49338 0 .cone false (0)) (InternalStep.mk 35924 49290 0) $
    .split (unitState 5 69 35924 52558 0 .cone false (0)) (InternalStep.mk 32844 52290 0) $
    .split (unitState 5 68 32844 55370 0 .cone false (0)) (InternalStep.mk 29835 55329 0) $
    .split (unitState 5 67 29835 58338 0 .cone false (0)) (InternalStep.mk 27001 58100 0) $
    .split (unitState 5 66 27001 60934 0 .cone false (0)) (InternalStep.mk 24255 60828 0) $
    .split (unitState 5 65 24255 63574 0 .cone false (0)) (InternalStep.mk 21658 63346 0) $
    .split (unitState 5 64 21658 65943 0 .cone false (0)) (InternalStep.mk 19120 65934 0) $
    .split (unitState 5 63 19120 68472 0 .cone false (0)) (InternalStep.mk 16695 68456 0) $
    .split (unitState 5 62 16695 70881 0 .cone false (0)) (InternalStep.mk 14384 70841 0) $
    .split (unitState 5 61 14384 73152 0 .cone false (0)) (InternalStep.mk 12200 73024 0) $
    .split (unitState 5 60 12200 75208 0 .cone false (0)) (InternalStep.mk 10092 75180 0) $
    .split (unitState 5 59 10092 77288 0 .cone false (0)) (InternalStep.mk 8083 77257 0) $
    .split (unitState 5 58 8083 79266 0 .cone false (0)) (InternalStep.mk 6177 79204 0) $
    .split (unitState 5 57 6177 81110 0 .cone false (0)) (InternalStep.mk 4389 80946 0) $
    .split (unitState 5 56 4389 82734 0 .cone false (0)) (InternalStep.mk 2660 82688 0) $
    .split (unitState 5 55 2660 84417 0 .cone false (0)) (InternalStep.mk 1056 84218 0) $
    .terminal (unitState 5 54 1056 85822 0 .cone false (0)) (.paired 83798 0 2024)
  right :=
    .split (unitState 82 4 4963 84736 68 .tangent true (0)) (InternalStep.mk 2 19404 0) $
    .split (unitState 82 3 2 24365 68 .cone true (0)) (InternalStep.mk 0 1160 0) $
    .terminal (unitState 82 2 0 1162 0 .cone true (0)) .square

def records01 : List RootRecord := [root_79_77959, root_79_77960, root_80_81799, root_80_81800, root_81_85779, root_81_85780, root_82_89902, root_82_89903]

set_option maxHeartbeats 6000000 in
private theorem records01_checked_impl : records01.all RootRecord.degreeFiveChecked = true := by decide +kernel

theorem records01_checked : records01.all RootRecord.degreeFiveChecked = true := records01_checked_impl

end
end BDD.GeneralDegree.DegreeFive.Bridge
