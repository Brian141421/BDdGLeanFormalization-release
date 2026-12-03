module

public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Support

import all Mathlib.Data.List.Sort

namespace BDD.GeneralDegree.DegreeFive.Bridge

@[expose] public section
open UnitTransfer

set_option maxRecDepth 8192

def root_75_63936 : RootRecord where
  key := ⟨5, 75, 63936⟩
  split := ⟨false, 59939, 3997, unitBlocks 291, (-80), 0⟩
  left :=
    .split (unitState 5 74 59939 3124 291 .enhanced false (-80)) (InternalStep.mk 56129 2991 0) $
    .split (unitState 5 73 56129 6801 291 .cone false (0)) (InternalStep.mk 52706 6590 0) $
    .split (unitState 5 72 52706 10013 0 .cone false (0)) (InternalStep.mk 49158 9988 0) $
    .split (unitState 5 71 49158 13536 0 .cone false (0)) (InternalStep.mk 45795 13332 0) $
    .split (unitState 5 70 45795 16695 0 .cone false (0)) (InternalStep.mk 42539 16605 0) $
    .split (unitState 5 69 42539 19861 0 .cone false (0)) (InternalStep.mk 39399 19835 0) $
    .split (unitState 5 68 39399 22975 0 .cone false (0)) (InternalStep.mk 36397 22912 0) $
    .split (unitState 5 67 36397 25914 0 .cone false (0)) (InternalStep.mk 33567 25666 0) $
    .split (unitState 5 66 33567 28496 0 .cone false (0)) (InternalStep.mk 30822 28392 0) $
    .split (unitState 5 65 30822 31137 0 .cone false (0)) (InternalStep.mk 28223 30923 0) $
    .split (unitState 5 64 28223 33522 0 .cone false (0)) (InternalStep.mk 25696 33476 0) $
    .split (unitState 5 63 25696 36003 0 .cone false (0)) (InternalStep.mk 23310 35840 0) $
    .split (unitState 5 62 23310 38226 0 .cone false (0)) (InternalStep.mk 21018 38118 0) $
    .split (unitState 5 61 21018 40410 0 .cone false (0)) (InternalStep.mk 18849 40230 0) $
    .split (unitState 5 60 18849 42399 0 .cone false (0)) (InternalStep.mk 16737 42394 0) $
    .split (unitState 5 59 16737 44506 0 .cone false (0)) (InternalStep.mk 14750 44396 0) $
    .split (unitState 5 58 14750 46383 0 .cone false (0)) (InternalStep.mk 12847 46317 0) $
    .split (unitState 5 57 12847 48220 0 .cone false (0)) (InternalStep.mk 11058 48068 0) $
    .split (unitState 5 56 11058 49857 0 .cone false (0)) (InternalStep.mk 9324 49839 0) $
    .split (unitState 5 55 9324 51573 0 .cone false (0)) (InternalStep.mk 7711 51418 0) $
    .split (unitState 5 54 7711 53031 0 .cone false (0)) (InternalStep.mk 6156 52975 0) $
    .split (unitState 5 53 6156 54530 0 .cone false (0)) (InternalStep.mk 4717 54334 0) $
    .split (unitState 5 52 4717 55773 0 .cone false (0)) (InternalStep.mk 3315 55736 0) $
    .split (unitState 5 51 3315 57138 0 .cone false (0)) (InternalStep.mk 1989 57096 0) $
    .split (unitState 5 50 1989 58422 0 .cone false (0)) (InternalStep.mk 735 58380 0) $
    .terminal (unitState 5 49 735 59634 0 .cone false (0)) (.paired 57830 0 1804)
  right :=
    .split (unitState 75 4 3124 59939 291 .tangent true (0)) (InternalStep.mk 82 10471 0) $
    .split (unitState 75 3 82 13513 291 .cone true (0)) (InternalStep.mk 1 844 0) $
    .terminal (unitState 75 2 1 925 0 .cone true (0)) .square

def root_75_63937 : RootRecord where
  key := ⟨5, 75, 63937⟩
  split := ⟨false, 59941, 3996, unitBlocks 0, (296), 0⟩
  left :=
    .split (unitState 5 74 59941 3996 0 .enhanced false (296)) (InternalStep.mk 56129 3862 0) $
    .split (unitState 5 73 56129 7674 0 .cone false (0)) (InternalStep.mk 52487 7454 0) $
    .split (unitState 5 72 52487 11096 0 .cone false (0)) (InternalStep.mk 48942 11059 0) $
    .split (unitState 5 71 48942 14604 0 .cone false (0)) (InternalStep.mk 45582 14388 0) $
    .split (unitState 5 70 45582 17748 0 .cone false (0)) (InternalStep.mk 42329 17646 0) $
    .split (unitState 5 69 42329 20899 0 .cone false (0)) (InternalStep.mk 39192 20861 0) $
    .split (unitState 5 68 39192 23998 0 .cone false (0)) (InternalStep.mk 36176 23990 0) $
    .split (unitState 5 67 36176 27006 0 .cone false (0)) (InternalStep.mk 33299 26943 0) $
    .split (unitState 5 66 33299 29820 0 .cone false (0)) (InternalStep.mk 30558 29700 0) $
    .split (unitState 5 65 30558 32441 0 .cone false (0)) (InternalStep.mk 27963 32211 0) $
    .split (unitState 5 64 27963 34806 0 .cone false (0)) (InternalStep.mk 25440 34744 0) $
    .split (unitState 5 63 25440 37267 0 .cone false (0)) (InternalStep.mk 23058 37088 0) $
    .split (unitState 5 62 23058 39470 0 .cone false (0)) (InternalStep.mk 20739 39468 0) $
    .split (unitState 5 61 20739 41787 0 .cone false (0)) (InternalStep.mk 18544 41709 0) $
    .split (unitState 5 60 18544 43904 0 .cone false (0)) (InternalStep.mk 16437 43879 0) $
    .split (unitState 5 59 16437 45986 0 .cone false (0)) (InternalStep.mk 14455 45856 0) $
    .split (unitState 5 58 14455 47838 0 .cone false (0)) (InternalStep.mk 12557 47752 0) $
    .split (unitState 5 57 12557 49650 0 .cone false (0)) (InternalStep.mk 10773 49478 0) $
    .split (unitState 5 56 10773 51262 0 .cone false (0)) (InternalStep.mk 9044 51224 0) $
    .split (unitState 5 55 9044 52953 0 .cone false (0)) (InternalStep.mk 7436 52778 0) $
    .split (unitState 5 54 7436 54386 0 .cone false (0)) (InternalStep.mk 5886 54310 0) $
    .split (unitState 5 53 5886 55860 0 .cone false (0)) (InternalStep.mk 4399 55852 0) $
    .split (unitState 5 52 4399 57339 0 .cone false (0)) (InternalStep.mk 2990 57329 0) $
    .split (unitState 5 51 2990 58738 0 .cone false (0)) (InternalStep.mk 1683 58621 0) $
    .split (unitState 5 50 1683 59928 0 .cone false (0)) (InternalStep.mk 435 59862 0) $
    .terminal (unitState 5 49 435 61110 0 .cone false (0)) (.paired 58130 0 2980)
  right :=
    .split (unitState 75 4 3996 59941 0 .tangent true (0)) (InternalStep.mk 2 14912 0) $
    .split (unitState 75 3 2 18906 0 .cone true (0)) (InternalStep.mk 1 924 0) $
    .terminal (unitState 75 2 1 925 0 .cone true (0)) .square

def root_76_67248 : RootRecord where
  key := ⟨5, 76, 67248⟩
  split := ⟨false, 63096, 4152, unitBlocks 260, (-108), 0⟩
  left :=
    .split (unitState 5 75 63096 3372 260 .enhanced false (-108)) (InternalStep.mk 59115 3317 0) $
    .split (unitState 5 74 59115 7298 260 .cone false (0)) (InternalStep.mk 55500 7170 0) $
    .split (unitState 5 73 55500 10785 0 .cone false (0)) (InternalStep.mk 51830 10675 0) $
    .split (unitState 5 72 51830 14345 0 .cone false (0)) (InternalStep.mk 48276 14343 0) $
    .split (unitState 5 71 48276 17897 0 .cone false (0)) (InternalStep.mk 44872 17854 0) $
    .split (unitState 5 70 44872 21258 0 .cone false (0)) (InternalStep.mk 41594 21254 0) $
    .split (unitState 5 69 41594 24532 0 .cone false (0)) (InternalStep.mk 38502 24316 0) $
    .split (unitState 5 68 38502 27408 0 .cone false (0)) (InternalStep.mk 35496 27360 0) $
    .split (unitState 5 67 35496 30366 0 .cone false (0)) (InternalStep.mk 32629 30263 0) $
    .split (unitState 5 66 32629 33130 0 .cone false (0)) (InternalStep.mk 29865 33100 0) $
    .split (unitState 5 65 29865 35864 0 .cone false (0)) (InternalStep.mk 27248 35720 0) $
    .split (unitState 5 64 27248 38337 0 .cone false (0)) (InternalStep.mk 24720 38294 0) $
    .split (unitState 5 63 24720 40822 0 .cone false (0)) (InternalStep.mk 22302 40784 0) $
    .split (unitState 5 62 22302 43202 0 .cone false (0)) (InternalStep.mk 19995 43152 0) $
    .split (unitState 5 61 19995 45459 0 .cone false (0)) (InternalStep.mk 17812 45333 0) $
    .split (unitState 5 60 17812 47516 0 .cone false (0)) (InternalStep.mk 15702 47502 0) $
    .split (unitState 5 59 15702 49612 0 .cone false (0)) (InternalStep.mk 13688 49607 0) $
    .split (unitState 5 58 13688 51621 0 .cone false (0)) (InternalStep.mk 11774 51597 0) $
    .split (unitState 5 57 11774 53511 0 .cone false (0)) (InternalStep.mk 9975 53397 0) $
    .split (unitState 5 56 9975 55196 0 .cone false (0)) (InternalStep.mk 8246 55157 0) $
    .split (unitState 5 55 8246 56886 0 .cone false (0)) (InternalStep.mk 6611 56816 0) $
    .split (unitState 5 54 6611 58451 0 .cone false (0)) (InternalStep.mk 5049 58421 0) $
    .split (unitState 5 53 5049 59983 0 .cone false (0)) (InternalStep.mk 3604 59809 0) $
    .split (unitState 5 52 3604 61254 0 .cone false (0)) (InternalStep.mk 2197 61235 0) $
    .split (unitState 5 51 2197 62642 0 .cone false (0)) (InternalStep.mk 867 62614 0) $
    .terminal (unitState 5 50 867 63944 0 .cone false (0)) (.paired 62383 10 1541)
  right :=
    .split (unitState 76 4 3372 63096 260 .tangent true (0)) (InternalStep.mk 59 12299 0) $
    .split (unitState 76 3 59 15612 260 .cone true (0)) (InternalStep.mk 0 942 0) $
    .terminal (unitState 76 2 0 1001 0 .cone true (0)) .square

def root_76_67249 : RootRecord where
  key := ⟨5, 76, 67249⟩
  split := ⟨false, 63097, 4152, unitBlocks 265, (273), 0⟩
  left :=
    .split (unitState 5 75 63097 3357 265 .enhanced false (273)) (InternalStep.mk 59115 3301 0) $
    .split (unitState 5 74 59115 7283 265 .cone false (0)) (InternalStep.mk 55500 7170 0) $
    .split (unitState 5 73 55500 10785 0 .cone false (0)) (InternalStep.mk 51830 10675 0) $
    .split (unitState 5 72 51830 14345 0 .cone false (0)) (InternalStep.mk 48276 14343 0) $
    .split (unitState 5 71 48276 17897 0 .cone false (0)) (InternalStep.mk 44872 17854 0) $
    .split (unitState 5 70 44872 21258 0 .cone false (0)) (InternalStep.mk 41594 21254 0) $
    .split (unitState 5 69 41594 24532 0 .cone false (0)) (InternalStep.mk 38502 24316 0) $
    .split (unitState 5 68 38502 27408 0 .cone false (0)) (InternalStep.mk 35496 27360 0) $
    .split (unitState 5 67 35496 30366 0 .cone false (0)) (InternalStep.mk 32629 30263 0) $
    .split (unitState 5 66 32629 33130 0 .cone false (0)) (InternalStep.mk 29865 33100 0) $
    .split (unitState 5 65 29865 35864 0 .cone false (0)) (InternalStep.mk 27248 35720 0) $
    .split (unitState 5 64 27248 38337 0 .cone false (0)) (InternalStep.mk 24720 38294 0) $
    .split (unitState 5 63 24720 40822 0 .cone false (0)) (InternalStep.mk 22302 40784 0) $
    .split (unitState 5 62 22302 43202 0 .cone false (0)) (InternalStep.mk 19995 43152 0) $
    .split (unitState 5 61 19995 45459 0 .cone false (0)) (InternalStep.mk 17812 45333 0) $
    .split (unitState 5 60 17812 47516 0 .cone false (0)) (InternalStep.mk 15702 47502 0) $
    .split (unitState 5 59 15702 49612 0 .cone false (0)) (InternalStep.mk 13688 49607 0) $
    .split (unitState 5 58 13688 51621 0 .cone false (0)) (InternalStep.mk 11774 51597 0) $
    .split (unitState 5 57 11774 53511 0 .cone false (0)) (InternalStep.mk 9975 53397 0) $
    .split (unitState 5 56 9975 55196 0 .cone false (0)) (InternalStep.mk 8246 55157 0) $
    .split (unitState 5 55 8246 56886 0 .cone false (0)) (InternalStep.mk 6611 56816 0) $
    .split (unitState 5 54 6611 58451 0 .cone false (0)) (InternalStep.mk 5049 58421 0) $
    .split (unitState 5 53 5049 59983 0 .cone false (0)) (InternalStep.mk 3604 59809 0) $
    .split (unitState 5 52 3604 61254 0 .cone false (0)) (InternalStep.mk 2197 61235 0) $
    .split (unitState 5 51 2197 62642 0 .cone false (0)) (InternalStep.mk 867 62614 0) $
    .terminal (unitState 5 50 867 63944 0 .cone false (0)) (.paired 62383 10 1541)
  right :=
    .split (unitState 76 4 3357 63097 265 .tangent true (0)) (InternalStep.mk 59 12299 0) $
    .split (unitState 76 3 59 15597 265 .cone true (0)) (InternalStep.mk 0 942 0) $
    .terminal (unitState 76 2 0 1001 0 .cone true (0)) .square

def root_77_70687 : RootRecord where
  key := ⟨5, 77, 70687⟩
  split := ⟨false, 66376, 4311, unitBlocks 239, (-154), 0⟩
  left :=
    .split (unitState 5 76 66376 3594 239 .enhanced false (-154)) (InternalStep.mk 62244 3523 0) $
    .split (unitState 5 75 62244 7655 239 .cone false (0)) (InternalStep.mk 58440 7613 0) $
    .split (unitState 5 74 58440 11417 0 .cone false (0)) (InternalStep.mk 54612 11349 0) $
    .split (unitState 5 73 54612 15177 0 .cone false (0)) (InternalStep.mk 50954 15019 0) $
    .split (unitState 5 72 50954 18677 0 .cone false (0)) (InternalStep.mk 47412 18627 0) $
    .split (unitState 5 71 47412 22169 0 .cone false (0)) (InternalStep.mk 44020 22078 0) $
    .split (unitState 5 70 44020 25470 0 .cone false (0)) (InternalStep.mk 40754 25418 0) $
    .split (unitState 5 69 40754 28684 0 .cone false (0)) (InternalStep.mk 37674 28420 0) $
    .split (unitState 5 68 37674 31500 0 .cone false (0)) (InternalStep.mk 34663 31471 0) $
    .split (unitState 5 67 34663 34482 0 .cone false (0)) (InternalStep.mk 31825 34264 0) $
    .split (unitState 5 66 31825 37102 0 .cone false (0)) (InternalStep.mk 29073 37024 0) $
    .split (unitState 5 65 29073 39776 0 .cone false (0)) (InternalStep.mk 26468 39584 0) $
    .split (unitState 5 64 26468 42189 0 .cone false (0)) (InternalStep.mk 23936 42161 0) $
    .split (unitState 5 63 23936 44693 0 .cone false (0)) (InternalStep.mk 21546 44544 0) $
    .split (unitState 5 62 21546 46934 0 .cone false (0)) (InternalStep.mk 19251 46836 0) $
    .split (unitState 5 61 19251 49131 0 .cone false (0)) (InternalStep.mk 17080 48957 0) $
    .split (unitState 5 60 17080 51128 0 .cone false (0)) (InternalStep.mk 14967 51125 0) $
    .split (unitState 5 59 14967 53238 0 .cone false (0)) (InternalStep.mk 12980 53126 0) $
    .split (unitState 5 58 12980 55113 0 .cone false (0)) (InternalStep.mk 11078 55041 0) $
    .split (unitState 5 57 11078 56943 0 .cone false (0)) (InternalStep.mk 9291 56781 0) $
    .split (unitState 5 56 9291 58568 0 .cone false (0)) (InternalStep.mk 7560 58536 0) $
    .split (unitState 5 55 7560 60267 0 .cone false (0)) (InternalStep.mk 5951 60094 0) $
    .split (unitState 5 54 5951 61703 0 .cone false (0)) (InternalStep.mk 4401 61625 0) $
    .split (unitState 5 53 4401 63175 0 .cone false (0)) (InternalStep.mk 2915 63161 0) $
    .split (unitState 5 52 2915 64647 0 .cone false (0)) (InternalStep.mk 1508 64627 0) $
    .split (unitState 5 51 1508 66034 0 .cone false (0)) (InternalStep.mk 204 65903 0) $
    .terminal (unitState 5 50 204 67207 0 .cone false (0)) (.paired 63046 10 4141)
  right :=
    .split (unitState 77 4 3594 66376 239 .tangent true (0)) (InternalStep.mk 36 14177 0) $
    .split (unitState 77 3 36 17735 239 .cone true (0)) (InternalStep.mk 0 991 0) $
    .terminal (unitState 77 2 0 1027 0 .cone true (0)) .square

def root_77_70688 : RootRecord where
  key := ⟨5, 77, 70688⟩
  split := ⟨false, 66377, 4311, unitBlocks 244, (232), 0⟩
  left :=
    .split (unitState 5 76 66377 3579 244 .enhanced false (232)) (InternalStep.mk 62244 3507 0) $
    .split (unitState 5 75 62244 7640 244 .cone false (0)) (InternalStep.mk 58440 7613 0) $
    .split (unitState 5 74 58440 11417 0 .cone false (0)) (InternalStep.mk 54612 11349 0) $
    .split (unitState 5 73 54612 15177 0 .cone false (0)) (InternalStep.mk 50954 15019 0) $
    .split (unitState 5 72 50954 18677 0 .cone false (0)) (InternalStep.mk 47412 18627 0) $
    .split (unitState 5 71 47412 22169 0 .cone false (0)) (InternalStep.mk 44020 22078 0) $
    .split (unitState 5 70 44020 25470 0 .cone false (0)) (InternalStep.mk 40754 25418 0) $
    .split (unitState 5 69 40754 28684 0 .cone false (0)) (InternalStep.mk 37674 28420 0) $
    .split (unitState 5 68 37674 31500 0 .cone false (0)) (InternalStep.mk 34663 31471 0) $
    .split (unitState 5 67 34663 34482 0 .cone false (0)) (InternalStep.mk 31825 34264 0) $
    .split (unitState 5 66 31825 37102 0 .cone false (0)) (InternalStep.mk 29073 37024 0) $
    .split (unitState 5 65 29073 39776 0 .cone false (0)) (InternalStep.mk 26468 39584 0) $
    .split (unitState 5 64 26468 42189 0 .cone false (0)) (InternalStep.mk 23936 42161 0) $
    .split (unitState 5 63 23936 44693 0 .cone false (0)) (InternalStep.mk 21546 44544 0) $
    .split (unitState 5 62 21546 46934 0 .cone false (0)) (InternalStep.mk 19251 46836 0) $
    .split (unitState 5 61 19251 49131 0 .cone false (0)) (InternalStep.mk 17080 48957 0) $
    .split (unitState 5 60 17080 51128 0 .cone false (0)) (InternalStep.mk 14967 51125 0) $
    .split (unitState 5 59 14967 53238 0 .cone false (0)) (InternalStep.mk 12980 53126 0) $
    .split (unitState 5 58 12980 55113 0 .cone false (0)) (InternalStep.mk 11078 55041 0) $
    .split (unitState 5 57 11078 56943 0 .cone false (0)) (InternalStep.mk 9291 56781 0) $
    .split (unitState 5 56 9291 58568 0 .cone false (0)) (InternalStep.mk 7560 58536 0) $
    .split (unitState 5 55 7560 60267 0 .cone false (0)) (InternalStep.mk 5951 60094 0) $
    .split (unitState 5 54 5951 61703 0 .cone false (0)) (InternalStep.mk 4401 61625 0) $
    .split (unitState 5 53 4401 63175 0 .cone false (0)) (InternalStep.mk 2915 63161 0) $
    .split (unitState 5 52 2915 64647 0 .cone false (0)) (InternalStep.mk 1508 64627 0) $
    .split (unitState 5 51 1508 66034 0 .cone false (0)) (InternalStep.mk 204 65903 0) $
    .terminal (unitState 5 50 204 67207 0 .cone false (0)) (.paired 63046 10 4141)
  right :=
    .split (unitState 77 4 3579 66377 244 .tangent true (0)) (InternalStep.mk 36 14177 0) $
    .split (unitState 77 3 36 17720 244 .cone true (0)) (InternalStep.mk 0 991 0) $
    .terminal (unitState 77 2 0 1027 0 .cone true (0)) .square

def root_78_74256 : RootRecord where
  key := ⟨5, 78, 74256⟩
  split := ⟨false, 69782, 4474, unitBlocks 212, (-300), 0⟩
  left :=
    .split (unitState 5 77 69782 3838 212 .enhanced false (-300)) (InternalStep.mk 65527 3626 0) $
    .split (unitState 5 76 65527 7881 212 .cone false (0)) (InternalStep.mk 61541 7864 0) $
    .split (unitState 5 75 61541 11850 0 .cone false (0)) (InternalStep.mk 57615 11572 0) $
    .split (unitState 5 74 57615 15498 0 .cone false (0)) (InternalStep.mk 53798 15386 0) $
    .split (unitState 5 73 53798 19203 0 .cone false (0)) (InternalStep.mk 50151 19001 0) $
    .split (unitState 5 72 50151 22648 0 .cone false (0)) (InternalStep.mk 46602 22625 0) $
    .split (unitState 5 71 46602 26174 0 .cone false (0)) (InternalStep.mk 43239 25968 0) $
    .split (unitState 5 70 43239 29331 0 .cone false (0)) (InternalStep.mk 39984 29235 0) $
    .split (unitState 5 69 39984 32490 0 .cone false (0)) (InternalStep.mk 36846 32454 0) $
    .split (unitState 5 68 36846 35592 0 .cone false (0)) (InternalStep.mk 33830 35582 0) $
    .split (unitState 5 67 33830 38598 0 .cone false (0)) (InternalStep.mk 30954 38529 0) $
    .split (unitState 5 66 30954 41405 0 .cone false (0)) (InternalStep.mk 28182 41405 0) $
    .split (unitState 5 65 28182 44177 0 .cone false (0)) (InternalStep.mk 25558 44059 0) $
    .split (unitState 5 64 25558 46683 0 .cone false (0)) (InternalStep.mk 23024 46662 0) $
    .split (unitState 5 63 23024 49196 0 .cone false (0)) (InternalStep.mk 20601 49176 0) $
    .split (unitState 5 62 20601 51599 0 .cone false (0)) (InternalStep.mk 18290 51563 0) $
    .split (unitState 5 61 18290 53874 0 .cone false (0)) (InternalStep.mk 16104 53758 0) $
    .split (unitState 5 60 16104 55944 0 .cone false (0)) (InternalStep.mk 13992 55936 0) $
    .split (unitState 5 59 13992 58048 0 .cone false (0)) (InternalStep.mk 11977 58045 0) $
    .split (unitState 5 58 11977 60060 0 .cone false (0)) (InternalStep.mk 10063 60034 0) $
    .split (unitState 5 57 10063 61948 0 .cone false (0)) (InternalStep.mk 8265 61828 0) $
    .split (unitState 5 56 8265 63626 0 .cone false (0)) (InternalStep.mk 6538 63577 0) $
    .split (unitState 5 55 6538 65304 0 .cone false (0)) (InternalStep.mk 4906 65220 0) $
    .split (unitState 5 54 4906 66852 0 .cone false (0)) (InternalStep.mk 3348 66804 0) $
    .split (unitState 5 53 3348 68362 0 .cone false (0)) (InternalStep.mk 1908 68166 0) $
    .split (unitState 5 52 1908 69606 0 .cone false (0)) (InternalStep.mk 507 69561 0) $
    .terminal (unitState 5 51 507 70962 0 .cone false (0)) (.paired 67704 0 3258)
  right :=
    .split (unitState 78 4 3838 69782 212 .tangent true (0)) (InternalStep.mk 16 15932 0) $
    .split (unitState 78 3 16 19754 212 .cone true (0)) (InternalStep.mk 1 986 0) $
    .terminal (unitState 78 2 1 1001 0 .cone true (0)) .square

def root_78_74257 : RootRecord where
  key := ⟨5, 78, 74257⟩
  split := ⟨false, 69783, 4474, unitBlocks 217, (91), 0⟩
  left :=
    .split (unitState 5 77 69783 3823 217 .enhanced false (91)) (InternalStep.mk 65527 3610 0) $
    .split (unitState 5 76 65527 7866 217 .cone false (0)) (InternalStep.mk 61541 7864 0) $
    .split (unitState 5 75 61541 11850 0 .cone false (0)) (InternalStep.mk 57615 11572 0) $
    .split (unitState 5 74 57615 15498 0 .cone false (0)) (InternalStep.mk 53798 15386 0) $
    .split (unitState 5 73 53798 19203 0 .cone false (0)) (InternalStep.mk 50151 19001 0) $
    .split (unitState 5 72 50151 22648 0 .cone false (0)) (InternalStep.mk 46602 22625 0) $
    .split (unitState 5 71 46602 26174 0 .cone false (0)) (InternalStep.mk 43239 25968 0) $
    .split (unitState 5 70 43239 29331 0 .cone false (0)) (InternalStep.mk 39984 29235 0) $
    .split (unitState 5 69 39984 32490 0 .cone false (0)) (InternalStep.mk 36846 32454 0) $
    .split (unitState 5 68 36846 35592 0 .cone false (0)) (InternalStep.mk 33830 35582 0) $
    .split (unitState 5 67 33830 38598 0 .cone false (0)) (InternalStep.mk 30954 38529 0) $
    .split (unitState 5 66 30954 41405 0 .cone false (0)) (InternalStep.mk 28182 41405 0) $
    .split (unitState 5 65 28182 44177 0 .cone false (0)) (InternalStep.mk 25558 44059 0) $
    .split (unitState 5 64 25558 46683 0 .cone false (0)) (InternalStep.mk 23024 46662 0) $
    .split (unitState 5 63 23024 49196 0 .cone false (0)) (InternalStep.mk 20601 49176 0) $
    .split (unitState 5 62 20601 51599 0 .cone false (0)) (InternalStep.mk 18290 51563 0) $
    .split (unitState 5 61 18290 53874 0 .cone false (0)) (InternalStep.mk 16104 53758 0) $
    .split (unitState 5 60 16104 55944 0 .cone false (0)) (InternalStep.mk 13992 55936 0) $
    .split (unitState 5 59 13992 58048 0 .cone false (0)) (InternalStep.mk 11977 58045 0) $
    .split (unitState 5 58 11977 60060 0 .cone false (0)) (InternalStep.mk 10063 60034 0) $
    .split (unitState 5 57 10063 61948 0 .cone false (0)) (InternalStep.mk 8265 61828 0) $
    .split (unitState 5 56 8265 63626 0 .cone false (0)) (InternalStep.mk 6538 63577 0) $
    .split (unitState 5 55 6538 65304 0 .cone false (0)) (InternalStep.mk 4906 65220 0) $
    .split (unitState 5 54 4906 66852 0 .cone false (0)) (InternalStep.mk 3348 66804 0) $
    .split (unitState 5 53 3348 68362 0 .cone false (0)) (InternalStep.mk 1908 68166 0) $
    .split (unitState 5 52 1908 69606 0 .cone false (0)) (InternalStep.mk 507 69561 0) $
    .terminal (unitState 5 51 507 70962 0 .cone false (0)) (.paired 67704 0 3258)
  right :=
    .split (unitState 78 4 3823 69783 217 .tangent true (0)) (InternalStep.mk 16 15932 0) $
    .split (unitState 78 3 16 19739 217 .cone true (0)) (InternalStep.mk 1 986 0) $
    .terminal (unitState 78 2 1 1001 0 .cone true (0)) .square

def records00 : List RootRecord := [root_75_63936, root_75_63937, root_76_67248, root_76_67249, root_77_70687, root_77_70688, root_78_74256, root_78_74257]

set_option maxHeartbeats 6000000 in
private theorem records00_checked_impl : records00.all RootRecord.degreeFiveChecked = true := by decide +kernel

theorem records00_checked : records00.all RootRecord.degreeFiveChecked = true := records00_checked_impl

end
end BDD.GeneralDegree.DegreeFive.Bridge
