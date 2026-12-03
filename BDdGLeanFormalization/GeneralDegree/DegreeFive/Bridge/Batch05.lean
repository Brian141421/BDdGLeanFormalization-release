module

public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Support

import all Mathlib.Data.List.Sort

namespace BDD.GeneralDegree.DegreeFive.Bridge

@[expose] public section
open UnitTransfer

set_option maxRecDepth 8192

def root_95_158168 : RootRecord where
  key := ⟨5, 95, 158168⟩
  split := ⟨false, 150259, 7909, unitBlocks 248, (448), 0⟩
  left :=
    .split (unitState 5 94 150259 7165 248 .enhanced false (448)) (InternalStep.mk 142598 7129 0) $
    .split (unitState 5 93 142598 14790 248 .cone false (0)) (InternalStep.mk 135408 14562 0) $
    .split (unitState 5 92 135408 21752 0 .cone false (0)) (InternalStep.mk 128202 21750 0) $
    .split (unitState 5 91 128202 28956 0 .cone false (0)) (InternalStep.mk 121303 28627 0) $
    .split (unitState 5 90 121303 35526 0 .cone false (0)) (InternalStep.mk 114543 35516 0) $
    .split (unitState 5 89 114543 42276 0 .cone false (0)) (InternalStep.mk 108046 42076 0) $
    .split (unitState 5 88 108046 48573 0 .cone false (0)) (InternalStep.mk 101728 48497 0) $
    .split (unitState 5 87 101728 54815 0 .cone false (0)) (InternalStep.mk 95613 54750 0) $
    .split (unitState 5 86 95613 60865 0 .cone false (0)) (InternalStep.mk 89698 60805 0) $
    .split (unitState 5 85 89698 66720 0 .cone false (0)) (InternalStep.mk 83997 66592 0) $
    .split (unitState 5 84 83997 72293 0 .cone false (0)) (InternalStep.mk 78456 72293 0) $
    .split (unitState 5 83 78456 77834 0 .cone false (0)) (InternalStep.mk 73123 77755 0) $
    .split (unitState 5 82 73123 83088 0 .cone false (0)) (InternalStep.mk 67978 82992 0) $
    .split (unitState 5 81 67978 88137 0 .cone false (0)) (InternalStep.mk 63018 88019 0) $
    .split (unitState 5 80 63018 92979 0 .cone false (0)) (InternalStep.mk 58216 92929 0) $
    .split (unitState 5 79 58216 97731 0 .cone false (0)) (InternalStep.mk 53641 97460 0) $
    .split (unitState 5 78 53641 102035 0 .cone false (0)) (InternalStep.mk 49179 101977 0) $
    .split (unitState 5 77 49179 106439 0 .cone false (0)) (InternalStep.mk 44891 106337 0) $
    .split (unitState 5 76 44891 110625 0 .cone false (0)) (InternalStep.mk 40736 110625 0) $
    .split (unitState 5 75 40736 114780 0 .cone false (0)) (InternalStep.mk 36765 114665 0) $
    .split (unitState 5 74 36765 118636 0 .cone false (0)) (InternalStep.mk 32930 118580 0) $
    .split (unitState 5 73 32930 122415 0 .cone false (0)) (InternalStep.mk 29273 122237 0) $
    .split (unitState 5 72 29273 125894 0 .cone false (0)) (InternalStep.mk 25722 125863 0) $
    .split (unitState 5 71 25722 129414 0 .cone false (0)) (InternalStep.mk 22365 129168 0) $
    .split (unitState 5 70 22365 132525 0 .cone false (0)) (InternalStep.mk 19089 132495 0) $
    .split (unitState 5 69 19089 135771 0 .cone false (0)) (InternalStep.mk 15939 135765 0) $
    .split (unitState 5 68 15939 138915 0 .cone false (0)) (InternalStep.mk 12920 138899 0) $
    .split (unitState 5 67 12920 141918 0 .cone false (0)) (InternalStep.mk 10050 141807 0) $
    .split (unitState 5 66 10050 144677 0 .cone false (0)) (InternalStep.mk 7293 144599 0) $
    .split (unitState 5 65 7293 147356 0 .cone false (0)) (InternalStep.mk 4693 147124 0) $
    .split (unitState 5 64 4693 149724 0 .cone false (0)) (InternalStep.mk 2160 149679 0) $
    .terminal (unitState 5 63 2160 152212 0 .cone false (0)) (.paired 151136 0 1076)
  right :=
    .split (unitState 95 4 7165 150259 248 .tangent true (0)) (InternalStep.mk 0 30115 0) $
    .split (unitState 95 3 0 37280 248 .cone true (0)) (InternalStep.mk 0 1552 0) $
    .terminal (unitState 95 2 0 1552 0 .cone true (0)) .square

def root_96_164675 : RootRecord where
  key := ⟨5, 96, 164675⟩
  split := ⟨false, 156522, 8153, unitBlocks 290, (-70), 0⟩
  left :=
    .split (unitState 5 95 156522 7283 290 .enhanced false (-70)) (InternalStep.mk 148694 6968 0) $
    .split (unitState 5 94 148694 14796 290 .cone false (0)) (InternalStep.mk 141282 14646 0) $
    .split (unitState 5 93 141282 22058 0 .cone false (0)) (InternalStep.mk 133920 21766 0) $
    .split (unitState 5 92 133920 29128 0 .cone false (0)) (InternalStep.mk 126730 29062 0) $
    .split (unitState 5 91 126730 36252 0 .cone false (0)) (InternalStep.mk 119756 36219 0) $
    .split (unitState 5 90 119756 43193 0 .cone false (0)) (InternalStep.mk 113013 43115 0) $
    .split (unitState 5 89 113013 49858 0 .cone false (0)) (InternalStep.mk 106533 49590 0) $
    .split (unitState 5 88 106533 56070 0 .cone false (0)) (InternalStep.mk 100210 56013 0) $
    .split (unitState 5 87 100210 62336 0 .cone false (0)) (InternalStep.mk 94134 62116 0) $
    .split (unitState 5 86 94134 68192 0 .cone false (0)) (InternalStep.mk 88236 68064 0) $
    .split (unitState 5 85 88236 73962 0 .cone false (0)) (InternalStep.mk 82552 73766 0) $
    .split (unitState 5 84 82552 79450 0 .cone false (0)) (InternalStep.mk 77028 79382 0) $
    .split (unitState 5 83 77028 84906 0 .cone false (0)) (InternalStep.mk 71712 84759 0) $
    .split (unitState 5 82 71712 90075 0 .cone false (0)) (InternalStep.mk 66543 90073 0) $
    .split (unitState 5 81 66543 95242 0 .cone false (0)) (InternalStep.mk 61560 95214 0) $
    .split (unitState 5 80 61560 100197 0 .cone false (0)) (InternalStep.mk 56756 100154 0) $
    .split (unitState 5 79 56756 104958 0 .cone false (0)) (InternalStep.mk 52140 104848 0) $
    .split (unitState 5 78 52140 109464 0 .cone false (0)) (InternalStep.mk 47697 109330 0) $
    .split (unitState 5 77 47697 113773 0 .cone false (0)) (InternalStep.mk 43428 113595 0) $
    .split (unitState 5 76 43428 117864 0 .cone false (0)) (InternalStep.mk 39273 117863 0) $
    .split (unitState 5 75 39273 122018 0 .cone false (0)) (InternalStep.mk 35340 121752 0) $
    .split (unitState 5 74 35340 125685 0 .cone false (0)) (InternalStep.mk 31524 125553 0) $
    .split (unitState 5 73 31524 129369 0 .cone false (0)) (InternalStep.mk 27886 129115 0) $
    .split (unitState 5 72 27886 132753 0 .cone false (0)) (InternalStep.mk 24336 132717 0) $
    .split (unitState 5 71 24336 136267 0 .cone false (0)) (InternalStep.mk 20945 136154 0) $
    .split (unitState 5 70 20945 139545 0 .cone false (0)) (InternalStep.mk 17689 139435 0) $
    .split (unitState 5 69 17689 142691 0 .cone false (0)) (InternalStep.mk 14559 142605 0) $
    .split (unitState 5 68 14559 145735 0 .cone false (0)) (InternalStep.mk 11543 145706 0) $
    .split (unitState 5 67 11543 148722 0 .cone false (0)) (InternalStep.mk 8710 148464 0) $
    .split (unitState 5 66 8710 151297 0 .cone false (0)) (InternalStep.mk 5940 151269 0) $
    .split (unitState 5 65 5940 154039 0 .cone false (0)) (InternalStep.mk 3328 153853 0) $
    .split (unitState 5 64 3328 156465 0 .cone false (0)) (InternalStep.mk 784 156462 0) $
    .terminal (unitState 5 63 784 159006 0 .cone false (0)) (.paired 152512 0 6494)
  right :=
    .split (unitState 96 4 7283 156522 290 .tangent true (0)) (InternalStep.mk 1 30988 0) $
    .split (unitState 96 3 1 38270 290 .cone true (0)) (InternalStep.mk 1 1520 0) $
    .terminal (unitState 96 2 1 1520 0 .cone true (0)) .square

def root_96_164676 : RootRecord where
  key := ⟨5, 96, 164676⟩
  split := ⟨false, 156523, 8153, unitBlocks 295, (411), 0⟩
  left :=
    .split (unitState 5 95 156523 7268 295 .enhanced false (411)) (InternalStep.mk 148694 6952 0) $
    .split (unitState 5 94 148694 14781 295 .cone false (0)) (InternalStep.mk 141282 14646 0) $
    .split (unitState 5 93 141282 22058 0 .cone false (0)) (InternalStep.mk 133920 21766 0) $
    .split (unitState 5 92 133920 29128 0 .cone false (0)) (InternalStep.mk 126730 29062 0) $
    .split (unitState 5 91 126730 36252 0 .cone false (0)) (InternalStep.mk 119756 36219 0) $
    .split (unitState 5 90 119756 43193 0 .cone false (0)) (InternalStep.mk 113013 43115 0) $
    .split (unitState 5 89 113013 49858 0 .cone false (0)) (InternalStep.mk 106533 49590 0) $
    .split (unitState 5 88 106533 56070 0 .cone false (0)) (InternalStep.mk 100210 56013 0) $
    .split (unitState 5 87 100210 62336 0 .cone false (0)) (InternalStep.mk 94134 62116 0) $
    .split (unitState 5 86 94134 68192 0 .cone false (0)) (InternalStep.mk 88236 68064 0) $
    .split (unitState 5 85 88236 73962 0 .cone false (0)) (InternalStep.mk 82552 73766 0) $
    .split (unitState 5 84 82552 79450 0 .cone false (0)) (InternalStep.mk 77028 79382 0) $
    .split (unitState 5 83 77028 84906 0 .cone false (0)) (InternalStep.mk 71712 84759 0) $
    .split (unitState 5 82 71712 90075 0 .cone false (0)) (InternalStep.mk 66543 90073 0) $
    .split (unitState 5 81 66543 95242 0 .cone false (0)) (InternalStep.mk 61560 95214 0) $
    .split (unitState 5 80 61560 100197 0 .cone false (0)) (InternalStep.mk 56756 100154 0) $
    .split (unitState 5 79 56756 104958 0 .cone false (0)) (InternalStep.mk 52140 104848 0) $
    .split (unitState 5 78 52140 109464 0 .cone false (0)) (InternalStep.mk 47697 109330 0) $
    .split (unitState 5 77 47697 113773 0 .cone false (0)) (InternalStep.mk 43428 113595 0) $
    .split (unitState 5 76 43428 117864 0 .cone false (0)) (InternalStep.mk 39273 117863 0) $
    .split (unitState 5 75 39273 122018 0 .cone false (0)) (InternalStep.mk 35340 121752 0) $
    .split (unitState 5 74 35340 125685 0 .cone false (0)) (InternalStep.mk 31524 125553 0) $
    .split (unitState 5 73 31524 129369 0 .cone false (0)) (InternalStep.mk 27886 129115 0) $
    .split (unitState 5 72 27886 132753 0 .cone false (0)) (InternalStep.mk 24336 132717 0) $
    .split (unitState 5 71 24336 136267 0 .cone false (0)) (InternalStep.mk 20945 136154 0) $
    .split (unitState 5 70 20945 139545 0 .cone false (0)) (InternalStep.mk 17689 139435 0) $
    .split (unitState 5 69 17689 142691 0 .cone false (0)) (InternalStep.mk 14559 142605 0) $
    .split (unitState 5 68 14559 145735 0 .cone false (0)) (InternalStep.mk 11543 145706 0) $
    .split (unitState 5 67 11543 148722 0 .cone false (0)) (InternalStep.mk 8710 148464 0) $
    .split (unitState 5 66 8710 151297 0 .cone false (0)) (InternalStep.mk 5940 151269 0) $
    .split (unitState 5 65 5940 154039 0 .cone false (0)) (InternalStep.mk 3328 153853 0) $
    .split (unitState 5 64 3328 156465 0 .cone false (0)) (InternalStep.mk 784 156462 0) $
    .terminal (unitState 5 63 784 159006 0 .cone false (0)) (.paired 152512 0 6494)
  right :=
    .split (unitState 96 4 7268 156523 295 .tangent true (0)) (InternalStep.mk 1 30988 0) $
    .split (unitState 96 3 1 38255 295 .cone true (0)) (InternalStep.mk 1 1520 0) $
    .terminal (unitState 96 2 1 1520 0 .cone true (0)) .square

def root_97_171382 : RootRecord where
  key := ⟨5, 97, 171382⟩
  split := ⟨false, 162980, 8402, unitBlocks 353, (-18), 0⟩
  left :=
    .split (unitState 5 96 162980 7343 353 .enhanced false (-18)) (InternalStep.mk 154848 7266 0) $
    .split (unitState 5 95 154848 15398 353 .cone false (0)) (InternalStep.mk 147269 15152 0) $
    .split (unitState 5 94 147269 22731 0 .cone false (0)) (InternalStep.mk 139637 22581 0) $
    .split (unitState 5 93 139637 30213 0 .cone false (0)) (InternalStep.mk 132246 30035 0) $
    .split (unitState 5 92 132246 37426 0 .cone false (0)) (InternalStep.mk 125051 37379 0) $
    .split (unitState 5 91 125051 44574 0 .cone false (0)) (InternalStep.mk 118118 44378 0) $
    .split (unitState 5 90 118118 51311 0 .cone false (0)) (InternalStep.mk 111393 51161 0) $
    .split (unitState 5 89 111393 57886 0 .cone false (0)) (InternalStep.mk 104931 57546 0) $
    .split (unitState 5 88 104931 64008 0 .cone false (0)) (InternalStep.mk 98604 63966 0) $
    .split (unitState 5 87 98604 70293 0 .cone false (0)) (InternalStep.mk 92481 70258 0) $
    .split (unitState 5 86 92481 76381 0 .cone false (0)) (InternalStep.mk 86559 76347 0) $
    .split (unitState 5 85 86559 82269 0 .cone false (0)) (InternalStep.mk 80852 82163 0) $
    .split (unitState 5 84 80852 87870 0 .cone false (0)) (InternalStep.mk 75327 87805 0) $
    .split (unitState 5 83 75327 93330 0 .cone false (0)) (InternalStep.mk 70052 93020 0) $
    .split (unitState 5 82 70052 98295 0 .cone false (0)) (InternalStep.mk 64903 98213 0) $
    .split (unitState 5 81 64903 103362 0 .cone false (0)) (InternalStep.mk 59940 103254 0) $
    .split (unitState 5 80 59940 108217 0 .cone false (0)) (InternalStep.mk 55136 108173 0) $
    .split (unitState 5 79 55136 112977 0 .cone false (0)) (InternalStep.mk 50560 112708 0) $
    .split (unitState 5 78 50560 117284 0 .cone false (0)) (InternalStep.mk 46098 117224 0) $
    .split (unitState 5 77 46098 121686 0 .cone false (0)) (InternalStep.mk 41811 121578 0) $
    .split (unitState 5 76 41811 125865 0 .cone false (0)) (InternalStep.mk 37658 125855 0) $
    .split (unitState 5 75 37658 130008 0 .cone false (0)) (InternalStep.mk 33690 129879 0) $
    .split (unitState 5 74 33690 133847 0 .cone false (0)) (InternalStep.mk 29859 133773 0) $
    .split (unitState 5 73 29859 137604 0 .cone false (0)) (InternalStep.mk 26207 137404 0) $
    .split (unitState 5 72 26207 141056 0 .cone false (0)) (InternalStep.mk 22662 140999 0) $
    .split (unitState 5 71 22662 144544 0 .cone false (0)) (InternalStep.mk 19312 144268 0) $
    .split (unitState 5 70 19312 147618 0 .cone false (0)) (InternalStep.mk 16044 147554 0) $
    .split (unitState 5 69 16044 150822 0 .cone false (0)) (InternalStep.mk 12903 150778 0) $
    .split (unitState 5 68 12903 153919 0 .cone false (0)) (InternalStep.mk 9894 153861 0) $
    .split (unitState 5 67 9894 156870 0 .cone false (0)) (InternalStep.mk 7035 156713 0) $
    .split (unitState 5 66 7035 159572 0 .cone false (0)) (InternalStep.mk 4290 159444 0) $
    .split (unitState 5 65 4290 162189 0 .cone false (0)) (InternalStep.mk 1638 162159 0) $
    .terminal (unitState 5 64 1638 164811 0 .cone false (0)) (.paired 161239 0 3572)
  right :=
    .split (unitState 97 4 7343 162980 353 .tangent true (0)) (InternalStep.mk 0 32023 0) $
    .split (unitState 97 3 0 39366 353 .cone true (0)) (InternalStep.mk 0 1617 0) $
    .terminal (unitState 97 2 0 1617 0 .cone true (0)) .square

def root_97_171383 : RootRecord where
  key := ⟨5, 97, 171383⟩
  split := ⟨false, 162981, 8402, unitBlocks 358, (468), 0⟩
  left :=
    .split (unitState 5 96 162981 7328 358 .enhanced false (468)) (InternalStep.mk 154848 7250 0) $
    .split (unitState 5 95 154848 15383 358 .cone false (0)) (InternalStep.mk 147269 15152 0) $
    .split (unitState 5 94 147269 22731 0 .cone false (0)) (InternalStep.mk 139637 22581 0) $
    .split (unitState 5 93 139637 30213 0 .cone false (0)) (InternalStep.mk 132246 30035 0) $
    .split (unitState 5 92 132246 37426 0 .cone false (0)) (InternalStep.mk 125051 37379 0) $
    .split (unitState 5 91 125051 44574 0 .cone false (0)) (InternalStep.mk 118118 44378 0) $
    .split (unitState 5 90 118118 51311 0 .cone false (0)) (InternalStep.mk 111393 51161 0) $
    .split (unitState 5 89 111393 57886 0 .cone false (0)) (InternalStep.mk 104931 57546 0) $
    .split (unitState 5 88 104931 64008 0 .cone false (0)) (InternalStep.mk 98604 63966 0) $
    .split (unitState 5 87 98604 70293 0 .cone false (0)) (InternalStep.mk 92481 70258 0) $
    .split (unitState 5 86 92481 76381 0 .cone false (0)) (InternalStep.mk 86559 76347 0) $
    .split (unitState 5 85 86559 82269 0 .cone false (0)) (InternalStep.mk 80852 82163 0) $
    .split (unitState 5 84 80852 87870 0 .cone false (0)) (InternalStep.mk 75327 87805 0) $
    .split (unitState 5 83 75327 93330 0 .cone false (0)) (InternalStep.mk 70052 93020 0) $
    .split (unitState 5 82 70052 98295 0 .cone false (0)) (InternalStep.mk 64903 98213 0) $
    .split (unitState 5 81 64903 103362 0 .cone false (0)) (InternalStep.mk 59940 103254 0) $
    .split (unitState 5 80 59940 108217 0 .cone false (0)) (InternalStep.mk 55136 108173 0) $
    .split (unitState 5 79 55136 112977 0 .cone false (0)) (InternalStep.mk 50560 112708 0) $
    .split (unitState 5 78 50560 117284 0 .cone false (0)) (InternalStep.mk 46098 117224 0) $
    .split (unitState 5 77 46098 121686 0 .cone false (0)) (InternalStep.mk 41811 121578 0) $
    .split (unitState 5 76 41811 125865 0 .cone false (0)) (InternalStep.mk 37658 125855 0) $
    .split (unitState 5 75 37658 130008 0 .cone false (0)) (InternalStep.mk 33690 129879 0) $
    .split (unitState 5 74 33690 133847 0 .cone false (0)) (InternalStep.mk 29859 133773 0) $
    .split (unitState 5 73 29859 137604 0 .cone false (0)) (InternalStep.mk 26207 137404 0) $
    .split (unitState 5 72 26207 141056 0 .cone false (0)) (InternalStep.mk 22662 140999 0) $
    .split (unitState 5 71 22662 144544 0 .cone false (0)) (InternalStep.mk 19312 144268 0) $
    .split (unitState 5 70 19312 147618 0 .cone false (0)) (InternalStep.mk 16044 147554 0) $
    .split (unitState 5 69 16044 150822 0 .cone false (0)) (InternalStep.mk 12903 150778 0) $
    .split (unitState 5 68 12903 153919 0 .cone false (0)) (InternalStep.mk 9894 153861 0) $
    .split (unitState 5 67 9894 156870 0 .cone false (0)) (InternalStep.mk 7035 156713 0) $
    .split (unitState 5 66 7035 159572 0 .cone false (0)) (InternalStep.mk 4290 159444 0) $
    .split (unitState 5 65 4290 162189 0 .cone false (0)) (InternalStep.mk 1638 162159 0) $
    .terminal (unitState 5 64 1638 164811 0 .cone false (0)) (.paired 161239 0 3572)
  right :=
    .split (unitState 97 4 7328 162981 358 .tangent true (0)) (InternalStep.mk 0 32023 0) $
    .split (unitState 97 3 0 39351 358 .cone true (0)) (InternalStep.mk 0 1617 0) $
    .terminal (unitState 97 2 0 1617 0 .cone true (0)) .square

def root_98_178291 : RootRecord where
  key := ⟨5, 98, 178291⟩
  split := ⟨false, 169636, 8655, unitBlocks 20, (-364), 0⟩
  left :=
    .split (unitState 5 97 169636 8595 20 .enhanced false (-364)) (InternalStep.mk 161311 8297 0) $
    .split (unitState 5 96 161311 16622 20 .cone false (0)) (InternalStep.mk 153192 16549 0) $
    .split (unitState 5 95 153192 24668 0 .cone false (0)) (InternalStep.mk 145369 24328 0) $
    .split (unitState 5 94 145369 32151 0 .cone false (0)) (InternalStep.mk 137710 32107 0) $
    .split (unitState 5 93 137710 39766 0 .cone false (0)) (InternalStep.mk 130293 39690 0) $
    .split (unitState 5 92 130293 47107 0 .cone false (0)) (InternalStep.mk 123096 47067 0) $
    .split (unitState 5 91 123096 54264 0 .cone false (0)) (InternalStep.mk 116116 54253 0) $
    .split (unitState 5 90 116116 61233 0 .cone false (0)) (InternalStep.mk 109368 61173 0) $
    .split (unitState 5 89 109368 67921 0 .cone false (0)) (InternalStep.mk 102884 67667 0) $
    .split (unitState 5 88 102884 74151 0 .cone false (0)) (InternalStep.mk 96558 74104 0) $
    .split (unitState 5 87 96558 80430 0 .cone false (0)) (InternalStep.mk 90480 80216 0) $
    .split (unitState 5 86 90480 86294 0 .cone false (0)) (InternalStep.mk 84581 86168 0) $
    .split (unitState 5 85 84581 92067 0 .cone false (0)) (InternalStep.mk 78897 91869 0) $
    .split (unitState 5 84 78897 97553 0 .cone false (0)) (InternalStep.mk 73374 97479 0) $
    .split (unitState 5 83 73374 103002 0 .cone false (0)) (InternalStep.mk 68060 102845 0) $
    .split (unitState 5 82 68060 108159 0 .cone false (0)) (InternalStep.mk 62894 108143 0) $
    .split (unitState 5 81 62894 113309 0 .cone false (0)) (InternalStep.mk 57915 113263 0) $
    .split (unitState 5 80 57915 118242 0 .cone false (0)) (InternalStep.mk 53116 118177 0) $
    .split (unitState 5 79 53116 122976 0 .cone false (0)) (InternalStep.mk 48506 122840 0) $
    .split (unitState 5 78 48506 127450 0 .cone false (0)) (InternalStep.mk 44031 127440 0) $
    .split (unitState 5 77 44031 131915 0 .cone false (0)) (InternalStep.mk 39732 131853 0) $
    .split (unitState 5 76 39732 136152 0 .cone false (0)) (InternalStep.mk 35587 136109 0) $
    .split (unitState 5 75 35587 140254 0 .cone false (0)) (InternalStep.mk 31590 140238 0) $
    .split (unitState 5 74 31590 144235 0 .cone false (0)) (InternalStep.mk 27750 144195 0) $
    .split (unitState 5 73 27750 148035 0 .cone false (0)) (InternalStep.mk 24090 147865 0) $
    .split (unitState 5 72 24090 151525 0 .cone false (0)) (InternalStep.mk 20538 151494 0) $
    .split (unitState 5 71 20538 155046 0 .cone false (0)) (InternalStep.mk 17182 154792 0) $
    .split (unitState 5 70 17182 158148 0 .cone false (0)) (InternalStep.mk 13909 158102 0) $
    .split (unitState 5 69 13909 161375 0 .cone false (0)) (InternalStep.mk 10764 161345 0) $
    .split (unitState 5 68 10764 164490 0 .cone false (0)) (InternalStep.mk 7752 164442 0) $
    .split (unitState 5 67 7752 167454 0 .cone false (0)) (InternalStep.mk 4891 167303 0) $
    .split (unitState 5 66 4891 170164 0 .cone false (0)) (InternalStep.mk 2145 170038 0) $
    .terminal (unitState 5 65 2145 172784 0 .cone false (0)) (.paired 170755 13 2003)
  right :=
    .split (unitState 98 4 8595 169636 20 .tangent true (0)) (InternalStep.mk 2 32862 0) $
    .split (unitState 98 3 2 41455 20 .cone true (0)) (InternalStep.mk 0 1648 0) $
    .terminal (unitState 98 2 0 1650 0 .cone true (0)) .square

def root_98_178292 : RootRecord where
  key := ⟨5, 98, 178292⟩
  split := ⟨false, 169637, 8655, unitBlocks 25, (127), 0⟩
  left :=
    .split (unitState 5 97 169637 8580 25 .enhanced false (127)) (InternalStep.mk 161311 8281 0) $
    .split (unitState 5 96 161311 16607 25 .cone false (0)) (InternalStep.mk 153192 16549 0) $
    .split (unitState 5 95 153192 24668 0 .cone false (0)) (InternalStep.mk 145369 24328 0) $
    .split (unitState 5 94 145369 32151 0 .cone false (0)) (InternalStep.mk 137710 32107 0) $
    .split (unitState 5 93 137710 39766 0 .cone false (0)) (InternalStep.mk 130293 39690 0) $
    .split (unitState 5 92 130293 47107 0 .cone false (0)) (InternalStep.mk 123096 47067 0) $
    .split (unitState 5 91 123096 54264 0 .cone false (0)) (InternalStep.mk 116116 54253 0) $
    .split (unitState 5 90 116116 61233 0 .cone false (0)) (InternalStep.mk 109368 61173 0) $
    .split (unitState 5 89 109368 67921 0 .cone false (0)) (InternalStep.mk 102884 67667 0) $
    .split (unitState 5 88 102884 74151 0 .cone false (0)) (InternalStep.mk 96558 74104 0) $
    .split (unitState 5 87 96558 80430 0 .cone false (0)) (InternalStep.mk 90480 80216 0) $
    .split (unitState 5 86 90480 86294 0 .cone false (0)) (InternalStep.mk 84581 86168 0) $
    .split (unitState 5 85 84581 92067 0 .cone false (0)) (InternalStep.mk 78897 91869 0) $
    .split (unitState 5 84 78897 97553 0 .cone false (0)) (InternalStep.mk 73374 97479 0) $
    .split (unitState 5 83 73374 103002 0 .cone false (0)) (InternalStep.mk 68060 102845 0) $
    .split (unitState 5 82 68060 108159 0 .cone false (0)) (InternalStep.mk 62894 108143 0) $
    .split (unitState 5 81 62894 113309 0 .cone false (0)) (InternalStep.mk 57915 113263 0) $
    .split (unitState 5 80 57915 118242 0 .cone false (0)) (InternalStep.mk 53116 118177 0) $
    .split (unitState 5 79 53116 122976 0 .cone false (0)) (InternalStep.mk 48506 122840 0) $
    .split (unitState 5 78 48506 127450 0 .cone false (0)) (InternalStep.mk 44031 127440 0) $
    .split (unitState 5 77 44031 131915 0 .cone false (0)) (InternalStep.mk 39732 131853 0) $
    .split (unitState 5 76 39732 136152 0 .cone false (0)) (InternalStep.mk 35587 136109 0) $
    .split (unitState 5 75 35587 140254 0 .cone false (0)) (InternalStep.mk 31590 140238 0) $
    .split (unitState 5 74 31590 144235 0 .cone false (0)) (InternalStep.mk 27750 144195 0) $
    .split (unitState 5 73 27750 148035 0 .cone false (0)) (InternalStep.mk 24090 147865 0) $
    .split (unitState 5 72 24090 151525 0 .cone false (0)) (InternalStep.mk 20538 151494 0) $
    .split (unitState 5 71 20538 155046 0 .cone false (0)) (InternalStep.mk 17182 154792 0) $
    .split (unitState 5 70 17182 158148 0 .cone false (0)) (InternalStep.mk 13909 158102 0) $
    .split (unitState 5 69 13909 161375 0 .cone false (0)) (InternalStep.mk 10764 161345 0) $
    .split (unitState 5 68 10764 164490 0 .cone false (0)) (InternalStep.mk 7752 164442 0) $
    .split (unitState 5 67 7752 167454 0 .cone false (0)) (InternalStep.mk 4891 167303 0) $
    .split (unitState 5 66 4891 170164 0 .cone false (0)) (InternalStep.mk 2145 170038 0) $
    .terminal (unitState 5 65 2145 172784 0 .cone false (0)) (.paired 170755 13 2003)
  right :=
    .split (unitState 98 4 8580 169637 25 .tangent true (0)) (InternalStep.mk 2 32862 0) $
    .split (unitState 98 3 2 41440 25 .cone true (0)) (InternalStep.mk 0 1648 0) $
    .terminal (unitState 98 2 0 1650 0 .cone true (0)) .square

def root_99_185408 : RootRecord where
  key := ⟨5, 99, 185408⟩
  split := ⟨false, 176494, 8914, unitBlocks 53, (-152), 0⟩
  left :=
    .split (unitState 5 98 176494 8755 53 .enhanced false (-152)) (InternalStep.mk 167874 8618 0) $
    .split (unitState 5 97 167874 17238 53 .cone false (0)) (InternalStep.mk 159565 17031 0) $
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
    .split (unitState 99 4 8755 176494 53 .tangent true (0)) (InternalStep.mk 2 33864 0) $
    .split (unitState 99 3 2 42617 53 .cone true (0)) (InternalStep.mk 1 1616 0) $
    .terminal (unitState 99 2 1 1617 0 .cone true (0)) .square

def records05 : List RootRecord := [root_95_158168, root_96_164675, root_96_164676, root_97_171382, root_97_171383, root_98_178291, root_98_178292, root_99_185408]

set_option maxHeartbeats 6000000 in
private theorem records05_checked_impl : records05.all RootRecord.degreeFiveChecked = true := by decide +kernel

theorem records05_checked : records05.all RootRecord.degreeFiveChecked = true := records05_checked_impl

end
end BDD.GeneralDegree.DegreeFive.Bridge
