module

public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Support

import all Mathlib.Data.List.Sort

namespace BDD.GeneralDegree.DegreeFive.Bridge

@[expose] public section
open UnitTransfer

set_option maxRecDepth 8192

def root_123_429491 : RootRecord where
  key := ⟨5, 123, 429491⟩
  split := ⟨false, 412714, 16777, unitBlocks 6, (56), 0⟩
  left :=
    .split (unitState 5 122 412714 16759 6 .enhanced false (56)) (InternalStep.mk 396378 16577 0) $
    .split (unitState 5 121 396378 32913 6 .cone false (0)) (InternalStep.mk 380424 32777 0) $
    .split (unitState 5 120 380424 48731 0 .cone false (0)) (InternalStep.mk 364824 48691 0) $
    .split (unitState 5 119 364824 64291 0 .cone false (0)) (InternalStep.mk 349622 64166 0) $
    .split (unitState 5 118 349622 79368 0 .cone false (0)) (InternalStep.mk 334766 79340 0) $
    .split (unitState 5 117 334766 94196 0 .cone false (0)) (InternalStep.mk 320346 93884 0) $
    .split (unitState 5 116 320346 108304 0 .cone false (0)) (InternalStep.mk 306211 108283 0) $
    .split (unitState 5 115 306211 122418 0 .cone false (0)) (InternalStep.mk 292468 122240 0) $
    .split (unitState 5 114 292468 135983 0 .cone false (0)) (InternalStep.mk 279072 135803 0) $
    .split (unitState 5 113 279072 149199 0 .cone false (0)) (InternalStep.mk 266002 149077 0) $
    .split (unitState 5 112 266002 162147 0 .cone false (0)) (InternalStep.mk 253260 162052 0) $
    .split (unitState 5 111 253260 174794 0 .cone false (0)) (InternalStep.mk 240870 174608 0) $
    .split (unitState 5 110 240870 186998 0 .cone false (0)) (InternalStep.mk 228767 186956 0) $
    .split (unitState 5 109 228767 199059 0 .cone false (0)) (InternalStep.mk 217019 198869 0) $
    .split (unitState 5 108 217019 210617 0 .cone false (0)) (InternalStep.mk 205551 210554 0) $
    .split (unitState 5 107 205551 222022 0 .cone false (0)) (InternalStep.mk 194419 221842 0) $
    .split (unitState 5 106 194419 232974 0 .cone false (0)) (InternalStep.mk 183592 232778 0) $
    .split (unitState 5 105 183592 243605 0 .cone false (0)) (InternalStep.mk 173061 243407 0) $
    .split (unitState 5 104 173061 253938 0 .cone false (0)) (InternalStep.mk 162786 253875 0) $
    .split (unitState 5 103 162786 264150 0 .cone false (0)) (InternalStep.mk 152852 263864 0) $
    .split (unitState 5 102 152852 273798 0 .cone false (0)) (InternalStep.mk 143157 273672 0) $
    .split (unitState 5 101 143157 283367 0 .cone false (0)) (InternalStep.mk 133724 283289 0) $
    .split (unitState 5 100 133724 292722 0 .cone false (0)) (InternalStep.mk 124545 292703 0) $
    .split (unitState 5 99 124545 301882 0 .cone false (0)) (InternalStep.mk 115632 301854 0) $
    .split (unitState 5 98 115632 310767 0 .cone false (0)) (InternalStep.mk 107016 310587 0) $
    .split (unitState 5 97 107016 319203 0 .cone false (0)) (InternalStep.mk 98649 319041 0) $
    .split (unitState 5 96 98649 327408 0 .cone false (0)) (InternalStep.mk 90504 327351 0) $
    .split (unitState 5 95 90504 335496 0 .cone false (0)) (InternalStep.mk 82669 335176 0) $
    .split (unitState 5 94 82669 343011 0 .cone false (0)) (InternalStep.mk 75012 342931 0) $
    .split (unitState 5 93 75012 350588 0 .cone false (0)) (InternalStep.mk 67611 350420 0) $
    .split (unitState 5 92 67611 357821 0 .cone false (0)) (InternalStep.mk 60398 357815 0) $
    .split (unitState 5 91 60398 365028 0 .cone false (0)) (InternalStep.mk 53417 364991 0) $
    .split (unitState 5 90 53417 371972 0 .cone false (0)) (InternalStep.mk 46683 371826 0) $
    .split (unitState 5 89 46683 378560 0 .cone false (0)) (InternalStep.mk 40139 378512 0) $
    .split (unitState 5 88 40139 385056 0 .cone false (0)) (InternalStep.mk 33814 384973 0) $
    .split (unitState 5 87 33814 391298 0 .cone false (0)) (InternalStep.mk 27753 390984 0) $
    .split (unitState 5 86 27753 397045 0 .cone false (0)) (InternalStep.mk 21844 396925 0) $
    .split (unitState 5 85 21844 402834 0 .cone false (0)) (InternalStep.mk 16167 402574 0) $
    .split (unitState 5 84 16167 408251 0 .cone false (0)) (InternalStep.mk 10626 408213 0) $
    .split (unitState 5 83 10626 413754 0 .cone false (0)) (InternalStep.mk 5312 413561 0) $
    .split (unitState 5 82 5312 418875 0 .cone false (0)) (InternalStep.mk 164 418751 0) $
    .terminal (unitState 5 81 164 423899 0 .cone false (0)) (.paired 404793 0 19106)
  right :=
    .split (unitState 123 4 16759 412714 6 .tangent true (0)) (InternalStep.mk 2 64415 0) $
    .split (unitState 123 3 2 81172 6 .cone true (0)) (InternalStep.mk 1 2500 0) $
    .terminal (unitState 123 2 1 2501 0 .cone true (0)) .square

def root_124_443211 : RootRecord where
  key := ⟨5, 124, 443211⟩
  split := ⟨false, 426032, 17179, unitBlocks 123, (-369), 0⟩
  left :=
    .split (unitState 5 123 426032 16810 123 .enhanced false (-369)) (InternalStep.mk 409344 16460 0) $
    .split (unitState 5 122 409344 33148 123 .cone false (0)) (InternalStep.mk 393084 33033 0) $
    .split (unitState 5 121 393084 49293 0 .cone false (0)) (InternalStep.mk 377157 49031 0) $
    .split (unitState 5 120 377157 64958 0 .cone false (0)) (InternalStep.mk 361554 64929 0) $
    .split (unitState 5 119 361554 80532 0 .cone false (0)) (InternalStep.mk 346409 80180 0) $
    .split (unitState 5 118 346409 95325 0 .cone false (0)) (InternalStep.mk 331580 95189 0) $
    .split (unitState 5 117 331580 110018 0 .cone false (0)) (InternalStep.mk 317187 109598 0) $
    .split (unitState 5 116 317187 123991 0 .cone false (0)) (InternalStep.mk 303050 123977 0) $
    .split (unitState 5 115 303050 138114 0 .cone false (0)) (InternalStep.mk 289363 137713 0) $
    .split (unitState 5 114 289363 151400 0 .cone false (0)) (InternalStep.mk 275937 151338 0) $
    .split (unitState 5 113 275937 164764 0 .cone false (0)) (InternalStep.mk 262838 164756 0) $
    .split (unitState 5 112 262838 177855 0 .cone false (0)) (InternalStep.mk 250096 177759 0) $
    .split (unitState 5 111 250096 190501 0 .cone false (0)) (InternalStep.mk 237762 190092 0) $
    .split (unitState 5 110 237762 202426 0 .cone false (0)) (InternalStep.mk 225687 202272 0) $
    .split (unitState 5 109 225687 214347 0 .cone false (0)) (InternalStep.mk 213967 214045 0) $
    .split (unitState 5 108 213967 225765 0 .cone false (0)) (InternalStep.mk 202500 225697 0) $
    .split (unitState 5 107 202500 237164 0 .cone false (0)) (InternalStep.mk 191423 236765 0) $
    .split (unitState 5 106 191423 247842 0 .cone false (0)) (InternalStep.mk 180571 247744 0) $
    .split (unitState 5 105 180571 258596 0 .cone false (0)) (InternalStep.mk 170016 258492 0) $
    .split (unitState 5 104 170016 269047 0 .cone false (0)) (InternalStep.mk 159744 268971 0) $
    .split (unitState 5 103 159744 279243 0 .cone false (0)) (InternalStep.mk 149762 279146 0) $
    .split (unitState 5 102 149762 289128 0 .cone false (0)) (InternalStep.mk 140046 289084 0) $
    .split (unitState 5 101 140046 298800 0 .cone false (0)) (InternalStep.mk 130593 298800 0) $
    .split (unitState 5 100 130593 308253 0 .cone false (0)) (InternalStep.mk 121420 308209 0) $
    .split (unitState 5 99 121420 317382 0 .cone false (0)) (InternalStep.mk 112563 317131 0) $
    .split (unitState 5 98 112563 325988 0 .cone false (0)) (InternalStep.mk 103929 325878 0) $
    .split (unitState 5 97 103929 334512 0 .cone false (0)) (InternalStep.mk 95545 334416 0) $
    .split (unitState 5 96 95545 342800 0 .cone false (0)) (InternalStep.mk 87408 342710 0) $
    .split (unitState 5 95 87408 350847 0 .cone false (0)) (InternalStep.mk 79534 350680 0) $
    .split (unitState 5 94 79534 358554 0 .cone false (0)) (InternalStep.mk 71863 358528 0) $
    .split (unitState 5 93 71863 366199 0 .cone false (0)) (InternalStep.mk 64449 366081 0) $
    .split (unitState 5 92 64449 373495 0 .cone false (0)) (InternalStep.mk 57247 373444 0) $
    .split (unitState 5 91 57247 380646 0 .cone false (0)) (InternalStep.mk 50323 380382 0) $
    .split (unitState 5 90 50323 387306 0 .cone false (0)) (InternalStep.mk 43578 387202 0) $
    .split (unitState 5 89 43578 393947 0 .cone false (0)) (InternalStep.mk 37024 393937 0) $
    .split (unitState 5 88 37024 400491 0 .cone false (0)) (InternalStep.mk 30690 400442 0) $
    .split (unitState 5 87 30690 406776 0 .cone false (0)) (InternalStep.mk 24621 406492 0) $
    .split (unitState 5 86 24621 412561 0 .cone false (0)) (InternalStep.mk 18705 412467 0) $
    .split (unitState 5 85 18705 418383 0 .cone false (0)) (InternalStep.mk 13022 418145 0) $
    .split (unitState 5 84 13022 423828 0 .cone false (0)) (InternalStep.mk 7476 423808 0) $
    .split (unitState 5 83 7476 429354 0 .cone false (0)) (InternalStep.mk 2158 429175 0) $
    .terminal (unitState 5 82 2158 434493 0 .cone false (0)) (.paired 422553 0 11940)
  right :=
    .split (unitState 124 4 16810 426032 123 .tangent true (0)) (InternalStep.mk 3 65888 0) $
    .split (unitState 124 3 3 82695 123 .cone true (0)) (InternalStep.mk 0 2622 0) $
    .terminal (unitState 124 2 0 2625 0 .cone true (0)) .square

def root_124_443212 : RootRecord where
  key := ⟨5, 124, 443212⟩
  split := ⟨false, 426033, 17179, unitBlocks 128, (252), 0⟩
  left :=
    .split (unitState 5 123 426033 16795 128 .enhanced false (252)) (InternalStep.mk 409344 16444 0) $
    .split (unitState 5 122 409344 33133 128 .cone false (0)) (InternalStep.mk 393084 33033 0) $
    .split (unitState 5 121 393084 49293 0 .cone false (0)) (InternalStep.mk 377157 49031 0) $
    .split (unitState 5 120 377157 64958 0 .cone false (0)) (InternalStep.mk 361554 64929 0) $
    .split (unitState 5 119 361554 80532 0 .cone false (0)) (InternalStep.mk 346409 80180 0) $
    .split (unitState 5 118 346409 95325 0 .cone false (0)) (InternalStep.mk 331580 95189 0) $
    .split (unitState 5 117 331580 110018 0 .cone false (0)) (InternalStep.mk 317187 109598 0) $
    .split (unitState 5 116 317187 123991 0 .cone false (0)) (InternalStep.mk 303050 123977 0) $
    .split (unitState 5 115 303050 138114 0 .cone false (0)) (InternalStep.mk 289363 137713 0) $
    .split (unitState 5 114 289363 151400 0 .cone false (0)) (InternalStep.mk 275937 151338 0) $
    .split (unitState 5 113 275937 164764 0 .cone false (0)) (InternalStep.mk 262838 164756 0) $
    .split (unitState 5 112 262838 177855 0 .cone false (0)) (InternalStep.mk 250096 177759 0) $
    .split (unitState 5 111 250096 190501 0 .cone false (0)) (InternalStep.mk 237762 190092 0) $
    .split (unitState 5 110 237762 202426 0 .cone false (0)) (InternalStep.mk 225687 202272 0) $
    .split (unitState 5 109 225687 214347 0 .cone false (0)) (InternalStep.mk 213967 214045 0) $
    .split (unitState 5 108 213967 225765 0 .cone false (0)) (InternalStep.mk 202500 225697 0) $
    .split (unitState 5 107 202500 237164 0 .cone false (0)) (InternalStep.mk 191423 236765 0) $
    .split (unitState 5 106 191423 247842 0 .cone false (0)) (InternalStep.mk 180571 247744 0) $
    .split (unitState 5 105 180571 258596 0 .cone false (0)) (InternalStep.mk 170016 258492 0) $
    .split (unitState 5 104 170016 269047 0 .cone false (0)) (InternalStep.mk 159744 268971 0) $
    .split (unitState 5 103 159744 279243 0 .cone false (0)) (InternalStep.mk 149762 279146 0) $
    .split (unitState 5 102 149762 289128 0 .cone false (0)) (InternalStep.mk 140046 289084 0) $
    .split (unitState 5 101 140046 298800 0 .cone false (0)) (InternalStep.mk 130593 298800 0) $
    .split (unitState 5 100 130593 308253 0 .cone false (0)) (InternalStep.mk 121420 308209 0) $
    .split (unitState 5 99 121420 317382 0 .cone false (0)) (InternalStep.mk 112563 317131 0) $
    .split (unitState 5 98 112563 325988 0 .cone false (0)) (InternalStep.mk 103929 325878 0) $
    .split (unitState 5 97 103929 334512 0 .cone false (0)) (InternalStep.mk 95545 334416 0) $
    .split (unitState 5 96 95545 342800 0 .cone false (0)) (InternalStep.mk 87408 342710 0) $
    .split (unitState 5 95 87408 350847 0 .cone false (0)) (InternalStep.mk 79534 350680 0) $
    .split (unitState 5 94 79534 358554 0 .cone false (0)) (InternalStep.mk 71863 358528 0) $
    .split (unitState 5 93 71863 366199 0 .cone false (0)) (InternalStep.mk 64449 366081 0) $
    .split (unitState 5 92 64449 373495 0 .cone false (0)) (InternalStep.mk 57247 373444 0) $
    .split (unitState 5 91 57247 380646 0 .cone false (0)) (InternalStep.mk 50323 380382 0) $
    .split (unitState 5 90 50323 387306 0 .cone false (0)) (InternalStep.mk 43578 387202 0) $
    .split (unitState 5 89 43578 393947 0 .cone false (0)) (InternalStep.mk 37024 393937 0) $
    .split (unitState 5 88 37024 400491 0 .cone false (0)) (InternalStep.mk 30690 400442 0) $
    .split (unitState 5 87 30690 406776 0 .cone false (0)) (InternalStep.mk 24621 406492 0) $
    .split (unitState 5 86 24621 412561 0 .cone false (0)) (InternalStep.mk 18705 412467 0) $
    .split (unitState 5 85 18705 418383 0 .cone false (0)) (InternalStep.mk 13022 418145 0) $
    .split (unitState 5 84 13022 423828 0 .cone false (0)) (InternalStep.mk 7476 423808 0) $
    .split (unitState 5 83 7476 429354 0 .cone false (0)) (InternalStep.mk 2158 429175 0) $
    .terminal (unitState 5 82 2158 434493 0 .cone false (0)) (.paired 422553 0 11940)
  right :=
    .split (unitState 124 4 16795 426033 128 .tangent true (0)) (InternalStep.mk 3 65888 0) $
    .split (unitState 124 3 3 82680 128 .cone true (0)) (InternalStep.mk 0 2622 0) $
    .terminal (unitState 124 2 0 2625 0 .cone true (0)) .square

def root_125_457258 : RootRecord where
  key := ⟨5, 125, 457258⟩
  split := ⟨false, 439671, 17587, unitBlocks 66, (-268), 0⟩
  left :=
    .split (unitState 5 124 439671 17389 66 .enhanced false (-268)) (InternalStep.mk 422499 17364 0) $
    .split (unitState 5 123 422499 34536 66 .cone false (0)) (InternalStep.mk 405777 34514 0) $
    .split (unitState 5 122 405777 51236 0 .cone false (0)) (InternalStep.mk 389424 51120 0) $
    .split (unitState 5 121 389424 67473 0 .cone false (0)) (InternalStep.mk 373527 67091 0) $
    .split (unitState 5 120 373527 82988 0 .cone false (0)) (InternalStep.mk 357924 82958 0) $
    .split (unitState 5 119 357924 98561 0 .cone false (0)) (InternalStep.mk 342720 98442 0) $
    .split (unitState 5 118 342720 113646 0 .cone false (0)) (InternalStep.mk 327863 113620 0) $
    .split (unitState 5 117 327863 128477 0 .cone false (0)) (InternalStep.mk 313443 128163 0) $
    .split (unitState 5 116 313443 142583 0 .cone false (0)) (InternalStep.mk 299309 142556 0) $
    .split (unitState 5 115 299309 156690 0 .cone false (0)) (InternalStep.mk 285568 156502 0) $
    .split (unitState 5 114 285568 170243 0 .cone false (0)) (InternalStep.mk 272175 170049 0) $
    .split (unitState 5 113 272175 183442 0 .cone false (0)) (InternalStep.mk 259109 183302 0) $
    .split (unitState 5 112 259109 196368 0 .cone false (0)) (InternalStep.mk 246344 196362 0) $
    .split (unitState 5 111 246344 209127 0 .cone false (0)) (InternalStep.mk 233988 208804 0) $
    .split (unitState 5 110 233988 221160 0 .cone false (0)) (InternalStep.mk 221892 221088 0) $
    .split (unitState 5 109 221892 233184 0 .cone false (0)) (InternalStep.mk 210152 232960 0) $
    .split (unitState 5 108 210152 244700 0 .cone false (0)) (InternalStep.mk 198693 244599 0) $
    .split (unitState 5 107 198693 256058 0 .cone false (0)) (InternalStep.mk 187571 255836 0) $
    .split (unitState 5 106 187571 266958 0 .cone false (0)) (InternalStep.mk 176702 266926 0) $
    .split (unitState 5 105 176702 277795 0 .cone false (0)) (InternalStep.mk 166131 277753 0) $
    .split (unitState 5 104 166131 288324 0 .cone false (0)) (InternalStep.mk 155844 288306 0) $
    .split (unitState 5 103 155844 298593 0 .cone false (0)) (InternalStep.mk 145848 298550 0) $
    .split (unitState 5 102 145848 308546 0 .cone false (0)) (InternalStep.mk 136170 308350 0) $
    .split (unitState 5 101 136170 318028 0 .cone false (0)) (InternalStep.mk 126755 317876 0) $
    .split (unitState 5 100 126755 327291 0 .cone false (0)) (InternalStep.mk 117595 327194 0) $
    .split (unitState 5 99 117595 336354 0 .cone false (0)) (InternalStep.mk 108702 336244 0) $
    .split (unitState 5 98 108702 345137 0 .cone false (0)) (InternalStep.mk 100058 345065 0) $
    .split (unitState 5 97 100058 353709 0 .cone false (0)) (InternalStep.mk 91665 353647 0) $
    .split (unitState 5 96 91665 362040 0 .cone false (0)) (InternalStep.mk 83520 361980 0) $
    .split (unitState 5 95 83520 370125 0 .cone false (0)) (InternalStep.mk 75639 369984 0) $
    .split (unitState 5 94 75639 377865 0 .cone false (0)) (InternalStep.mk 67962 377861 0) $
    .split (unitState 5 93 67962 385538 0 .cone false (0)) (InternalStep.mk 60543 385438 0) $
    .split (unitState 5 92 60543 392857 0 .cone false (0)) (InternalStep.mk 53337 392820 0) $
    .split (unitState 5 91 53337 400026 0 .cone false (0)) (InternalStep.mk 46410 399772 0) $
    .split (unitState 5 90 46410 406699 0 .cone false (0)) (InternalStep.mk 39663 406601 0) $
    .split (unitState 5 89 39663 413348 0 .cone false (0)) (InternalStep.mk 33108 413340 0) $
    .split (unitState 5 88 33108 419895 0 .cone false (0)) (InternalStep.mk 26774 419844 0) $
    .split (unitState 5 87 26774 426178 0 .cone false (0)) (InternalStep.mk 20706 425888 0) $
    .split (unitState 5 86 20706 431956 0 .cone false (0)) (InternalStep.mk 14792 431852 0) $
    .split (unitState 5 85 14792 437766 0 .cone false (0)) (InternalStep.mk 9112 437514 0) $
    .split (unitState 5 84 9112 443194 0 .cone false (0)) (InternalStep.mk 3570 443156 0) $
    .terminal (unitState 5 83 3570 448698 0 .cone false (0)) (.paired 441609 0 7089)
  right :=
    .split (unitState 125 4 17389 439671 66 .tangent true (0)) (InternalStep.mk 0 67757 0) $
    .split (unitState 125 3 0 85146 66 .cone true (0)) (InternalStep.mk 0 2667 0) $
    .terminal (unitState 125 2 0 2667 0 .cone true (0)) .square

def root_125_457259 : RootRecord where
  key := ⟨5, 125, 457259⟩
  split := ⟨false, 439672, 17587, unitBlocks 71, (358), 0⟩
  left :=
    .split (unitState 5 124 439672 17374 71 .enhanced false (358)) (InternalStep.mk 422499 17348 0) $
    .split (unitState 5 123 422499 34521 71 .cone false (0)) (InternalStep.mk 405777 34514 0) $
    .split (unitState 5 122 405777 51236 0 .cone false (0)) (InternalStep.mk 389424 51120 0) $
    .split (unitState 5 121 389424 67473 0 .cone false (0)) (InternalStep.mk 373527 67091 0) $
    .split (unitState 5 120 373527 82988 0 .cone false (0)) (InternalStep.mk 357924 82958 0) $
    .split (unitState 5 119 357924 98561 0 .cone false (0)) (InternalStep.mk 342720 98442 0) $
    .split (unitState 5 118 342720 113646 0 .cone false (0)) (InternalStep.mk 327863 113620 0) $
    .split (unitState 5 117 327863 128477 0 .cone false (0)) (InternalStep.mk 313443 128163 0) $
    .split (unitState 5 116 313443 142583 0 .cone false (0)) (InternalStep.mk 299309 142556 0) $
    .split (unitState 5 115 299309 156690 0 .cone false (0)) (InternalStep.mk 285568 156502 0) $
    .split (unitState 5 114 285568 170243 0 .cone false (0)) (InternalStep.mk 272175 170049 0) $
    .split (unitState 5 113 272175 183442 0 .cone false (0)) (InternalStep.mk 259109 183302 0) $
    .split (unitState 5 112 259109 196368 0 .cone false (0)) (InternalStep.mk 246344 196362 0) $
    .split (unitState 5 111 246344 209127 0 .cone false (0)) (InternalStep.mk 233988 208804 0) $
    .split (unitState 5 110 233988 221160 0 .cone false (0)) (InternalStep.mk 221892 221088 0) $
    .split (unitState 5 109 221892 233184 0 .cone false (0)) (InternalStep.mk 210152 232960 0) $
    .split (unitState 5 108 210152 244700 0 .cone false (0)) (InternalStep.mk 198693 244599 0) $
    .split (unitState 5 107 198693 256058 0 .cone false (0)) (InternalStep.mk 187571 255836 0) $
    .split (unitState 5 106 187571 266958 0 .cone false (0)) (InternalStep.mk 176702 266926 0) $
    .split (unitState 5 105 176702 277795 0 .cone false (0)) (InternalStep.mk 166131 277753 0) $
    .split (unitState 5 104 166131 288324 0 .cone false (0)) (InternalStep.mk 155844 288306 0) $
    .split (unitState 5 103 155844 298593 0 .cone false (0)) (InternalStep.mk 145848 298550 0) $
    .split (unitState 5 102 145848 308546 0 .cone false (0)) (InternalStep.mk 136170 308350 0) $
    .split (unitState 5 101 136170 318028 0 .cone false (0)) (InternalStep.mk 126755 317876 0) $
    .split (unitState 5 100 126755 327291 0 .cone false (0)) (InternalStep.mk 117595 327194 0) $
    .split (unitState 5 99 117595 336354 0 .cone false (0)) (InternalStep.mk 108702 336244 0) $
    .split (unitState 5 98 108702 345137 0 .cone false (0)) (InternalStep.mk 100058 345065 0) $
    .split (unitState 5 97 100058 353709 0 .cone false (0)) (InternalStep.mk 91665 353647 0) $
    .split (unitState 5 96 91665 362040 0 .cone false (0)) (InternalStep.mk 83520 361980 0) $
    .split (unitState 5 95 83520 370125 0 .cone false (0)) (InternalStep.mk 75639 369984 0) $
    .split (unitState 5 94 75639 377865 0 .cone false (0)) (InternalStep.mk 67962 377861 0) $
    .split (unitState 5 93 67962 385538 0 .cone false (0)) (InternalStep.mk 60543 385438 0) $
    .split (unitState 5 92 60543 392857 0 .cone false (0)) (InternalStep.mk 53337 392820 0) $
    .split (unitState 5 91 53337 400026 0 .cone false (0)) (InternalStep.mk 46410 399772 0) $
    .split (unitState 5 90 46410 406699 0 .cone false (0)) (InternalStep.mk 39663 406601 0) $
    .split (unitState 5 89 39663 413348 0 .cone false (0)) (InternalStep.mk 33108 413340 0) $
    .split (unitState 5 88 33108 419895 0 .cone false (0)) (InternalStep.mk 26774 419844 0) $
    .split (unitState 5 87 26774 426178 0 .cone false (0)) (InternalStep.mk 20706 425888 0) $
    .split (unitState 5 86 20706 431956 0 .cone false (0)) (InternalStep.mk 14792 431852 0) $
    .split (unitState 5 85 14792 437766 0 .cone false (0)) (InternalStep.mk 9112 437514 0) $
    .split (unitState 5 84 9112 443194 0 .cone false (0)) (InternalStep.mk 3570 443156 0) $
    .terminal (unitState 5 83 3570 448698 0 .cone false (0)) (.paired 441609 0 7089)
  right :=
    .split (unitState 125 4 17374 439672 71 .tangent true (0)) (InternalStep.mk 0 67757 0) $
    .split (unitState 125 3 0 85131 71 .cone true (0)) (InternalStep.mk 0 2667 0) $
    .terminal (unitState 125 2 0 2667 0 .cone true (0)) .square

def root_126_471636 : RootRecord where
  key := ⟨5, 126, 471636⟩
  split := ⟨false, 453634, 18002, unitBlocks 300, (-340), 0⟩
  left :=
    .split (unitState 5 125 453634 17102 300 .enhanced false (-340)) (InternalStep.mk 436150 16698 0) $
    .split (unitState 5 124 436150 34182 300 .cone false (0)) (InternalStep.mk 419213 34121 0) $
    .split (unitState 5 123 419213 51058 0 .cone false (0)) (InternalStep.mk 402456 50976 0) $
    .split (unitState 5 122 402456 67733 0 .cone false (0)) (InternalStep.mk 386130 67509 0) $
    .split (unitState 5 121 386130 83835 0 .cone false (0)) (InternalStep.mk 370139 83825 0) $
    .split (unitState 5 120 370139 99816 0 .cone false (0)) (InternalStep.mk 354534 99793 0) $
    .split (unitState 5 119 354534 115398 0 .cone false (0)) (InternalStep.mk 339388 115048 0) $
    .split (unitState 5 118 339388 130194 0 .cone false (0)) (InternalStep.mk 324559 130056 0) $
    .split (unitState 5 117 324559 144885 0 .cone false (0)) (InternalStep.mk 310167 144459 0) $
    .split (unitState 5 116 310167 158851 0 .cone false (0)) (InternalStep.mk 296032 158827 0) $
    .split (unitState 5 115 296032 172962 0 .cone false (0)) (InternalStep.mk 282348 172547 0) $
    .split (unitState 5 114 282348 186231 0 .cone false (0)) (InternalStep.mk 268926 186151 0) $
    .split (unitState 5 113 268926 199573 0 .cone false (0)) (InternalStep.mk 255832 199543 0) $
    .split (unitState 5 112 255832 212637 0 .cone false (0)) (InternalStep.mk 243068 212626 0) $
    .split (unitState 5 111 243068 225390 0 .cone false (0)) (InternalStep.mk 230658 225280 0) $
    .split (unitState 5 110 230658 237690 0 .cone false (0)) (InternalStep.mk 218592 237498 0) $
    .split (unitState 5 109 218592 249564 0 .cone false (0)) (InternalStep.mk 206882 249220 0) $
    .split (unitState 5 108 206882 260930 0 .cone false (0)) (InternalStep.mk 195399 260923 0) $
    .split (unitState 5 107 195399 272406 0 .cone false (0)) (InternalStep.mk 184254 272274 0) $
    .split (unitState 5 106 184254 283419 0 .cone false (0)) (InternalStep.mk 173416 283263 0) $
    .split (unitState 5 105 173416 294101 0 .cone false (0)) (InternalStep.mk 162876 293935 0) $
    .split (unitState 5 104 162876 304475 0 .cone false (0)) (InternalStep.mk 152594 304436 0) $
    .split (unitState 5 103 152594 314718 0 .cone false (0)) (InternalStep.mk 142655 314448 0) $
    .split (unitState 5 102 142655 324387 0 .cone false (0)) (InternalStep.mk 132957 324269 0) $
    .split (unitState 5 101 132957 333967 0 .cone false (0)) (InternalStep.mk 123523 333889 0) $
    .split (unitState 5 100 123523 343323 0 .cone false (0)) (InternalStep.mk 114345 343296 0) $
    .split (unitState 5 99 114345 352474 0 .cone false (0)) (InternalStep.mk 105435 352430 0) $
    .split (unitState 5 98 105435 361340 0 .cone false (0)) (InternalStep.mk 96775 361330 0) $
    .split (unitState 5 97 96775 369990 0 .cone false (0)) (InternalStep.mk 88367 369986 0) $
    .split (unitState 5 96 88367 378394 0 .cone false (0)) (InternalStep.mk 80208 378388 0) $
    .split (unitState 5 95 80208 386547 0 .cone false (0)) (InternalStep.mk 72314 386456 0) $
    .split (unitState 5 94 72314 394350 0 .cone false (0)) (InternalStep.mk 64672 394206 0) $
    .split (unitState 5 93 64672 401848 0 .cone false (0)) (InternalStep.mk 57288 401608 0) $
    .split (unitState 5 92 57288 408992 0 .cone false (0)) (InternalStep.mk 50094 408906 0) $
    .split (unitState 5 91 50094 416100 0 .cone false (0)) (InternalStep.mk 43134 415975 0) $
    .split (unitState 5 90 43134 422935 0 .cone false (0)) (InternalStep.mk 36378 422871 0) $
    .split (unitState 5 89 36378 429627 0 .cone false (0)) (InternalStep.mk 29904 429297 0) $
    .split (unitState 5 88 29904 435771 0 .cone false (0)) (InternalStep.mk 23562 435750 0) $
    .split (unitState 5 87 23562 442092 0 .cone false (0)) (InternalStep.mk 17487 441828 0) $
    .split (unitState 5 86 17487 447903 0 .cone false (0)) (InternalStep.mk 11567 447821 0) $
    .split (unitState 5 85 11567 453741 0 .cone false (0)) (InternalStep.mk 5882 453507 0) $
    .split (unitState 5 84 5882 459192 0 .cone false (0)) (InternalStep.mk 336 459168 0) $
    .terminal (unitState 5 83 336 464714 0 .cone false (0)) (.paired 444843 0 19871)
  right :=
    .split (unitState 126 4 17102 453634 300 .tangent true (0)) (InternalStep.mk 4 68999 0) $
    .split (unitState 126 3 4 86097 300 .cone true (0)) (InternalStep.mk 1 2622 0) $
    .terminal (unitState 126 2 1 2625 0 .cone true (0)) .square

def root_126_471637 : RootRecord where
  key := ⟨5, 126, 471637⟩
  split := ⟨false, 453635, 18002, unitBlocks 305, (291), 0⟩
  left :=
    .split (unitState 5 125 453635 17087 305 .enhanced false (291)) (InternalStep.mk 436150 16682 0) $
    .split (unitState 5 124 436150 34167 305 .cone false (0)) (InternalStep.mk 419213 34121 0) $
    .split (unitState 5 123 419213 51058 0 .cone false (0)) (InternalStep.mk 402456 50976 0) $
    .split (unitState 5 122 402456 67733 0 .cone false (0)) (InternalStep.mk 386130 67509 0) $
    .split (unitState 5 121 386130 83835 0 .cone false (0)) (InternalStep.mk 370139 83825 0) $
    .split (unitState 5 120 370139 99816 0 .cone false (0)) (InternalStep.mk 354534 99793 0) $
    .split (unitState 5 119 354534 115398 0 .cone false (0)) (InternalStep.mk 339388 115048 0) $
    .split (unitState 5 118 339388 130194 0 .cone false (0)) (InternalStep.mk 324559 130056 0) $
    .split (unitState 5 117 324559 144885 0 .cone false (0)) (InternalStep.mk 310167 144459 0) $
    .split (unitState 5 116 310167 158851 0 .cone false (0)) (InternalStep.mk 296032 158827 0) $
    .split (unitState 5 115 296032 172962 0 .cone false (0)) (InternalStep.mk 282348 172547 0) $
    .split (unitState 5 114 282348 186231 0 .cone false (0)) (InternalStep.mk 268926 186151 0) $
    .split (unitState 5 113 268926 199573 0 .cone false (0)) (InternalStep.mk 255832 199543 0) $
    .split (unitState 5 112 255832 212637 0 .cone false (0)) (InternalStep.mk 243068 212626 0) $
    .split (unitState 5 111 243068 225390 0 .cone false (0)) (InternalStep.mk 230658 225280 0) $
    .split (unitState 5 110 230658 237690 0 .cone false (0)) (InternalStep.mk 218592 237498 0) $
    .split (unitState 5 109 218592 249564 0 .cone false (0)) (InternalStep.mk 206882 249220 0) $
    .split (unitState 5 108 206882 260930 0 .cone false (0)) (InternalStep.mk 195399 260923 0) $
    .split (unitState 5 107 195399 272406 0 .cone false (0)) (InternalStep.mk 184254 272274 0) $
    .split (unitState 5 106 184254 283419 0 .cone false (0)) (InternalStep.mk 173416 283263 0) $
    .split (unitState 5 105 173416 294101 0 .cone false (0)) (InternalStep.mk 162876 293935 0) $
    .split (unitState 5 104 162876 304475 0 .cone false (0)) (InternalStep.mk 152594 304436 0) $
    .split (unitState 5 103 152594 314718 0 .cone false (0)) (InternalStep.mk 142655 314448 0) $
    .split (unitState 5 102 142655 324387 0 .cone false (0)) (InternalStep.mk 132957 324269 0) $
    .split (unitState 5 101 132957 333967 0 .cone false (0)) (InternalStep.mk 123523 333889 0) $
    .split (unitState 5 100 123523 343323 0 .cone false (0)) (InternalStep.mk 114345 343296 0) $
    .split (unitState 5 99 114345 352474 0 .cone false (0)) (InternalStep.mk 105435 352430 0) $
    .split (unitState 5 98 105435 361340 0 .cone false (0)) (InternalStep.mk 96775 361330 0) $
    .split (unitState 5 97 96775 369990 0 .cone false (0)) (InternalStep.mk 88367 369986 0) $
    .split (unitState 5 96 88367 378394 0 .cone false (0)) (InternalStep.mk 80208 378388 0) $
    .split (unitState 5 95 80208 386547 0 .cone false (0)) (InternalStep.mk 72314 386456 0) $
    .split (unitState 5 94 72314 394350 0 .cone false (0)) (InternalStep.mk 64672 394206 0) $
    .split (unitState 5 93 64672 401848 0 .cone false (0)) (InternalStep.mk 57288 401608 0) $
    .split (unitState 5 92 57288 408992 0 .cone false (0)) (InternalStep.mk 50094 408906 0) $
    .split (unitState 5 91 50094 416100 0 .cone false (0)) (InternalStep.mk 43134 415975 0) $
    .split (unitState 5 90 43134 422935 0 .cone false (0)) (InternalStep.mk 36378 422871 0) $
    .split (unitState 5 89 36378 429627 0 .cone false (0)) (InternalStep.mk 29904 429297 0) $
    .split (unitState 5 88 29904 435771 0 .cone false (0)) (InternalStep.mk 23562 435750 0) $
    .split (unitState 5 87 23562 442092 0 .cone false (0)) (InternalStep.mk 17487 441828 0) $
    .split (unitState 5 86 17487 447903 0 .cone false (0)) (InternalStep.mk 11567 447821 0) $
    .split (unitState 5 85 11567 453741 0 .cone false (0)) (InternalStep.mk 5882 453507 0) $
    .split (unitState 5 84 5882 459192 0 .cone false (0)) (InternalStep.mk 336 459168 0) $
    .terminal (unitState 5 83 336 464714 0 .cone false (0)) (.paired 444843 0 19871)
  right :=
    .split (unitState 126 4 17087 453635 305 .tangent true (0)) (InternalStep.mk 4 68999 0) $
    .split (unitState 126 3 4 86082 305 .cone true (0)) (InternalStep.mk 1 2622 0) $
    .terminal (unitState 126 2 1 2625 0 .cone true (0)) .square

def root_127_486351 : RootRecord where
  key := ⟨5, 127, 486351⟩
  split := ⟨false, 467928, 18423, unitBlocks 307, (-60), 0⟩
  left :=
    .split (unitState 5 126 467928 17502 307 .enhanced false (-60)) (InternalStep.mk 449946 17427 0) $
    .split (unitState 5 125 449946 35409 307 .cone false (0)) (InternalStep.mk 432650 35174 0) $
    .split (unitState 5 124 432650 52470 0 .cone false (0)) (InternalStep.mk 415493 52381 0) $
    .split (unitState 5 123 415493 69538 0 .cone false (0)) (InternalStep.mk 398766 69336 0) $
    .split (unitState 5 122 398766 86063 0 .cone false (0)) (InternalStep.mk 382409 85961 0) $
    .split (unitState 5 121 382409 102318 0 .cone false (0)) (InternalStep.mk 366509 101946 0) $
    .split (unitState 5 120 366509 117846 0 .cone false (0)) (InternalStep.mk 350904 117822 0) $
    .split (unitState 5 119 350904 133427 0 .cone false (0)) (InternalStep.mk 335699 133310 0) $
    .split (unitState 5 118 335699 148515 0 .cone false (0)) (InternalStep.mk 320842 148487 0) $
    .split (unitState 5 117 320842 163344 0 .cone false (0)) (InternalStep.mk 306423 163024 0) $
    .split (unitState 5 116 306423 177443 0 .cone false (0)) (InternalStep.mk 292291 177406 0) $
    .split (unitState 5 115 292291 191538 0 .cone false (0)) (InternalStep.mk 278553 191336 0) $
    .split (unitState 5 114 278553 205074 0 .cone false (0)) (InternalStep.mk 265164 204862 0) $
    .split (unitState 5 113 265164 218251 0 .cone false (0)) (InternalStep.mk 252103 218089 0) $
    .split (unitState 5 112 252103 231150 0 .cone false (0)) (InternalStep.mk 239344 231118 0) $
    .split (unitState 5 111 239344 243877 0 .cone false (0)) (InternalStep.mk 226995 243524 0) $
    .split (unitState 5 110 226995 255873 0 .cone false (0)) (InternalStep.mk 214907 255767 0) $
    .split (unitState 5 109 214907 267855 0 .cone false (0)) (InternalStep.mk 203176 267593 0) $
    .split (unitState 5 108 203176 279324 0 .cone false (0)) (InternalStep.mk 191700 279288 0) $
    .split (unitState 5 107 191700 290764 0 .cone false (0)) (InternalStep.mk 180616 290389 0) $
    .split (unitState 5 106 180616 301473 0 .cone false (0)) (InternalStep.mk 169759 301391 0) $
    .split (unitState 5 105 169759 312248 0 .cone false (0)) (InternalStep.mk 159201 312152 0) $
    .split (unitState 5 104 159201 322710 0 .cone false (0)) (InternalStep.mk 148928 322634 0) $
    .split (unitState 5 103 148928 332907 0 .cone false (0)) (InternalStep.mk 138947 332802 0) $
    .split (unitState 5 102 138947 342783 0 .cone false (0)) (InternalStep.mk 129234 342723 0) $
    .split (unitState 5 101 129234 352436 0 .cone false (0)) (InternalStep.mk 119786 352412 0) $
    .split (unitState 5 100 119786 361860 0 .cone false (0)) (InternalStep.mk 110620 361784 0) $
    .split (unitState 5 99 110620 370950 0 .cone false (0)) (InternalStep.mk 101772 370659 0) $
    .split (unitState 5 98 101772 379507 0 .cone false (0)) (InternalStep.mk 93149 379349 0) $
    .split (unitState 5 97 93149 387972 0 .cone false (0)) (InternalStep.mk 84778 387820 0) $
    .split (unitState 5 96 84778 396191 0 .cone false (0)) (InternalStep.mk 76632 396132 0) $
    .split (unitState 5 95 76632 404278 0 .cone false (0)) (InternalStep.mk 68799 403944 0) $
    .split (unitState 5 94 68799 411777 0 .cone false (0)) (InternalStep.mk 61147 411671 0) $
    .split (unitState 5 93 61147 419323 0 .cone false (0)) (InternalStep.mk 53754 419117 0) $
    .split (unitState 5 92 53754 426510 0 .cone false (0)) (InternalStep.mk 46552 426454 0) $
    .split (unitState 5 91 46552 433656 0 .cone false (0)) (InternalStep.mk 39585 433557 0) $
    .split (unitState 5 90 39585 440524 0 .cone false (0)) (InternalStep.mk 32823 440482 0) $
    .split (unitState 5 89 32823 447244 0 .cone false (0)) (InternalStep.mk 26344 446932 0) $
    .split (unitState 5 88 26344 453411 0 .cone false (0)) (InternalStep.mk 19998 453404 0) $
    .split (unitState 5 87 19998 459750 0 .cone false (0)) (InternalStep.mk 13920 459496 0) $
    .split (unitState 5 86 13920 465574 0 .cone false (0)) (InternalStep.mk 7998 465498 0) $
    .split (unitState 5 85 7998 471420 0 .cone false (0)) (InternalStep.mk 2312 471188 0) $
    .terminal (unitState 5 84 2312 476874 0 .cone false (0)) (.paired 464066 0 12808)
  right :=
    .split (unitState 127 4 17502 467928 307 .tangent true (0)) (InternalStep.mk 0 71017 0) $
    .split (unitState 127 3 0 88519 307 .cone true (0)) (InternalStep.mk 0 2752 0) $
    .terminal (unitState 127 2 0 2752 0 .cone true (0)) .square

def records12 : List RootRecord := [root_123_429491, root_124_443211, root_124_443212, root_125_457258, root_125_457259, root_126_471636, root_126_471637, root_127_486351]

set_option maxHeartbeats 6000000 in
private theorem records12_checked_impl : records12.all RootRecord.degreeFiveChecked = true := by decide +kernel

theorem records12_checked : records12.all RootRecord.degreeFiveChecked = true := records12_checked_impl

end
end BDD.GeneralDegree.DegreeFive.Bridge
