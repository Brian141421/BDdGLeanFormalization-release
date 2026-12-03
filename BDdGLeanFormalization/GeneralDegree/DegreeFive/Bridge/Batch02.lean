module

public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Support

import all Mathlib.Data.List.Sort

namespace BDD.GeneralDegree.DegreeFive.Bridge

@[expose] public section
open UnitTransfer

set_option maxRecDepth 8192

def root_83_94172 : RootRecord where
  key := ⟨5, 83, 94172⟩
  split := ⟨false, 88821, 5351, unitBlocks 93, (-200), 0⟩
  left :=
    .split (unitState 5 82 88821 5072 93 .enhanced false (-200)) (InternalStep.mk 83681 4969 0) $
    .split (unitState 5 81 83681 10109 93 .cone false (0)) (InternalStep.mk 78813 9916 0) $
    .split (unitState 5 80 78813 14784 0 .cone false (0)) (InternalStep.mk 74016 14724 0) $
    .split (unitState 5 79 74016 19521 0 .cone false (0)) (InternalStep.mk 69441 19260 0) $
    .split (unitState 5 78 69441 23835 0 .cone false (0)) (InternalStep.mk 64974 23807 0) $
    .split (unitState 5 77 64974 28274 0 .cone false (0)) (InternalStep.mk 60676 28222 0) $
    .split (unitState 5 76 60676 32520 0 .cone false (0)) (InternalStep.mk 56525 32515 0) $
    .split (unitState 5 75 56525 36666 0 .cone false (0)) (InternalStep.mk 52590 36420 0) $
    .split (unitState 5 74 52590 40355 0 .cone false (0)) (InternalStep.mk 48766 40267 0) $
    .split (unitState 5 73 48766 44091 0 .cone false (0)) (InternalStep.mk 45114 43905 0) $
    .split (unitState 5 72 45114 47557 0 .cone false (0)) (InternalStep.mk 41562 47542 0) $
    .split (unitState 5 71 41562 51094 0 .cone false (0)) (InternalStep.mk 38198 50888 0) $
    .split (unitState 5 70 38198 54252 0 .cone false (0)) (InternalStep.mk 34944 54148 0) $
    .split (unitState 5 69 34944 57402 0 .cone false (0)) (InternalStep.mk 31809 57350 0) $
    .split (unitState 5 68 31809 60485 0 .cone false (0)) (InternalStep.mk 28798 60451 0) $
    .split (unitState 5 67 28798 63462 0 .cone false (0)) (InternalStep.mk 25929 63361 0) $
    .split (unitState 5 66 25929 66230 0 .cone false (0)) (InternalStep.mk 23166 66190 0) $
    .split (unitState 5 65 23166 68953 0 .cone false (0)) (InternalStep.mk 20553 68787 0) $
    .split (unitState 5 64 20553 71400 0 .cone false (0)) (InternalStep.mk 18016 71386 0) $
    .split (unitState 5 63 18016 73923 0 .cone false (0)) (InternalStep.mk 15624 73776 0) $
    .split (unitState 5 62 15624 76168 0 .cone false (0)) (InternalStep.mk 13330 76060 0) $
    .split (unitState 5 61 13330 78354 0 .cone false (0)) (InternalStep.mk 11163 78158 0) $
    .split (unitState 5 60 11163 80325 0 .cone false (0)) (InternalStep.mk 9057 80288 0) $
    .split (unitState 5 59 9057 82394 0 .cone false (0)) (InternalStep.mk 7080 82236 0) $
    .split (unitState 5 58 7080 84213 0 .cone false (0)) (InternalStep.mk 5162 84197 0) $
    .split (unitState 5 57 5162 86115 0 .cone false (0)) (InternalStep.mk 3363 85993 0) $
    .split (unitState 5 56 3363 87792 0 .cone false (0)) (InternalStep.mk 1624 87784 0) $
    .terminal (unitState 5 55 1624 89523 0 .cone false (0)) (.paired 89401 11 100)
  right :=
    .split (unitState 83 4 5072 88821 93 .tangent true (0)) (InternalStep.mk 0 20234 0) $
    .split (unitState 83 3 0 25306 93 .cone true (0)) (InternalStep.mk 0 1190 0) $
    .terminal (unitState 83 2 0 1190 0 .cone true (0)) .square

def root_83_94173 : RootRecord where
  key := ⟨5, 83, 94173⟩
  split := ⟨false, 88822, 5351, unitBlocks 98, (216), 0⟩
  left :=
    .split (unitState 5 82 88822 5057 98 .enhanced false (216)) (InternalStep.mk 83681 4953 0) $
    .split (unitState 5 81 83681 10094 98 .cone false (0)) (InternalStep.mk 78813 9916 0) $
    .split (unitState 5 80 78813 14784 0 .cone false (0)) (InternalStep.mk 74016 14724 0) $
    .split (unitState 5 79 74016 19521 0 .cone false (0)) (InternalStep.mk 69441 19260 0) $
    .split (unitState 5 78 69441 23835 0 .cone false (0)) (InternalStep.mk 64974 23807 0) $
    .split (unitState 5 77 64974 28274 0 .cone false (0)) (InternalStep.mk 60676 28222 0) $
    .split (unitState 5 76 60676 32520 0 .cone false (0)) (InternalStep.mk 56525 32515 0) $
    .split (unitState 5 75 56525 36666 0 .cone false (0)) (InternalStep.mk 52590 36420 0) $
    .split (unitState 5 74 52590 40355 0 .cone false (0)) (InternalStep.mk 48766 40267 0) $
    .split (unitState 5 73 48766 44091 0 .cone false (0)) (InternalStep.mk 45114 43905 0) $
    .split (unitState 5 72 45114 47557 0 .cone false (0)) (InternalStep.mk 41562 47542 0) $
    .split (unitState 5 71 41562 51094 0 .cone false (0)) (InternalStep.mk 38198 50888 0) $
    .split (unitState 5 70 38198 54252 0 .cone false (0)) (InternalStep.mk 34944 54148 0) $
    .split (unitState 5 69 34944 57402 0 .cone false (0)) (InternalStep.mk 31809 57350 0) $
    .split (unitState 5 68 31809 60485 0 .cone false (0)) (InternalStep.mk 28798 60451 0) $
    .split (unitState 5 67 28798 63462 0 .cone false (0)) (InternalStep.mk 25929 63361 0) $
    .split (unitState 5 66 25929 66230 0 .cone false (0)) (InternalStep.mk 23166 66190 0) $
    .split (unitState 5 65 23166 68953 0 .cone false (0)) (InternalStep.mk 20553 68787 0) $
    .split (unitState 5 64 20553 71400 0 .cone false (0)) (InternalStep.mk 18016 71386 0) $
    .split (unitState 5 63 18016 73923 0 .cone false (0)) (InternalStep.mk 15624 73776 0) $
    .split (unitState 5 62 15624 76168 0 .cone false (0)) (InternalStep.mk 13330 76060 0) $
    .split (unitState 5 61 13330 78354 0 .cone false (0)) (InternalStep.mk 11163 78158 0) $
    .split (unitState 5 60 11163 80325 0 .cone false (0)) (InternalStep.mk 9057 80288 0) $
    .split (unitState 5 59 9057 82394 0 .cone false (0)) (InternalStep.mk 7080 82236 0) $
    .split (unitState 5 58 7080 84213 0 .cone false (0)) (InternalStep.mk 5162 84197 0) $
    .split (unitState 5 57 5162 86115 0 .cone false (0)) (InternalStep.mk 3363 85993 0) $
    .split (unitState 5 56 3363 87792 0 .cone false (0)) (InternalStep.mk 1624 87784 0) $
    .terminal (unitState 5 55 1624 89523 0 .cone false (0)) (.paired 89401 11 100)
  right :=
    .split (unitState 83 4 5057 88822 98 .tangent true (0)) (InternalStep.mk 0 20234 0) $
    .split (unitState 83 3 0 25291 98 .cone true (0)) (InternalStep.mk 0 1190 0) $
    .terminal (unitState 83 2 0 1190 0 .cone true (0)) .square

def root_84_98592 : RootRecord where
  key := ⟨5, 84, 98592⟩
  split := ⟨false, 93053, 5539, unitBlocks 18, (-410), 0⟩
  left :=
    .split (unitState 5 83 93053 5485 18 .enhanced false (-410)) (InternalStep.mk 87731 5376 0) $
    .split (unitState 5 82 87731 10698 18 .cone false (0)) (InternalStep.mk 82615 10550 0) $
    .split (unitState 5 81 82615 15666 0 .cone false (0)) (InternalStep.mk 77679 15462 0) $
    .split (unitState 5 80 77679 20398 0 .cone false (0)) (InternalStep.mk 72876 20361 0) $
    .split (unitState 5 79 72876 25164 0 .cone false (0)) (InternalStep.mk 68256 25080 0) $
    .split (unitState 5 78 68256 29700 0 .cone false (0)) (InternalStep.mk 63804 29612 0) $
    .split (unitState 5 77 63804 34064 0 .cone false (0)) (InternalStep.mk 59521 33952 0) $
    .split (unitState 5 76 59521 38235 0 .cone false (0)) (InternalStep.mk 55385 38170 0) $
    .split (unitState 5 75 55385 42306 0 .cone false (0)) (InternalStep.mk 51390 42296 0) $
    .split (unitState 5 74 51390 46291 0 .cone false (0)) (InternalStep.mk 47545 46285 0) $
    .split (unitState 5 73 47545 50130 0 .cone false (0)) (InternalStep.mk 43873 50022 0) $
    .split (unitState 5 72 43873 53694 0 .cone false (0)) (InternalStep.mk 40320 53682 0) $
    .split (unitState 5 71 40320 57235 0 .cone false (0)) (InternalStep.mk 36920 57170 0) $
    .split (unitState 5 70 36920 60570 0 .cone false (0)) (InternalStep.mk 33649 60532 0) $
    .split (unitState 5 69 33649 63803 0 .cone false (0)) (InternalStep.mk 30567 63541 0) $
    .split (unitState 5 68 30567 66623 0 .cone false (0)) (InternalStep.mk 27557 66584 0) $
    .split (unitState 5 67 27557 69594 0 .cone false (0)) (InternalStep.mk 24723 69354 0) $
    .split (unitState 5 66 24723 72188 0 .cone false (0)) (InternalStep.mk 21978 72076 0) $
    .split (unitState 5 65 21978 74821 0 .cone false (0)) (InternalStep.mk 19383 74583 0) $
    .split (unitState 5 64 19383 77178 0 .cone false (0)) (InternalStep.mk 16848 77155 0) $
    .split (unitState 5 63 16848 79690 0 .cone false (0)) (InternalStep.mk 14427 79656 0) $
    .split (unitState 5 62 14427 82077 0 .cone false (0)) (InternalStep.mk 12121 82015 0) $
    .split (unitState 5 61 12121 84321 0 .cone false (0)) (InternalStep.mk 9943 84167 0) $
    .split (unitState 5 60 9943 86345 0 .cone false (0)) (InternalStep.mk 7842 86287 0) $
    .split (unitState 5 59 7842 88388 0 .cone false (0)) (InternalStep.mk 5841 88323 0) $
    .split (unitState 5 58 5841 90324 0 .cone false (0)) (InternalStep.mk 3944 90224 0) $
    .split (unitState 5 57 3944 92121 0 .cone false (0)) (InternalStep.mk 2166 91915 0) $
    .split (unitState 5 56 2166 93693 0 .cone false (0)) (InternalStep.mk 434 93656 0) $
    .terminal (unitState 5 55 434 95388 0 .cone false (0)) (.paired 90591 11 4775)
  right :=
    .split (unitState 84 4 5485 93053 18 .tangent true (0)) (InternalStep.mk 3 20773 0) $
    .split (unitState 84 3 3 26255 18 .cone true (0)) (InternalStep.mk 1 1160 0) $
    .terminal (unitState 84 2 1 1162 0 .cone true (0)) .square

def root_84_98593 : RootRecord where
  key := ⟨5, 84, 98593⟩
  split := ⟨false, 93054, 5539, unitBlocks 23, (11), 0⟩
  left :=
    .split (unitState 5 83 93054 5470 23 .enhanced false (11)) (InternalStep.mk 87731 5360 0) $
    .split (unitState 5 82 87731 10683 23 .cone false (0)) (InternalStep.mk 82615 10550 0) $
    .split (unitState 5 81 82615 15666 0 .cone false (0)) (InternalStep.mk 77679 15462 0) $
    .split (unitState 5 80 77679 20398 0 .cone false (0)) (InternalStep.mk 72876 20361 0) $
    .split (unitState 5 79 72876 25164 0 .cone false (0)) (InternalStep.mk 68256 25080 0) $
    .split (unitState 5 78 68256 29700 0 .cone false (0)) (InternalStep.mk 63804 29612 0) $
    .split (unitState 5 77 63804 34064 0 .cone false (0)) (InternalStep.mk 59521 33952 0) $
    .split (unitState 5 76 59521 38235 0 .cone false (0)) (InternalStep.mk 55385 38170 0) $
    .split (unitState 5 75 55385 42306 0 .cone false (0)) (InternalStep.mk 51390 42296 0) $
    .split (unitState 5 74 51390 46291 0 .cone false (0)) (InternalStep.mk 47545 46285 0) $
    .split (unitState 5 73 47545 50130 0 .cone false (0)) (InternalStep.mk 43873 50022 0) $
    .split (unitState 5 72 43873 53694 0 .cone false (0)) (InternalStep.mk 40320 53682 0) $
    .split (unitState 5 71 40320 57235 0 .cone false (0)) (InternalStep.mk 36920 57170 0) $
    .split (unitState 5 70 36920 60570 0 .cone false (0)) (InternalStep.mk 33649 60532 0) $
    .split (unitState 5 69 33649 63803 0 .cone false (0)) (InternalStep.mk 30567 63541 0) $
    .split (unitState 5 68 30567 66623 0 .cone false (0)) (InternalStep.mk 27557 66584 0) $
    .split (unitState 5 67 27557 69594 0 .cone false (0)) (InternalStep.mk 24723 69354 0) $
    .split (unitState 5 66 24723 72188 0 .cone false (0)) (InternalStep.mk 21978 72076 0) $
    .split (unitState 5 65 21978 74821 0 .cone false (0)) (InternalStep.mk 19383 74583 0) $
    .split (unitState 5 64 19383 77178 0 .cone false (0)) (InternalStep.mk 16848 77155 0) $
    .split (unitState 5 63 16848 79690 0 .cone false (0)) (InternalStep.mk 14427 79656 0) $
    .split (unitState 5 62 14427 82077 0 .cone false (0)) (InternalStep.mk 12121 82015 0) $
    .split (unitState 5 61 12121 84321 0 .cone false (0)) (InternalStep.mk 9943 84167 0) $
    .split (unitState 5 60 9943 86345 0 .cone false (0)) (InternalStep.mk 7842 86287 0) $
    .split (unitState 5 59 7842 88388 0 .cone false (0)) (InternalStep.mk 5841 88323 0) $
    .split (unitState 5 58 5841 90324 0 .cone false (0)) (InternalStep.mk 3944 90224 0) $
    .split (unitState 5 57 3944 92121 0 .cone false (0)) (InternalStep.mk 2166 91915 0) $
    .split (unitState 5 56 2166 93693 0 .cone false (0)) (InternalStep.mk 434 93656 0) $
    .terminal (unitState 5 55 434 95388 0 .cone false (0)) (.paired 90591 11 4775)
  right :=
    .split (unitState 84 4 5470 93054 23 .tangent true (0)) (InternalStep.mk 3 20773 0) $
    .split (unitState 84 3 3 26240 23 .cone true (0)) (InternalStep.mk 1 1160 0) $
    .terminal (unitState 84 2 1 1162 0 .cone true (0)) .square

def root_85_103167 : RootRecord where
  key := ⟨5, 85, 103167⟩
  split := ⟨false, 97435, 5732, unitBlocks 161, (-126), 0⟩
  left :=
    .split (unitState 5 84 97435 5249 161 .enhanced false (-126)) (InternalStep.mk 91917 5169 0) $
    .split (unitState 5 83 91917 10687 161 .cone false (0)) (InternalStep.mk 86735 10502 0) $
    .split (unitState 5 82 86735 15684 0 .cone false (0)) (InternalStep.mk 81590 15596 0) $
    .split (unitState 5 81 81590 20741 0 .cone false (0)) (InternalStep.mk 76626 20647 0) $
    .split (unitState 5 80 76626 25611 0 .cone false (0)) (InternalStep.mk 71816 25601 0) $
    .split (unitState 5 79 71816 30411 0 .cone false (0)) (InternalStep.mk 67229 30196 0) $
    .split (unitState 5 78 67229 34783 0 .cone false (0)) (InternalStep.mk 62790 34643 0) $
    .split (unitState 5 77 62790 39082 0 .cone false (0)) (InternalStep.mk 58520 38918 0) $
    .split (unitState 5 76 58520 43188 0 .cone false (0)) (InternalStep.mk 54378 43146 0) $
    .split (unitState 5 75 54378 47288 0 .cone false (0)) (InternalStep.mk 50415 47151 0) $
    .split (unitState 5 74 50415 51114 0 .cone false (0)) (InternalStep.mk 46583 51056 0) $
    .split (unitState 5 73 46583 54888 0 .cone false (0)) (InternalStep.mk 42924 54728 0) $
    .split (unitState 5 72 42924 58387 0 .cone false (0)) (InternalStep.mk 39384 58323 0) $
    .split (unitState 5 71 39384 61863 0 .cone false (0)) (InternalStep.mk 35997 61746 0) $
    .split (unitState 5 70 35997 65133 0 .cone false (0)) (InternalStep.mk 32739 65043 0) $
    .split (unitState 5 69 32739 68301 0 .cone false (0)) (InternalStep.mk 29601 68259 0) $
    .split (unitState 5 68 29601 71397 0 .cone false (0)) (InternalStep.mk 26588 71369 0) $
    .split (unitState 5 67 26588 74382 0 .cone false (0)) (InternalStep.mk 23718 74283 0) $
    .split (unitState 5 66 23718 77153 0 .cone false (0)) (InternalStep.mk 20955 77111 0) $
    .split (unitState 5 65 20955 79874 0 .cone false (0)) (InternalStep.mk 18343 79702 0) $
    .split (unitState 5 64 18343 82314 0 .cone false (0)) (InternalStep.mk 15808 82290 0) $
    .split (unitState 5 63 15808 84825 0 .cone false (0)) (InternalStep.mk 13419 84664 0) $
    .split (unitState 5 62 13419 87053 0 .cone false (0)) (InternalStep.mk 11098 87049 0) $
    .split (unitState 5 61 11098 89370 0 .cone false (0)) (InternalStep.mk 8906 89270 0) $
    .split (unitState 5 60 8906 91462 0 .cone false (0)) (InternalStep.mk 6792 91454 0) $
    .split (unitState 5 59 6792 93568 0 .cone false (0)) (InternalStep.mk 4779 93549 0) $
    .split (unitState 5 58 4779 95562 0 .cone false (0)) (InternalStep.mk 2871 95504 0) $
    .split (unitState 5 57 2871 97412 0 .cone false (0)) (InternalStep.mk 1083 97244 0) $
    .terminal (unitState 5 56 1083 99032 0 .cone false (0)) (.paired 96444 0 2588)
  right :=
    .split (unitState 85 4 5249 97435 161 .tangent true (0)) (InternalStep.mk 0 21702 0) $
    .split (unitState 85 3 0 26951 161 .cone true (0)) (InternalStep.mk 0 1247 0) $
    .terminal (unitState 85 2 0 1247 0 .cone true (0)) .square

def root_85_103168 : RootRecord where
  key := ⟨5, 85, 103168⟩
  split := ⟨false, 97436, 5732, unitBlocks 166, (300), 0⟩
  left :=
    .split (unitState 5 84 97436 5234 166 .enhanced false (300)) (InternalStep.mk 91917 5153 0) $
    .split (unitState 5 83 91917 10672 166 .cone false (0)) (InternalStep.mk 86735 10502 0) $
    .split (unitState 5 82 86735 15684 0 .cone false (0)) (InternalStep.mk 81590 15596 0) $
    .split (unitState 5 81 81590 20741 0 .cone false (0)) (InternalStep.mk 76626 20647 0) $
    .split (unitState 5 80 76626 25611 0 .cone false (0)) (InternalStep.mk 71816 25601 0) $
    .split (unitState 5 79 71816 30411 0 .cone false (0)) (InternalStep.mk 67229 30196 0) $
    .split (unitState 5 78 67229 34783 0 .cone false (0)) (InternalStep.mk 62790 34643 0) $
    .split (unitState 5 77 62790 39082 0 .cone false (0)) (InternalStep.mk 58520 38918 0) $
    .split (unitState 5 76 58520 43188 0 .cone false (0)) (InternalStep.mk 54378 43146 0) $
    .split (unitState 5 75 54378 47288 0 .cone false (0)) (InternalStep.mk 50415 47151 0) $
    .split (unitState 5 74 50415 51114 0 .cone false (0)) (InternalStep.mk 46583 51056 0) $
    .split (unitState 5 73 46583 54888 0 .cone false (0)) (InternalStep.mk 42924 54728 0) $
    .split (unitState 5 72 42924 58387 0 .cone false (0)) (InternalStep.mk 39384 58323 0) $
    .split (unitState 5 71 39384 61863 0 .cone false (0)) (InternalStep.mk 35997 61746 0) $
    .split (unitState 5 70 35997 65133 0 .cone false (0)) (InternalStep.mk 32739 65043 0) $
    .split (unitState 5 69 32739 68301 0 .cone false (0)) (InternalStep.mk 29601 68259 0) $
    .split (unitState 5 68 29601 71397 0 .cone false (0)) (InternalStep.mk 26588 71369 0) $
    .split (unitState 5 67 26588 74382 0 .cone false (0)) (InternalStep.mk 23718 74283 0) $
    .split (unitState 5 66 23718 77153 0 .cone false (0)) (InternalStep.mk 20955 77111 0) $
    .split (unitState 5 65 20955 79874 0 .cone false (0)) (InternalStep.mk 18343 79702 0) $
    .split (unitState 5 64 18343 82314 0 .cone false (0)) (InternalStep.mk 15808 82290 0) $
    .split (unitState 5 63 15808 84825 0 .cone false (0)) (InternalStep.mk 13419 84664 0) $
    .split (unitState 5 62 13419 87053 0 .cone false (0)) (InternalStep.mk 11098 87049 0) $
    .split (unitState 5 61 11098 89370 0 .cone false (0)) (InternalStep.mk 8906 89270 0) $
    .split (unitState 5 60 8906 91462 0 .cone false (0)) (InternalStep.mk 6792 91454 0) $
    .split (unitState 5 59 6792 93568 0 .cone false (0)) (InternalStep.mk 4779 93549 0) $
    .split (unitState 5 58 4779 95562 0 .cone false (0)) (InternalStep.mk 2871 95504 0) $
    .split (unitState 5 57 2871 97412 0 .cone false (0)) (InternalStep.mk 1083 97244 0) $
    .terminal (unitState 5 56 1083 99032 0 .cone false (0)) (.paired 96444 0 2588)
  right :=
    .split (unitState 85 4 5234 97436 166 .tangent true (0)) (InternalStep.mk 0 21702 0) $
    .split (unitState 85 3 0 26936 166 .cone true (0)) (InternalStep.mk 0 1247 0) $
    .terminal (unitState 85 2 0 1247 0 .cone true (0)) .square

def root_86_107898 : RootRecord where
  key := ⟨5, 86, 107898⟩
  split := ⟨false, 101969, 5929, unitBlocks 160, (-420), 0⟩
  left :=
    .split (unitState 5 85 101969 5449 160 .enhanced false (-420)) (InternalStep.mk 96322 5121 0) $
    .split (unitState 5 84 96322 10768 160 .cone false (0)) (InternalStep.mk 90909 10749 0) $
    .split (unitState 5 83 90909 16162 0 .cone false (0)) (InternalStep.mk 85573 16102 0) $
    .split (unitState 5 82 85573 21438 0 .cone false (0)) (InternalStep.mk 80442 21294 0) $
    .split (unitState 5 81 80442 26425 0 .cone false (0)) (InternalStep.mk 75492 26275 0) $
    .split (unitState 5 80 75492 31225 0 .cone false (0)) (InternalStep.mk 70696 31159 0) $
    .split (unitState 5 79 70696 35955 0 .cone false (0)) (InternalStep.mk 66123 35684 0) $
    .split (unitState 5 78 66123 40257 0 .cone false (0)) (InternalStep.mk 61659 40215 0) $
    .split (unitState 5 77 61659 44679 0 .cone false (0)) (InternalStep.mk 57365 44609 0) $
    .split (unitState 5 76 57365 48903 0 .cone false (0)) (InternalStep.mk 53219 48876 0) $
    .split (unitState 5 75 53219 53022 0 .cone false (0)) (InternalStep.mk 49290 52750 0) $
    .split (unitState 5 74 49290 56679 0 .cone false (0)) (InternalStep.mk 45473 56561 0) $
    .split (unitState 5 73 45473 60378 0 .cone false (0)) (InternalStep.mk 41829 60158 0) $
    .split (unitState 5 72 41829 63802 0 .cone false (0)) (InternalStep.mk 38286 63749 0) $
    .split (unitState 5 71 38286 67292 0 .cone false (0)) (InternalStep.mk 34932 67044 0) $
    .split (unitState 5 70 34932 70398 0 .cone false (0)) (InternalStep.mk 31654 70386 0) $
    .split (unitState 5 69 31654 73664 0 .cone false (0)) (InternalStep.mk 28566 73424 0) $
    .split (unitState 5 68 28566 76512 0 .cone false (0)) (InternalStep.mk 25551 76491 0) $
    .split (unitState 5 67 25551 79506 0 .cone false (0)) (InternalStep.mk 22713 79280 0) $
    .split (unitState 5 66 22713 82118 0 .cone false (0)) (InternalStep.mk 19965 82016 0) $
    .split (unitState 5 65 19965 84764 0 .cone false (0)) (InternalStep.mk 17368 84532 0) $
    .split (unitState 5 64 17368 87129 0 .cone false (0)) (InternalStep.mk 14832 87108 0) $
    .split (unitState 5 63 14832 89644 0 .cone false (0)) (InternalStep.mk 12411 89608 0) $
    .split (unitState 5 62 12411 92029 0 .cone false (0)) (InternalStep.mk 10106 91961 0) $
    .split (unitState 5 61 10106 94266 0 .cone false (0)) (InternalStep.mk 7930 94102 0) $
    .split (unitState 5 60 7930 96278 0 .cone false (0)) (InternalStep.mk 5817 96265 0) $
    .split (unitState 5 59 5817 98378 0 .cone false (0)) (InternalStep.mk 3835 98236 0) $
    .split (unitState 5 58 3835 100218 0 .cone false (0)) (InternalStep.mk 1914 100210 0) $
    .split (unitState 5 57 1914 102131 0 .cone false (0)) (InternalStep.mk 114 102009 0) $
    .terminal (unitState 5 56 114 103809 0 .cone false (0)) (.paired 97413 0 6396)
  right :=
    .split (unitState 86 4 5449 101969 160 .tangent true (0)) (InternalStep.mk 0 22462 0) $
    .split (unitState 86 3 0 27911 160 .cone true (0)) (InternalStep.mk 0 1276 0) $
    .terminal (unitState 86 2 0 1276 0 .cone true (0)) .square

def root_86_107899 : RootRecord where
  key := ⟨5, 86, 107899⟩
  split := ⟨false, 101970, 5929, unitBlocks 165, (11), 0⟩
  left :=
    .split (unitState 5 85 101970 5434 165 .enhanced false (11)) (InternalStep.mk 96322 5105 0) $
    .split (unitState 5 84 96322 10753 165 .cone false (0)) (InternalStep.mk 90909 10749 0) $
    .split (unitState 5 83 90909 16162 0 .cone false (0)) (InternalStep.mk 85573 16102 0) $
    .split (unitState 5 82 85573 21438 0 .cone false (0)) (InternalStep.mk 80442 21294 0) $
    .split (unitState 5 81 80442 26425 0 .cone false (0)) (InternalStep.mk 75492 26275 0) $
    .split (unitState 5 80 75492 31225 0 .cone false (0)) (InternalStep.mk 70696 31159 0) $
    .split (unitState 5 79 70696 35955 0 .cone false (0)) (InternalStep.mk 66123 35684 0) $
    .split (unitState 5 78 66123 40257 0 .cone false (0)) (InternalStep.mk 61659 40215 0) $
    .split (unitState 5 77 61659 44679 0 .cone false (0)) (InternalStep.mk 57365 44609 0) $
    .split (unitState 5 76 57365 48903 0 .cone false (0)) (InternalStep.mk 53219 48876 0) $
    .split (unitState 5 75 53219 53022 0 .cone false (0)) (InternalStep.mk 49290 52750 0) $
    .split (unitState 5 74 49290 56679 0 .cone false (0)) (InternalStep.mk 45473 56561 0) $
    .split (unitState 5 73 45473 60378 0 .cone false (0)) (InternalStep.mk 41829 60158 0) $
    .split (unitState 5 72 41829 63802 0 .cone false (0)) (InternalStep.mk 38286 63749 0) $
    .split (unitState 5 71 38286 67292 0 .cone false (0)) (InternalStep.mk 34932 67044 0) $
    .split (unitState 5 70 34932 70398 0 .cone false (0)) (InternalStep.mk 31654 70386 0) $
    .split (unitState 5 69 31654 73664 0 .cone false (0)) (InternalStep.mk 28566 73424 0) $
    .split (unitState 5 68 28566 76512 0 .cone false (0)) (InternalStep.mk 25551 76491 0) $
    .split (unitState 5 67 25551 79506 0 .cone false (0)) (InternalStep.mk 22713 79280 0) $
    .split (unitState 5 66 22713 82118 0 .cone false (0)) (InternalStep.mk 19965 82016 0) $
    .split (unitState 5 65 19965 84764 0 .cone false (0)) (InternalStep.mk 17368 84532 0) $
    .split (unitState 5 64 17368 87129 0 .cone false (0)) (InternalStep.mk 14832 87108 0) $
    .split (unitState 5 63 14832 89644 0 .cone false (0)) (InternalStep.mk 12411 89608 0) $
    .split (unitState 5 62 12411 92029 0 .cone false (0)) (InternalStep.mk 10106 91961 0) $
    .split (unitState 5 61 10106 94266 0 .cone false (0)) (InternalStep.mk 7930 94102 0) $
    .split (unitState 5 60 7930 96278 0 .cone false (0)) (InternalStep.mk 5817 96265 0) $
    .split (unitState 5 59 5817 98378 0 .cone false (0)) (InternalStep.mk 3835 98236 0) $
    .split (unitState 5 58 3835 100218 0 .cone false (0)) (InternalStep.mk 1914 100210 0) $
    .split (unitState 5 57 1914 102131 0 .cone false (0)) (InternalStep.mk 114 102009 0) $
    .terminal (unitState 5 56 114 103809 0 .cone false (0)) (.paired 97413 0 6396)
  right :=
    .split (unitState 86 4 5434 101970 165 .tangent true (0)) (InternalStep.mk 0 22462 0) $
    .split (unitState 86 3 0 27896 165 .cone true (0)) (InternalStep.mk 0 1276 0) $
    .terminal (unitState 86 2 0 1276 0 .cone true (0)) .square

def records02 : List RootRecord := [root_83_94172, root_83_94173, root_84_98592, root_84_98593, root_85_103167, root_85_103168, root_86_107898, root_86_107899]

set_option maxHeartbeats 6000000 in
private theorem records02_checked_impl : records02.all RootRecord.degreeFiveChecked = true := by decide +kernel

theorem records02_checked : records02.all RootRecord.degreeFiveChecked = true := records02_checked_impl

end
end BDD.GeneralDegree.DegreeFive.Bridge
