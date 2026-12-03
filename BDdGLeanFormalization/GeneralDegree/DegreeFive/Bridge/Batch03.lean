module

public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Support

import all Mathlib.Data.List.Sort

namespace BDD.GeneralDegree.DegreeFive.Bridge

@[expose] public section
open UnitTransfer

set_option maxRecDepth 8192

def root_87_112791 : RootRecord where
  key := ⟨5, 87, 112791⟩
  split := ⟨false, 106661, 6130, unitBlocks 5, (-252), 0⟩
  left :=
    .split (unitState 5 86 106661 6115 5 .enhanced false (-252)) (InternalStep.mk 100749 6052 0) $
    .split (unitState 5 85 100749 11964 5 .cone false (0)) (InternalStep.mk 95047 11861 0) $
    .split (unitState 5 84 95047 17563 0 .cone false (0)) (InternalStep.mk 89523 17502 0) $
    .split (unitState 5 83 89523 23026 0 .cone false (0)) (InternalStep.mk 84245 22736 0) $
    .split (unitState 5 82 84245 28014 0 .cone false (0)) (InternalStep.mk 79089 27968 0) $
    .split (unitState 5 81 79089 33124 0 .cone false (0)) (InternalStep.mk 74115 33068 0) $
    .split (unitState 5 80 74115 38042 0 .cone false (0)) (InternalStep.mk 69316 37987 0) $
    .split (unitState 5 79 69316 42786 0 .cone false (0)) (InternalStep.mk 64701 42680 0) $
    .split (unitState 5 78 64701 47295 0 .cone false (0)) (InternalStep.mk 60255 47181 0) $
    .split (unitState 5 77 60255 51627 0 .cone false (0)) (InternalStep.mk 55979 51485 0) $
    .split (unitState 5 76 55979 55761 0 .cone false (0)) (InternalStep.mk 51832 55737 0) $
    .split (unitState 5 75 51832 59884 0 .cone false (0)) (InternalStep.mk 47865 59761 0) $
    .split (unitState 5 74 47865 63728 0 .cone false (0)) (InternalStep.mk 44030 63680 0) $
    .split (unitState 5 73 44030 67515 0 .cone false (0)) (InternalStep.mk 40369 67361 0) $
    .split (unitState 5 72 40369 71022 0 .cone false (0)) (InternalStep.mk 36828 70960 0) $
    .split (unitState 5 71 36828 74501 0 .cone false (0)) (InternalStep.mk 33441 74382 0) $
    .split (unitState 5 70 33441 77769 0 .cone false (0)) (InternalStep.mk 30184 77673 0) $
    .split (unitState 5 69 30184 80930 0 .cone false (0)) (InternalStep.mk 27048 80878 0) $
    .split (unitState 5 68 27048 84014 0 .cone false (0)) (InternalStep.mk 24038 83972 0) $
    .split (unitState 5 67 24038 86982 0 .cone false (0)) (InternalStep.mk 21172 86865 0) $
    .split (unitState 5 66 21172 89731 0 .cone false (0)) (InternalStep.mk 18414 89667 0) $
    .split (unitState 5 65 18414 92425 0 .cone false (0)) (InternalStep.mk 15808 92227 0) $
    .split (unitState 5 64 15808 94833 0 .cone false (0)) (InternalStep.mk 13280 94779 0) $
    .split (unitState 5 63 13280 97307 0 .cone false (0)) (InternalStep.mk 10899 97112 0) $
    .split (unitState 5 62 10899 99493 0 .cone false (0)) (InternalStep.mk 8587 99451 0) $
    .split (unitState 5 61 8587 101763 0 .cone false (0)) (InternalStep.mk 6405 101621 0) $
    .split (unitState 5 60 6405 103803 0 .cone false (0)) (InternalStep.mk 4302 103749 0) $
    .split (unitState 5 59 4302 105852 0 .cone false (0)) (InternalStep.mk 2301 105783 0) $
    .split (unitState 5 58 2301 107784 0 .cone false (0)) (InternalStep.mk 406 107672 0) $
    .terminal (unitState 5 57 406 109567 0 .cone false (0)) (.paired 103965 0 5602)
  right :=
    .split (unitState 87 4 6115 106661 5 .tangent true (0)) (InternalStep.mk 2 23111 0) $
    .split (unitState 87 3 2 29224 5 .cone true (0)) (InternalStep.mk 1 1246 0) $
    .terminal (unitState 87 2 1 1247 0 .cone true (0)) .square

def root_87_112792 : RootRecord where
  key := ⟨5, 87, 112792⟩
  split := ⟨false, 106662, 6130, unitBlocks 10, (184), 0⟩
  left :=
    .split (unitState 5 86 106662 6100 10 .enhanced false (184)) (InternalStep.mk 100749 6036 0) $
    .split (unitState 5 85 100749 11949 10 .cone false (0)) (InternalStep.mk 95047 11861 0) $
    .split (unitState 5 84 95047 17563 0 .cone false (0)) (InternalStep.mk 89523 17502 0) $
    .split (unitState 5 83 89523 23026 0 .cone false (0)) (InternalStep.mk 84245 22736 0) $
    .split (unitState 5 82 84245 28014 0 .cone false (0)) (InternalStep.mk 79089 27968 0) $
    .split (unitState 5 81 79089 33124 0 .cone false (0)) (InternalStep.mk 74115 33068 0) $
    .split (unitState 5 80 74115 38042 0 .cone false (0)) (InternalStep.mk 69316 37987 0) $
    .split (unitState 5 79 69316 42786 0 .cone false (0)) (InternalStep.mk 64701 42680 0) $
    .split (unitState 5 78 64701 47295 0 .cone false (0)) (InternalStep.mk 60255 47181 0) $
    .split (unitState 5 77 60255 51627 0 .cone false (0)) (InternalStep.mk 55979 51485 0) $
    .split (unitState 5 76 55979 55761 0 .cone false (0)) (InternalStep.mk 51832 55737 0) $
    .split (unitState 5 75 51832 59884 0 .cone false (0)) (InternalStep.mk 47865 59761 0) $
    .split (unitState 5 74 47865 63728 0 .cone false (0)) (InternalStep.mk 44030 63680 0) $
    .split (unitState 5 73 44030 67515 0 .cone false (0)) (InternalStep.mk 40369 67361 0) $
    .split (unitState 5 72 40369 71022 0 .cone false (0)) (InternalStep.mk 36828 70960 0) $
    .split (unitState 5 71 36828 74501 0 .cone false (0)) (InternalStep.mk 33441 74382 0) $
    .split (unitState 5 70 33441 77769 0 .cone false (0)) (InternalStep.mk 30184 77673 0) $
    .split (unitState 5 69 30184 80930 0 .cone false (0)) (InternalStep.mk 27048 80878 0) $
    .split (unitState 5 68 27048 84014 0 .cone false (0)) (InternalStep.mk 24038 83972 0) $
    .split (unitState 5 67 24038 86982 0 .cone false (0)) (InternalStep.mk 21172 86865 0) $
    .split (unitState 5 66 21172 89731 0 .cone false (0)) (InternalStep.mk 18414 89667 0) $
    .split (unitState 5 65 18414 92425 0 .cone false (0)) (InternalStep.mk 15808 92227 0) $
    .split (unitState 5 64 15808 94833 0 .cone false (0)) (InternalStep.mk 13280 94779 0) $
    .split (unitState 5 63 13280 97307 0 .cone false (0)) (InternalStep.mk 10899 97112 0) $
    .split (unitState 5 62 10899 99493 0 .cone false (0)) (InternalStep.mk 8587 99451 0) $
    .split (unitState 5 61 8587 101763 0 .cone false (0)) (InternalStep.mk 6405 101621 0) $
    .split (unitState 5 60 6405 103803 0 .cone false (0)) (InternalStep.mk 4302 103749 0) $
    .split (unitState 5 59 4302 105852 0 .cone false (0)) (InternalStep.mk 2301 105783 0) $
    .split (unitState 5 58 2301 107784 0 .cone false (0)) (InternalStep.mk 406 107672 0) $
    .terminal (unitState 5 57 406 109567 0 .cone false (0)) (.paired 103965 0 5602)
  right :=
    .split (unitState 87 4 6100 106662 10 .tangent true (0)) (InternalStep.mk 2 23111 0) $
    .split (unitState 87 3 2 29209 10 .cone true (0)) (InternalStep.mk 1 1246 0) $
    .terminal (unitState 87 2 1 1247 0 .cone true (0)) .square

def root_88_117848 : RootRecord where
  key := ⟨5, 88, 117848⟩
  split := ⟨false, 111512, 6336, unitBlocks 13, (-315), 0⟩
  left :=
    .split (unitState 5 87 111512 6297 13 .enhanced false (-315)) (InternalStep.mk 105444 6055 0) $
    .split (unitState 5 86 105444 12123 13 .cone false (0)) (InternalStep.mk 99545 12044 0) $
    .split (unitState 5 85 99545 17943 0 .cone false (0)) (InternalStep.mk 93857 17769 0) $
    .split (unitState 5 84 93857 23457 0 .cone false (0)) (InternalStep.mk 88326 23423 0) $
    .split (unitState 5 83 88326 28954 0 .cone false (0)) (InternalStep.mk 83000 28853 0) $
    .split (unitState 5 82 83000 34179 0 .cone false (0)) (InternalStep.mk 77859 34073 0) $
    .split (unitState 5 81 77859 39214 0 .cone false (0)) (InternalStep.mk 72900 39098 0) $
    .split (unitState 5 80 72900 44057 0 .cone false (0)) (InternalStep.mk 68096 44021 0) $
    .split (unitState 5 79 68096 48825 0 .cone false (0)) (InternalStep.mk 63516 48580 0) $
    .split (unitState 5 78 63516 53160 0 .cone false (0)) (InternalStep.mk 59046 53140 0) $
    .split (unitState 5 77 59046 57610 0 .cone false (0)) (InternalStep.mk 54747 57558 0) $
    .split (unitState 5 76 54747 61857 0 .cone false (0)) (InternalStep.mk 50597 61844 0) $
    .split (unitState 5 75 50597 65994 0 .cone false (0)) (InternalStep.mk 46665 65732 0) $
    .split (unitState 5 74 46665 69664 0 .cone false (0)) (InternalStep.mk 42846 69552 0) $
    .split (unitState 5 73 42846 73371 0 .cone false (0)) (InternalStep.mk 39201 73153 0) $
    .split (unitState 5 72 39201 76798 0 .cone false (0)) (InternalStep.mk 35658 76743 0) $
    .split (unitState 5 71 35658 80286 0 .cone false (0)) (InternalStep.mk 32305 80032 0) $
    .split (unitState 5 70 32305 83385 0 .cone false (0)) (InternalStep.mk 29029 83363 0) $
    .split (unitState 5 69 29029 86639 0 .cone false (0)) (InternalStep.mk 25944 86385 0) $
    .split (unitState 5 68 25944 89470 0 .cone false (0)) (InternalStep.mk 22933 89431 0) $
    .split (unitState 5 67 22933 92442 0 .cone false (0)) (InternalStep.mk 20100 92194 0) $
    .split (unitState 5 66 20100 95027 0 .cone false (0)) (InternalStep.mk 17358 94899 0) $
    .split (unitState 5 65 17358 97641 0 .cone false (0)) (InternalStep.mk 14703 97635 0) $
    .split (unitState 5 64 14703 100290 0 .cone false (0)) (InternalStep.mk 12176 100231 0) $
    .split (unitState 5 63 12176 102758 0 .cone false (0)) (InternalStep.mk 9765 102680 0) $
    .split (unitState 5 62 9765 105091 0 .cone false (0)) (InternalStep.mk 7471 104977 0) $
    .split (unitState 5 61 7471 107271 0 .cone false (0)) (InternalStep.mk 5307 107057 0) $
    .split (unitState 5 60 5307 109221 0 .cone false (0)) (InternalStep.mk 3192 109213 0) $
    .split (unitState 5 59 3192 111328 0 .cone false (0)) (InternalStep.mk 1180 111301 0) $
    .terminal (unitState 5 58 1180 113313 0 .cone false (0)) (.paired 110389 0 2924)
  right :=
    .split (unitState 88 4 6297 111512 13 .tangent true (0)) (InternalStep.mk 1 23970 0) $
    .split (unitState 88 3 1 30266 13 .cone true (0)) (InternalStep.mk 0 1334 0) $
    .terminal (unitState 88 2 0 1335 0 .cone true (0)) .square

def root_88_117849 : RootRecord where
  key := ⟨5, 88, 117849⟩
  split := ⟨false, 111513, 6336, unitBlocks 18, (126), 0⟩
  left :=
    .split (unitState 5 87 111513 6282 18 .enhanced false (126)) (InternalStep.mk 105444 6039 0) $
    .split (unitState 5 86 105444 12108 18 .cone false (0)) (InternalStep.mk 99545 12044 0) $
    .split (unitState 5 85 99545 17943 0 .cone false (0)) (InternalStep.mk 93857 17769 0) $
    .split (unitState 5 84 93857 23457 0 .cone false (0)) (InternalStep.mk 88326 23423 0) $
    .split (unitState 5 83 88326 28954 0 .cone false (0)) (InternalStep.mk 83000 28853 0) $
    .split (unitState 5 82 83000 34179 0 .cone false (0)) (InternalStep.mk 77859 34073 0) $
    .split (unitState 5 81 77859 39214 0 .cone false (0)) (InternalStep.mk 72900 39098 0) $
    .split (unitState 5 80 72900 44057 0 .cone false (0)) (InternalStep.mk 68096 44021 0) $
    .split (unitState 5 79 68096 48825 0 .cone false (0)) (InternalStep.mk 63516 48580 0) $
    .split (unitState 5 78 63516 53160 0 .cone false (0)) (InternalStep.mk 59046 53140 0) $
    .split (unitState 5 77 59046 57610 0 .cone false (0)) (InternalStep.mk 54747 57558 0) $
    .split (unitState 5 76 54747 61857 0 .cone false (0)) (InternalStep.mk 50597 61844 0) $
    .split (unitState 5 75 50597 65994 0 .cone false (0)) (InternalStep.mk 46665 65732 0) $
    .split (unitState 5 74 46665 69664 0 .cone false (0)) (InternalStep.mk 42846 69552 0) $
    .split (unitState 5 73 42846 73371 0 .cone false (0)) (InternalStep.mk 39201 73153 0) $
    .split (unitState 5 72 39201 76798 0 .cone false (0)) (InternalStep.mk 35658 76743 0) $
    .split (unitState 5 71 35658 80286 0 .cone false (0)) (InternalStep.mk 32305 80032 0) $
    .split (unitState 5 70 32305 83385 0 .cone false (0)) (InternalStep.mk 29029 83363 0) $
    .split (unitState 5 69 29029 86639 0 .cone false (0)) (InternalStep.mk 25944 86385 0) $
    .split (unitState 5 68 25944 89470 0 .cone false (0)) (InternalStep.mk 22933 89431 0) $
    .split (unitState 5 67 22933 92442 0 .cone false (0)) (InternalStep.mk 20100 92194 0) $
    .split (unitState 5 66 20100 95027 0 .cone false (0)) (InternalStep.mk 17358 94899 0) $
    .split (unitState 5 65 17358 97641 0 .cone false (0)) (InternalStep.mk 14703 97635 0) $
    .split (unitState 5 64 14703 100290 0 .cone false (0)) (InternalStep.mk 12176 100231 0) $
    .split (unitState 5 63 12176 102758 0 .cone false (0)) (InternalStep.mk 9765 102680 0) $
    .split (unitState 5 62 9765 105091 0 .cone false (0)) (InternalStep.mk 7471 104977 0) $
    .split (unitState 5 61 7471 107271 0 .cone false (0)) (InternalStep.mk 5307 107057 0) $
    .split (unitState 5 60 5307 109221 0 .cone false (0)) (InternalStep.mk 3192 109213 0) $
    .split (unitState 5 59 3192 111328 0 .cone false (0)) (InternalStep.mk 1180 111301 0) $
    .terminal (unitState 5 58 1180 113313 0 .cone false (0)) (.paired 110389 0 2924)
  right :=
    .split (unitState 88 4 6282 111513 18 .tangent true (0)) (InternalStep.mk 1 23970 0) $
    .split (unitState 88 3 1 30251 18 .cone true (0)) (InternalStep.mk 0 1334 0) $
    .terminal (unitState 88 2 0 1335 0 .cone true (0)) .square

def root_89_123074 : RootRecord where
  key := ⟨5, 89, 123074⟩
  split := ⟨false, 116527, 6547, unitBlocks 179, (-14), 0⟩
  left :=
    .split (unitState 5 88 116527 6010 179 .enhanced false (-14)) (InternalStep.mk 110198 5984 0) $
    .split (unitState 5 87 110198 12313 179 .cone false (0)) (InternalStep.mk 104226 12224 0) $
    .split (unitState 5 86 104226 18196 0 .cone false (0)) (InternalStep.mk 98298 18192 0) $
    .split (unitState 5 85 98298 24120 0 .cone false (0)) (InternalStep.mk 92582 24056 0) $
    .split (unitState 5 84 92582 29772 0 .cone false (0)) (InternalStep.mk 87045 29761 0) $
    .split (unitState 5 83 87045 35298 0 .cone false (0)) (InternalStep.mk 81755 35054 0) $
    .split (unitState 5 82 81755 40344 0 .cone false (0)) (InternalStep.mk 76588 40340 0) $
    .split (unitState 5 81 76588 45507 0 .cone false (0)) (InternalStep.mk 71604 45489 0) $
    .split (unitState 5 80 71604 50473 0 .cone false (0)) (InternalStep.mk 66796 50452 0) $
    .split (unitState 5 79 66796 55260 0 .cone false (0)) (InternalStep.mk 62173 55184 0) $
    .split (unitState 5 78 62173 59807 0 .cone false (0)) (InternalStep.mk 57720 59719 0) $
    .split (unitState 5 77 57720 64172 0 .cone false (0)) (InternalStep.mk 53438 64052 0) $
    .split (unitState 5 76 53438 68334 0 .cone false (0)) (InternalStep.mk 49286 68328 0) $
    .split (unitState 5 75 49286 72480 0 .cone false (0)) (InternalStep.mk 45315 72371 0) $
    .split (unitState 5 74 45315 76342 0 .cone false (0)) (InternalStep.mk 41477 76304 0) $
    .split (unitState 5 73 41477 80142 0 .cone false (0)) (InternalStep.mk 37814 79994 0) $
    .split (unitState 5 72 37814 83657 0 .cone false (0)) (InternalStep.mk 34272 83597 0) $
    .split (unitState 5 71 34272 87139 0 .cone false (0)) (InternalStep.mk 30885 87018 0) $
    .split (unitState 5 70 30885 90405 0 .cone false (0)) (InternalStep.mk 27629 90303 0) $
    .split (unitState 5 69 27629 93559 0 .cone false (0)) (InternalStep.mk 24495 93497 0) $
    .split (unitState 5 68 24495 96631 0 .cone false (0)) (InternalStep.mk 21488 96575 0) $
    .split (unitState 5 67 21488 99582 0 .cone false (0)) (InternalStep.mk 18626 99447 0) $
    .split (unitState 5 66 18626 102309 0 .cone false (0)) (InternalStep.mk 15873 102223 0) $
    .split (unitState 5 65 15873 104976 0 .cone false (0)) (InternalStep.mk 13273 104752 0) $
    .split (unitState 5 64 13273 107352 0 .cone false (0)) (InternalStep.mk 10736 107331 0) $
    .split (unitState 5 63 10736 109868 0 .cone false (0)) (InternalStep.mk 8316 109824 0) $
    .split (unitState 5 62 8316 112244 0 .cone false (0)) (InternalStep.mk 6014 112160 0) $
    .split (unitState 5 61 6014 114462 0 .cone false (0)) (InternalStep.mk 3843 114274 0) $
    .split (unitState 5 60 3843 116445 0 .cone false (0)) (InternalStep.mk 1737 116400 0) $
    .terminal (unitState 5 59 1737 118506 0 .cone false (0)) (.paired 117396 0 1110)
  right :=
    .split (unitState 89 4 6010 116527 179 .tangent true (0)) (InternalStep.mk 0 24848 0) $
    .split (unitState 89 3 0 30858 179 .cone true (0)) (InternalStep.mk 0 1365 0) $
    .terminal (unitState 89 2 0 1365 0 .cone true (0)) .square

def root_89_123075 : RootRecord where
  key := ⟨5, 89, 123075⟩
  split := ⟨false, 116528, 6547, unitBlocks 184, (432), 0⟩
  left :=
    .split (unitState 5 88 116528 5995 184 .enhanced false (432)) (InternalStep.mk 110198 5968 0) $
    .split (unitState 5 87 110198 12298 184 .cone false (0)) (InternalStep.mk 104226 12224 0) $
    .split (unitState 5 86 104226 18196 0 .cone false (0)) (InternalStep.mk 98298 18192 0) $
    .split (unitState 5 85 98298 24120 0 .cone false (0)) (InternalStep.mk 92582 24056 0) $
    .split (unitState 5 84 92582 29772 0 .cone false (0)) (InternalStep.mk 87045 29761 0) $
    .split (unitState 5 83 87045 35298 0 .cone false (0)) (InternalStep.mk 81755 35054 0) $
    .split (unitState 5 82 81755 40344 0 .cone false (0)) (InternalStep.mk 76588 40340 0) $
    .split (unitState 5 81 76588 45507 0 .cone false (0)) (InternalStep.mk 71604 45489 0) $
    .split (unitState 5 80 71604 50473 0 .cone false (0)) (InternalStep.mk 66796 50452 0) $
    .split (unitState 5 79 66796 55260 0 .cone false (0)) (InternalStep.mk 62173 55184 0) $
    .split (unitState 5 78 62173 59807 0 .cone false (0)) (InternalStep.mk 57720 59719 0) $
    .split (unitState 5 77 57720 64172 0 .cone false (0)) (InternalStep.mk 53438 64052 0) $
    .split (unitState 5 76 53438 68334 0 .cone false (0)) (InternalStep.mk 49286 68328 0) $
    .split (unitState 5 75 49286 72480 0 .cone false (0)) (InternalStep.mk 45315 72371 0) $
    .split (unitState 5 74 45315 76342 0 .cone false (0)) (InternalStep.mk 41477 76304 0) $
    .split (unitState 5 73 41477 80142 0 .cone false (0)) (InternalStep.mk 37814 79994 0) $
    .split (unitState 5 72 37814 83657 0 .cone false (0)) (InternalStep.mk 34272 83597 0) $
    .split (unitState 5 71 34272 87139 0 .cone false (0)) (InternalStep.mk 30885 87018 0) $
    .split (unitState 5 70 30885 90405 0 .cone false (0)) (InternalStep.mk 27629 90303 0) $
    .split (unitState 5 69 27629 93559 0 .cone false (0)) (InternalStep.mk 24495 93497 0) $
    .split (unitState 5 68 24495 96631 0 .cone false (0)) (InternalStep.mk 21488 96575 0) $
    .split (unitState 5 67 21488 99582 0 .cone false (0)) (InternalStep.mk 18626 99447 0) $
    .split (unitState 5 66 18626 102309 0 .cone false (0)) (InternalStep.mk 15873 102223 0) $
    .split (unitState 5 65 15873 104976 0 .cone false (0)) (InternalStep.mk 13273 104752 0) $
    .split (unitState 5 64 13273 107352 0 .cone false (0)) (InternalStep.mk 10736 107331 0) $
    .split (unitState 5 63 10736 109868 0 .cone false (0)) (InternalStep.mk 8316 109824 0) $
    .split (unitState 5 62 8316 112244 0 .cone false (0)) (InternalStep.mk 6014 112160 0) $
    .split (unitState 5 61 6014 114462 0 .cone false (0)) (InternalStep.mk 3843 114274 0) $
    .split (unitState 5 60 3843 116445 0 .cone false (0)) (InternalStep.mk 1737 116400 0) $
    .terminal (unitState 5 59 1737 118506 0 .cone false (0)) (.paired 117396 0 1110)
  right :=
    .split (unitState 89 4 5995 116528 184 .tangent true (0)) (InternalStep.mk 0 24848 0) $
    .split (unitState 89 3 0 30843 184 .cone true (0)) (InternalStep.mk 0 1365 0) $
    .terminal (unitState 89 2 0 1365 0 .cone true (0)) .square

def root_90_128471 : RootRecord where
  key := ⟨5, 90, 128471⟩
  split := ⟨false, 121709, 6762, unitBlocks 126, (-98), 0⟩
  left :=
    .split (unitState 5 89 121709 6384 126 .enhanced false (-98)) (InternalStep.mk 115166 6372 0) $
    .split (unitState 5 88 115166 12915 126 .cone false (0)) (InternalStep.mk 108944 12841 0) $
    .split (unitState 5 87 108944 19063 0 .cone false (0)) (InternalStep.mk 102834 18982 0) $
    .split (unitState 5 86 102834 25092 0 .cone false (0)) (InternalStep.mk 96922 25024 0) $
    .split (unitState 5 85 96922 30936 0 .cone false (0)) (InternalStep.mk 91222 30808 0) $
    .split (unitState 5 84 91222 36508 0 .cone false (0)) (InternalStep.mk 85701 36433 0) $
    .split (unitState 5 83 85701 41954 0 .cone false (0)) (InternalStep.mk 80427 41646 0) $
    .split (unitState 5 82 80427 46920 0 .cone false (0)) (InternalStep.mk 75276 46852 0) $
    .split (unitState 5 81 75276 52003 0 .cone false (0)) (InternalStep.mk 70308 51921 0) $
    .split (unitState 5 80 70308 56889 0 .cone false (0)) (InternalStep.mk 65496 56883 0) $
    .split (unitState 5 79 65496 61695 0 .cone false (0)) (InternalStep.mk 60909 61476 0) $
    .split (unitState 5 78 60909 66063 0 .cone false (0)) (InternalStep.mk 56472 65911 0) $
    .split (unitState 5 77 56472 70348 0 .cone false (0)) (InternalStep.mk 52206 70164 0) $
    .split (unitState 5 76 52206 74430 0 .cone false (0)) (InternalStep.mk 48070 74360 0) $
    .split (unitState 5 75 48070 78496 0 .cone false (0)) (InternalStep.mk 44115 78323 0) $
    .split (unitState 5 74 44115 82278 0 .cone false (0)) (InternalStep.mk 40293 82176 0) $
    .split (unitState 5 73 40293 85998 0 .cone false (0)) (InternalStep.mk 36646 85786 0) $
    .split (unitState 5 72 36646 89433 0 .cone false (0)) (InternalStep.mk 33102 89380 0) $
    .split (unitState 5 71 33102 92924 0 .cone false (0)) (InternalStep.mk 29749 92668 0) $
    .split (unitState 5 70 29749 96021 0 .cone false (0)) (InternalStep.mk 26474 95993 0) $
    .split (unitState 5 69 26474 99268 0 .cone false (0)) (InternalStep.mk 23391 99004 0) $
    .split (unitState 5 68 23391 102087 0 .cone false (0)) (InternalStep.mk 20383 102034 0) $
    .split (unitState 5 67 20383 105042 0 .cone false (0)) (InternalStep.mk 17487 105040 0) $
    .split (unitState 5 66 17487 107936 0 .cone false (0)) (InternalStep.mk 14718 107912 0) $
    .split (unitState 5 65 14718 110681 0 .cone false (0)) (InternalStep.mk 12103 110515 0) $
    .split (unitState 5 64 12103 113130 0 .cone false (0)) (InternalStep.mk 9568 113100 0) $
    .split (unitState 5 63 9568 115635 0 .cone false (0)) (InternalStep.mk 7182 115456 0) $
    .split (unitState 5 62 7182 117842 0 .cone false (0)) (InternalStep.mk 4867 117808 0) $
    .split (unitState 5 61 4867 120123 0 .cone false (0)) (InternalStep.mk 2684 119981 0) $
    .split (unitState 5 60 2684 122164 0 .cone false (0)) (InternalStep.mk 567 122161 0) $
    .terminal (unitState 5 59 567 124278 0 .cone false (0)) (.paired 118566 0 5712)
  right :=
    .split (unitState 90 4 6384 121709 126 .tangent true (0)) (InternalStep.mk 2 25546 0) $
    .split (unitState 90 3 2 31928 126 .cone true (0)) (InternalStep.mk 1 1334 0) $
    .terminal (unitState 90 2 1 1335 0 .cone true (0)) .square

def root_90_128472 : RootRecord where
  key := ⟨5, 90, 128472⟩
  split := ⟨false, 121710, 6762, unitBlocks 131, (353), 0⟩
  left :=
    .split (unitState 5 89 121710 6369 131 .enhanced false (353)) (InternalStep.mk 115166 6356 0) $
    .split (unitState 5 88 115166 12900 131 .cone false (0)) (InternalStep.mk 108944 12841 0) $
    .split (unitState 5 87 108944 19063 0 .cone false (0)) (InternalStep.mk 102834 18982 0) $
    .split (unitState 5 86 102834 25092 0 .cone false (0)) (InternalStep.mk 96922 25024 0) $
    .split (unitState 5 85 96922 30936 0 .cone false (0)) (InternalStep.mk 91222 30808 0) $
    .split (unitState 5 84 91222 36508 0 .cone false (0)) (InternalStep.mk 85701 36433 0) $
    .split (unitState 5 83 85701 41954 0 .cone false (0)) (InternalStep.mk 80427 41646 0) $
    .split (unitState 5 82 80427 46920 0 .cone false (0)) (InternalStep.mk 75276 46852 0) $
    .split (unitState 5 81 75276 52003 0 .cone false (0)) (InternalStep.mk 70308 51921 0) $
    .split (unitState 5 80 70308 56889 0 .cone false (0)) (InternalStep.mk 65496 56883 0) $
    .split (unitState 5 79 65496 61695 0 .cone false (0)) (InternalStep.mk 60909 61476 0) $
    .split (unitState 5 78 60909 66063 0 .cone false (0)) (InternalStep.mk 56472 65911 0) $
    .split (unitState 5 77 56472 70348 0 .cone false (0)) (InternalStep.mk 52206 70164 0) $
    .split (unitState 5 76 52206 74430 0 .cone false (0)) (InternalStep.mk 48070 74360 0) $
    .split (unitState 5 75 48070 78496 0 .cone false (0)) (InternalStep.mk 44115 78323 0) $
    .split (unitState 5 74 44115 82278 0 .cone false (0)) (InternalStep.mk 40293 82176 0) $
    .split (unitState 5 73 40293 85998 0 .cone false (0)) (InternalStep.mk 36646 85786 0) $
    .split (unitState 5 72 36646 89433 0 .cone false (0)) (InternalStep.mk 33102 89380 0) $
    .split (unitState 5 71 33102 92924 0 .cone false (0)) (InternalStep.mk 29749 92668 0) $
    .split (unitState 5 70 29749 96021 0 .cone false (0)) (InternalStep.mk 26474 95993 0) $
    .split (unitState 5 69 26474 99268 0 .cone false (0)) (InternalStep.mk 23391 99004 0) $
    .split (unitState 5 68 23391 102087 0 .cone false (0)) (InternalStep.mk 20383 102034 0) $
    .split (unitState 5 67 20383 105042 0 .cone false (0)) (InternalStep.mk 17487 105040 0) $
    .split (unitState 5 66 17487 107936 0 .cone false (0)) (InternalStep.mk 14718 107912 0) $
    .split (unitState 5 65 14718 110681 0 .cone false (0)) (InternalStep.mk 12103 110515 0) $
    .split (unitState 5 64 12103 113130 0 .cone false (0)) (InternalStep.mk 9568 113100 0) $
    .split (unitState 5 63 9568 115635 0 .cone false (0)) (InternalStep.mk 7182 115456 0) $
    .split (unitState 5 62 7182 117842 0 .cone false (0)) (InternalStep.mk 4867 117808 0) $
    .split (unitState 5 61 4867 120123 0 .cone false (0)) (InternalStep.mk 2684 119981 0) $
    .split (unitState 5 60 2684 122164 0 .cone false (0)) (InternalStep.mk 567 122161 0) $
    .terminal (unitState 5 59 567 124278 0 .cone false (0)) (.paired 118566 0 5712)
  right :=
    .split (unitState 90 4 6369 121710 131 .tangent true (0)) (InternalStep.mk 2 25546 0) $
    .split (unitState 90 3 2 31913 131 .cone true (0)) (InternalStep.mk 1 1334 0) $
    .terminal (unitState 90 2 1 1335 0 .cone true (0)) .square

def records03 : List RootRecord := [root_87_112791, root_87_112792, root_88_117848, root_88_117849, root_89_123074, root_89_123075, root_90_128471, root_90_128472]

set_option maxHeartbeats 6000000 in
private theorem records03_checked_impl : records03.all RootRecord.degreeFiveChecked = true := by decide +kernel

theorem records03_checked : records03.all RootRecord.degreeFiveChecked = true := records03_checked_impl

end
end BDD.GeneralDegree.DegreeFive.Bridge
