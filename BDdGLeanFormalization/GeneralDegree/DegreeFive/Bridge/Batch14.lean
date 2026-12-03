module

public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Support

import all Mathlib.Data.List.Sort

namespace BDD.GeneralDegree.DegreeFive.Bridge

@[expose] public section
open UnitTransfer

set_option maxRecDepth 8192

def root_131_548679 : RootRecord where
  key := ⟨5, 131, 548679⟩
  split := ⟨false, 528507, 20172, unitBlocks 0, (312), 0⟩
  left :=
    .split (unitState 5 130 528507 20172 0 .enhanced false (312)) (InternalStep.mk 508846 19916 0) $
    .split (unitState 5 129 508846 39577 0 .cone false (0)) (InternalStep.mk 489684 39091 0) $
    .split (unitState 5 128 489684 58253 0 .cone false (0)) (InternalStep.mk 470848 58195 0) $
    .split (unitState 5 127 470848 77031 0 .cone false (0)) (InternalStep.mk 452501 76728 0) $
    .split (unitState 5 126 452501 95075 0 .cone false (0)) (InternalStep.mk 434511 95025 0) $
    .split (unitState 5 125 434511 113015 0 .cone false (0)) (InternalStep.mk 417025 112609 0) $
    .split (unitState 5 124 417025 130095 0 .cone false (0)) (InternalStep.mk 399869 129998 0) $
    .split (unitState 5 123 399869 147154 0 .cone false (0)) (InternalStep.mk 383145 146936 0) $
    .split (unitState 5 122 383145 163660 0 .cone false (0)) (InternalStep.mk 366793 163534 0) $
    .split (unitState 5 121 366793 179886 0 .cone false (0)) (InternalStep.mk 350900 179482 0) $
    .split (unitState 5 120 350900 195375 0 .cone false (0)) (InternalStep.mk 335304 195311 0) $
    .split (unitState 5 119 335304 210907 0 .cone false (0)) (InternalStep.mk 320110 210742 0) $
    .split (unitState 5 118 320110 225936 0 .cone false (0)) (InternalStep.mk 305266 225852 0) $
    .split (unitState 5 117 305266 240696 0 .cone false (0)) (InternalStep.mk 290862 240312 0) $
    .split (unitState 5 116 290862 254716 0 .cone false (0)) (InternalStep.mk 276747 254607 0) $
    .split (unitState 5 115 276747 268722 0 .cone false (0)) (InternalStep.mk 263028 268440 0) $
    .split (unitState 5 114 263028 282159 0 .cone false (0)) (InternalStep.mk 249603 282085 0) $
    .split (unitState 5 113 249603 295510 0 .cone false (0)) (InternalStep.mk 236509 295474 0) $
    .split (unitState 5 112 236509 308568 0 .cone false (0)) (InternalStep.mk 223748 308539 0) $
    .split (unitState 5 111 223748 321300 0 .cone false (0)) (InternalStep.mk 211344 321160 0) $
    .split (unitState 5 110 211344 333564 0 .cone false (0)) (InternalStep.mk 199232 333548 0) $
    .split (unitState 5 109 199232 345660 0 .cone false (0)) (InternalStep.mk 187480 345476 0) $
    .split (unitState 5 108 187480 357228 0 .cone false (0)) (InternalStep.mk 176013 357151 0) $
    .split (unitState 5 107 176013 368618 0 .cone false (0)) (InternalStep.mk 164887 368404 0) $
    .split (unitState 5 106 164887 379530 0 .cone false (0)) (InternalStep.mk 154018 379490 0) $
    .split (unitState 5 105 154018 390359 0 .cone false (0)) (InternalStep.mk 143451 390293 0) $
    .split (unitState 5 104 143451 400860 0 .cone false (0)) (InternalStep.mk 133172 400802 0) $
    .split (unitState 5 103 133172 411081 0 .cone false (0)) (InternalStep.mk 123188 410982 0) $
    .split (unitState 5 102 123188 420966 0 .cone false (0)) (InternalStep.mk 113475 420900 0) $
    .split (unitState 5 101 113475 430613 0 .cone false (0)) (InternalStep.mk 104030 430571 0) $
    .split (unitState 5 100 104030 440016 0 .cone false (0)) (InternalStep.mk 94845 440009 0) $
    .split (unitState 5 99 94845 449194 0 .cone false (0)) (InternalStep.mk 85932 449154 0) $
    .split (unitState 5 98 85932 458067 0 .cone false (0)) (InternalStep.mk 77273 458045 0) $
    .split (unitState 5 97 77273 466704 0 .cone false (0)) (InternalStep.mk 68870 466672 0) $
    .split (unitState 5 96 68870 475075 0 .cone false (0)) (InternalStep.mk 60720 475025 0) $
    .split (unitState 5 95 60720 483175 0 .cone false (0)) (InternalStep.mk 52839 483024 0) $
    .split (unitState 5 94 52839 490905 0 .cone false (0)) (InternalStep.mk 45167 490871 0) $
    .split (unitState 5 93 45167 498543 0 .cone false (0)) (InternalStep.mk 37758 498393 0) $
    .split (unitState 5 92 37758 505802 0 .cone false (0)) (InternalStep.mk 30544 505786 0) $
    .split (unitState 5 91 30544 513000 0 .cone false (0)) (InternalStep.mk 23569 512925 0) $
    .split (unitState 5 90 23569 519900 0 .cone false (0)) (InternalStep.mk 16803 519866 0) $
    .split (unitState 5 89 16803 526632 0 .cone false (0)) (InternalStep.mk 10324 526312 0) $
    .split (unitState 5 88 10324 532791 0 .cone false (0)) (InternalStep.mk 3982 532760 0) $
    .terminal (unitState 5 87 3982 539102 0 .cone false (0)) (.paired 530552 0 8550)
  right :=
    .split (unitState 131 4 20172 528507 0 .tangent true (0)) (InternalStep.mk 0 77849 0) $
    .split (unitState 131 3 0 98021 0 .cone true (0)) (InternalStep.mk 0 2926 0) $
    .terminal (unitState 131 2 0 2926 0 .cone true (0)) .square

def root_132_565154 : RootRecord where
  key := ⟨5, 132, 565154⟩
  split := ⟨false, 544527, 20627, unitBlocks 488, (-148), 0⟩
  left :=
    .split (unitState 5 131 544527 19163 488 .enhanced false (-148)) (InternalStep.mk 524393 19016 0) $
    .split (unitState 5 130 524393 39150 488 .cone false (0)) (InternalStep.mk 505076 38994 0) $
    .split (unitState 5 129 505076 58311 0 .cone false (0)) (InternalStep.mk 485814 58221 0) $
    .split (unitState 5 128 485814 77483 0 .cone false (0)) (InternalStep.mk 466976 77432 0) $
    .split (unitState 5 127 466976 96270 0 .cone false (0)) (InternalStep.mk 448564 96224 0) $
    .split (unitState 5 126 448564 114636 0 .cone false (0)) (InternalStep.mk 430605 114462 0) $
    .split (unitState 5 125 430605 132421 0 .cone false (0)) (InternalStep.mk 413025 132387 0) $
    .split (unitState 5 124 413025 149967 0 .cone false (0)) (InternalStep.mk 395870 149865 0) $
    .split (unitState 5 123 395870 167020 0 .cone false (0)) (InternalStep.mk 379209 166551 0) $
    .split (unitState 5 122 379209 183212 0 .cone false (0)) (InternalStep.mk 362828 183200 0) $
    .split (unitState 5 121 362828 199581 0 .cone false (0)) (InternalStep.mk 346907 199287 0) $
    .split (unitState 5 120 346907 215208 0 .cone false (0)) (InternalStep.mk 331314 215131 0) $
    .split (unitState 5 119 331314 230724 0 .cone false (0)) (InternalStep.mk 316183 230308 0) $
    .split (unitState 5 118 316183 245439 0 .cone false (0)) (InternalStep.mk 301372 245223 0) $
    .split (unitState 5 117 301372 260034 0 .cone false (0)) (InternalStep.mk 286884 259982 0) $
    .split (unitState 5 116 286884 274470 0 .cone false (0)) (InternalStep.mk 272745 274455 0) $
    .split (unitState 5 115 272745 288594 0 .cone false (0)) (InternalStep.mk 259003 288402 0) $
    .split (unitState 5 114 259003 302144 0 .cone false (0)) (InternalStep.mk 245613 301930 0) $
    .split (unitState 5 113 245613 315320 0 .cone false (0)) (InternalStep.mk 232554 315144 0) $
    .split (unitState 5 112 232554 328203 0 .cone false (0)) (InternalStep.mk 219800 328145 0) $
    .split (unitState 5 111 219800 340899 0 .cone false (0)) (InternalStep.mk 207459 340508 0) $
    .split (unitState 5 110 207459 352849 0 .cone false (0)) (InternalStep.mk 195382 352693 0) $
    .split (unitState 5 109 195382 364770 0 .cone false (0)) (InternalStep.mk 183665 364446 0) $
    .split (unitState 5 108 183665 376163 0 .cone false (0)) (InternalStep.mk 172179 376160 0) $
    .split (unitState 5 107 172179 387646 0 .cone false (0)) (InternalStep.mk 161035 387502 0) $
    .split (unitState 5 106 161035 398646 0 .cone false (0)) (InternalStep.mk 150202 398462 0) $
    .split (unitState 5 105 150202 409295 0 .cone false (0)) (InternalStep.mk 139671 409085 0) $
    .split (unitState 5 104 139671 419616 0 .cone false (0)) (InternalStep.mk 129402 419517 0) $
    .split (unitState 5 103 129402 429786 0 .cone false (0)) (InternalStep.mk 119480 429440 0) $
    .split (unitState 5 102 119480 439362 0 .cone false (0)) (InternalStep.mk 109752 439354 0) $
    .split (unitState 5 101 109752 449082 0 .cone false (0)) (InternalStep.mk 100394 448694 0) $
    .split (unitState 5 100 100394 458052 0 .cone false (0)) (InternalStep.mk 91220 458000 0) $
    .split (unitState 5 99 91220 467174 0 .cone false (0)) (InternalStep.mk 82368 466891 0) $
    .split (unitState 5 98 82368 475743 0 .cone false (0)) (InternalStep.mk 73745 475577 0) $
    .split (unitState 5 97 73745 484200 0 .cone false (0)) (InternalStep.mk 65378 484024 0) $
    .split (unitState 5 96 65378 492391 0 .cone false (0)) (InternalStep.mk 57216 492387 0) $
    .split (unitState 5 95 57216 500549 0 .cone false (0)) (InternalStep.mk 49324 500440 0) $
    .split (unitState 5 94 49324 508332 0 .cone false (0)) (InternalStep.mk 41689 508150 0) $
    .split (unitState 5 93 41689 515785 0 .cone false (0)) (InternalStep.mk 34317 515487 0) $
    .split (unitState 5 92 34317 522859 0 .cone false (0)) (InternalStep.mk 27117 522786 0) $
    .split (unitState 5 91 27117 529986 0 .cone false (0)) (InternalStep.mk 20202 529672 0) $
    .split (unitState 5 90 20202 536587 0 .cone false (0)) (InternalStep.mk 13428 536583 0) $
    .split (unitState 5 89 13428 543357 0 .cone false (0)) (InternalStep.mk 6942 543063 0) $
    .split (unitState 5 88 6942 549549 0 .cone false (0)) (InternalStep.mk 594 549540 0) $
    .terminal (unitState 5 87 594 555888 0 .cone false (0)) (.paired 533940 0 21948)
  right :=
    .split (unitState 132 4 19163 544527 488 .tangent true (0)) (InternalStep.mk 3 79327 0) $
    .split (unitState 132 3 3 98487 488 .cone true (0)) (InternalStep.mk 1 2880 0) $
    .terminal (unitState 132 2 1 2882 0 .cone true (0)) .square

def root_132_565155 : RootRecord where
  key := ⟨5, 132, 565155⟩
  split := ⟨false, 544528, 20627, unitBlocks 493, (513), 0⟩
  left :=
    .split (unitState 5 131 544528 19148 493 .enhanced false (513)) (InternalStep.mk 524393 19000 0) $
    .split (unitState 5 130 524393 39135 493 .cone false (0)) (InternalStep.mk 505076 38994 0) $
    .split (unitState 5 129 505076 58311 0 .cone false (0)) (InternalStep.mk 485814 58221 0) $
    .split (unitState 5 128 485814 77483 0 .cone false (0)) (InternalStep.mk 466976 77432 0) $
    .split (unitState 5 127 466976 96270 0 .cone false (0)) (InternalStep.mk 448564 96224 0) $
    .split (unitState 5 126 448564 114636 0 .cone false (0)) (InternalStep.mk 430605 114462 0) $
    .split (unitState 5 125 430605 132421 0 .cone false (0)) (InternalStep.mk 413025 132387 0) $
    .split (unitState 5 124 413025 149967 0 .cone false (0)) (InternalStep.mk 395870 149865 0) $
    .split (unitState 5 123 395870 167020 0 .cone false (0)) (InternalStep.mk 379209 166551 0) $
    .split (unitState 5 122 379209 183212 0 .cone false (0)) (InternalStep.mk 362828 183200 0) $
    .split (unitState 5 121 362828 199581 0 .cone false (0)) (InternalStep.mk 346907 199287 0) $
    .split (unitState 5 120 346907 215208 0 .cone false (0)) (InternalStep.mk 331314 215131 0) $
    .split (unitState 5 119 331314 230724 0 .cone false (0)) (InternalStep.mk 316183 230308 0) $
    .split (unitState 5 118 316183 245439 0 .cone false (0)) (InternalStep.mk 301372 245223 0) $
    .split (unitState 5 117 301372 260034 0 .cone false (0)) (InternalStep.mk 286884 259982 0) $
    .split (unitState 5 116 286884 274470 0 .cone false (0)) (InternalStep.mk 272745 274455 0) $
    .split (unitState 5 115 272745 288594 0 .cone false (0)) (InternalStep.mk 259003 288402 0) $
    .split (unitState 5 114 259003 302144 0 .cone false (0)) (InternalStep.mk 245613 301930 0) $
    .split (unitState 5 113 245613 315320 0 .cone false (0)) (InternalStep.mk 232554 315144 0) $
    .split (unitState 5 112 232554 328203 0 .cone false (0)) (InternalStep.mk 219800 328145 0) $
    .split (unitState 5 111 219800 340899 0 .cone false (0)) (InternalStep.mk 207459 340508 0) $
    .split (unitState 5 110 207459 352849 0 .cone false (0)) (InternalStep.mk 195382 352693 0) $
    .split (unitState 5 109 195382 364770 0 .cone false (0)) (InternalStep.mk 183665 364446 0) $
    .split (unitState 5 108 183665 376163 0 .cone false (0)) (InternalStep.mk 172179 376160 0) $
    .split (unitState 5 107 172179 387646 0 .cone false (0)) (InternalStep.mk 161035 387502 0) $
    .split (unitState 5 106 161035 398646 0 .cone false (0)) (InternalStep.mk 150202 398462 0) $
    .split (unitState 5 105 150202 409295 0 .cone false (0)) (InternalStep.mk 139671 409085 0) $
    .split (unitState 5 104 139671 419616 0 .cone false (0)) (InternalStep.mk 129402 419517 0) $
    .split (unitState 5 103 129402 429786 0 .cone false (0)) (InternalStep.mk 119480 429440 0) $
    .split (unitState 5 102 119480 439362 0 .cone false (0)) (InternalStep.mk 109752 439354 0) $
    .split (unitState 5 101 109752 449082 0 .cone false (0)) (InternalStep.mk 100394 448694 0) $
    .split (unitState 5 100 100394 458052 0 .cone false (0)) (InternalStep.mk 91220 458000 0) $
    .split (unitState 5 99 91220 467174 0 .cone false (0)) (InternalStep.mk 82368 466891 0) $
    .split (unitState 5 98 82368 475743 0 .cone false (0)) (InternalStep.mk 73745 475577 0) $
    .split (unitState 5 97 73745 484200 0 .cone false (0)) (InternalStep.mk 65378 484024 0) $
    .split (unitState 5 96 65378 492391 0 .cone false (0)) (InternalStep.mk 57216 492387 0) $
    .split (unitState 5 95 57216 500549 0 .cone false (0)) (InternalStep.mk 49324 500440 0) $
    .split (unitState 5 94 49324 508332 0 .cone false (0)) (InternalStep.mk 41689 508150 0) $
    .split (unitState 5 93 41689 515785 0 .cone false (0)) (InternalStep.mk 34317 515487 0) $
    .split (unitState 5 92 34317 522859 0 .cone false (0)) (InternalStep.mk 27117 522786 0) $
    .split (unitState 5 91 27117 529986 0 .cone false (0)) (InternalStep.mk 20202 529672 0) $
    .split (unitState 5 90 20202 536587 0 .cone false (0)) (InternalStep.mk 13428 536583 0) $
    .split (unitState 5 89 13428 543357 0 .cone false (0)) (InternalStep.mk 6942 543063 0) $
    .split (unitState 5 88 6942 549549 0 .cone false (0)) (InternalStep.mk 594 549540 0) $
    .terminal (unitState 5 87 594 555888 0 .cone false (0)) (.paired 533940 0 21948)
  right :=
    .split (unitState 132 4 19148 544528 493 .tangent true (0)) (InternalStep.mk 3 79327 0) $
    .split (unitState 132 3 3 98472 493 .cone true (0)) (InternalStep.mk 1 2880 0) $
    .terminal (unitState 132 2 1 2882 0 .cone true (0)) .square

def root_133_581998 : RootRecord where
  key := ⟨5, 133, 581998⟩
  split := ⟨false, 560911, 21087, unitBlocks 56, (-144), 0⟩
  left :=
    .split (unitState 5 132 560911 20919 56 .enhanced false (-144)) (InternalStep.mk 540309 20824 0) $
    .split (unitState 5 131 540309 41426 56 .cone false (0)) (InternalStep.mk 520201 41338 0) $
    .split (unitState 5 130 520201 61446 0 .cone false (0)) (InternalStep.mk 500526 61246 0) $
    .split (unitState 5 129 500526 80921 0 .cone false (0)) (InternalStep.mk 481299 80691 0) $
    .split (unitState 5 128 481299 99918 0 .cone false (0)) (InternalStep.mk 462464 99854 0) $
    .split (unitState 5 127 462464 118689 0 .cone false (0)) (InternalStep.mk 444119 118376 0) $
    .split (unitState 5 126 444119 136721 0 .cone false (0)) (InternalStep.mk 426132 136657 0) $
    .split (unitState 5 125 426132 154644 0 .cone false (0)) (InternalStep.mk 408650 154220 0) $
    .split (unitState 5 124 408650 171702 0 .cone false (0)) (InternalStep.mk 391499 171583 0) $
    .split (unitState 5 123 391499 188734 0 .cone false (0)) (InternalStep.mk 374781 188490 0) $
    .split (unitState 5 122 374781 205208 0 .cone false (0)) (InternalStep.mk 358436 205052 0) $
    .split (unitState 5 121 358436 221397 0 .cone false (0)) (InternalStep.mk 342551 220959 0) $
    .split (unitState 5 120 342551 236844 0 .cone false (0)) (InternalStep.mk 326964 236742 0) $
    .split (unitState 5 119 326964 252329 0 .cone false (0)) (InternalStep.mk 311780 252122 0) $
    .split (unitState 5 118 311780 267306 0 .cone false (0)) (InternalStep.mk 296947 267176 0) $
    .split (unitState 5 117 296947 282009 0 .cone false (0)) (InternalStep.mk 282555 281575 0) $
    .split (unitState 5 116 282555 295967 0 .cone false (0)) (InternalStep.mk 268424 295919 0) $
    .split (unitState 5 115 268424 310050 0 .cone false (0)) (InternalStep.mk 254748 309595 0) $
    .split (unitState 5 114 254748 323271 0 .cone false (0)) (InternalStep.mk 241338 323135 0) $
    .split (unitState 5 113 241338 336545 0 .cone false (0)) (InternalStep.mk 228260 336443 0) $
    .split (unitState 5 112 228260 349521 0 .cone false (0)) (InternalStep.mk 215516 349422 0) $
    .split (unitState 5 111 215516 362166 0 .cone false (0)) (InternalStep.mk 203130 361952 0) $
    .split (unitState 5 110 203130 374338 0 .cone false (0)) (InternalStep.mk 191037 374244 0) $
    .split (unitState 5 109 191037 386337 0 .cone false (0)) (InternalStep.mk 179305 386071 0) $
    .split (unitState 5 108 179305 397803 0 .cone false (0)) (InternalStep.mk 167832 397747 0) $
    .split (unitState 5 107 167832 409220 0 .cone false (0)) (InternalStep.mk 156755 408809 0) $
    .split (unitState 5 106 156755 419886 0 .cone false (0)) (InternalStep.mk 145909 419752 0) $
    .split (unitState 5 105 145909 430598 0 .cone false (0)) (InternalStep.mk 135366 430434 0) $
    .split (unitState 5 104 135366 440977 0 .cone false (0)) (InternalStep.mk 125086 440920 0) $
    .split (unitState 5 103 125086 451200 0 .cone false (0)) (InternalStep.mk 115154 450892 0) $
    .split (unitState 5 102 115154 460824 0 .cone false (0)) (InternalStep.mk 105468 460648 0) $
    .split (unitState 5 101 105468 470334 0 .cone false (0)) (InternalStep.mk 96051 470178 0) $
    .split (unitState 5 100 96051 479595 0 .cone false (0)) (InternalStep.mk 86870 479569 0) $
    .split (unitState 5 99 86870 488750 0 .cone false (0)) (InternalStep.mk 78012 488489 0) $
    .split (unitState 5 98 78012 497347 0 .cone false (0)) (InternalStep.mk 69384 497199 0) $
    .split (unitState 5 97 69384 505827 0 .cone false (0)) (InternalStep.mk 61013 505665 0) $
    .split (unitState 5 96 61013 514036 0 .cone false (0)) (InternalStep.mk 52872 513947 0) $
    .split (unitState 5 95 52872 522088 0 .cone false (0)) (InternalStep.mk 44954 522080 0) $
    .split (unitState 5 94 44954 529998 0 .cone false (0)) (InternalStep.mk 37318 529818 0) $
    .split (unitState 5 93 37318 537454 0 .cone false (0)) (InternalStep.mk 29946 537154 0) $
    .split (unitState 5 92 29946 544526 0 .cone false (0)) (InternalStep.mk 22747 544447 0) $
    .split (unitState 5 91 22747 551646 0 .cone false (0)) (InternalStep.mk 15834 551322 0) $
    .split (unitState 5 90 15834 558235 0 .cone false (0)) (InternalStep.mk 9063 558217 0) $
    .split (unitState 5 89 9063 564988 0 .cone false (0)) (InternalStep.mk 2581 564676 0) $
    .terminal (unitState 5 88 2581 571158 0 .cone false (0)) (.paired 556250 0 14908)
  right :=
    .split (unitState 133 4 20919 560911 56 .tangent true (0)) (InternalStep.mk 0 81423 0) $
    .split (unitState 133 3 0 102342 56 .cone true (0)) (InternalStep.mk 0 3015 0) $
    .terminal (unitState 133 2 0 3015 0 .cone true (0)) .square

def root_133_581999 : RootRecord where
  key := ⟨5, 133, 581999⟩
  split := ⟨false, 560912, 21087, unitBlocks 61, (522), 0⟩
  left :=
    .split (unitState 5 132 560912 20904 61 .enhanced false (522)) (InternalStep.mk 540309 20808 0) $
    .split (unitState 5 131 540309 41411 61 .cone false (0)) (InternalStep.mk 520201 41338 0) $
    .split (unitState 5 130 520201 61446 0 .cone false (0)) (InternalStep.mk 500526 61246 0) $
    .split (unitState 5 129 500526 80921 0 .cone false (0)) (InternalStep.mk 481299 80691 0) $
    .split (unitState 5 128 481299 99918 0 .cone false (0)) (InternalStep.mk 462464 99854 0) $
    .split (unitState 5 127 462464 118689 0 .cone false (0)) (InternalStep.mk 444119 118376 0) $
    .split (unitState 5 126 444119 136721 0 .cone false (0)) (InternalStep.mk 426132 136657 0) $
    .split (unitState 5 125 426132 154644 0 .cone false (0)) (InternalStep.mk 408650 154220 0) $
    .split (unitState 5 124 408650 171702 0 .cone false (0)) (InternalStep.mk 391499 171583 0) $
    .split (unitState 5 123 391499 188734 0 .cone false (0)) (InternalStep.mk 374781 188490 0) $
    .split (unitState 5 122 374781 205208 0 .cone false (0)) (InternalStep.mk 358436 205052 0) $
    .split (unitState 5 121 358436 221397 0 .cone false (0)) (InternalStep.mk 342551 220959 0) $
    .split (unitState 5 120 342551 236844 0 .cone false (0)) (InternalStep.mk 326964 236742 0) $
    .split (unitState 5 119 326964 252329 0 .cone false (0)) (InternalStep.mk 311780 252122 0) $
    .split (unitState 5 118 311780 267306 0 .cone false (0)) (InternalStep.mk 296947 267176 0) $
    .split (unitState 5 117 296947 282009 0 .cone false (0)) (InternalStep.mk 282555 281575 0) $
    .split (unitState 5 116 282555 295967 0 .cone false (0)) (InternalStep.mk 268424 295919 0) $
    .split (unitState 5 115 268424 310050 0 .cone false (0)) (InternalStep.mk 254748 309595 0) $
    .split (unitState 5 114 254748 323271 0 .cone false (0)) (InternalStep.mk 241338 323135 0) $
    .split (unitState 5 113 241338 336545 0 .cone false (0)) (InternalStep.mk 228260 336443 0) $
    .split (unitState 5 112 228260 349521 0 .cone false (0)) (InternalStep.mk 215516 349422 0) $
    .split (unitState 5 111 215516 362166 0 .cone false (0)) (InternalStep.mk 203130 361952 0) $
    .split (unitState 5 110 203130 374338 0 .cone false (0)) (InternalStep.mk 191037 374244 0) $
    .split (unitState 5 109 191037 386337 0 .cone false (0)) (InternalStep.mk 179305 386071 0) $
    .split (unitState 5 108 179305 397803 0 .cone false (0)) (InternalStep.mk 167832 397747 0) $
    .split (unitState 5 107 167832 409220 0 .cone false (0)) (InternalStep.mk 156755 408809 0) $
    .split (unitState 5 106 156755 419886 0 .cone false (0)) (InternalStep.mk 145909 419752 0) $
    .split (unitState 5 105 145909 430598 0 .cone false (0)) (InternalStep.mk 135366 430434 0) $
    .split (unitState 5 104 135366 440977 0 .cone false (0)) (InternalStep.mk 125086 440920 0) $
    .split (unitState 5 103 125086 451200 0 .cone false (0)) (InternalStep.mk 115154 450892 0) $
    .split (unitState 5 102 115154 460824 0 .cone false (0)) (InternalStep.mk 105468 460648 0) $
    .split (unitState 5 101 105468 470334 0 .cone false (0)) (InternalStep.mk 96051 470178 0) $
    .split (unitState 5 100 96051 479595 0 .cone false (0)) (InternalStep.mk 86870 479569 0) $
    .split (unitState 5 99 86870 488750 0 .cone false (0)) (InternalStep.mk 78012 488489 0) $
    .split (unitState 5 98 78012 497347 0 .cone false (0)) (InternalStep.mk 69384 497199 0) $
    .split (unitState 5 97 69384 505827 0 .cone false (0)) (InternalStep.mk 61013 505665 0) $
    .split (unitState 5 96 61013 514036 0 .cone false (0)) (InternalStep.mk 52872 513947 0) $
    .split (unitState 5 95 52872 522088 0 .cone false (0)) (InternalStep.mk 44954 522080 0) $
    .split (unitState 5 94 44954 529998 0 .cone false (0)) (InternalStep.mk 37318 529818 0) $
    .split (unitState 5 93 37318 537454 0 .cone false (0)) (InternalStep.mk 29946 537154 0) $
    .split (unitState 5 92 29946 544526 0 .cone false (0)) (InternalStep.mk 22747 544447 0) $
    .split (unitState 5 91 22747 551646 0 .cone false (0)) (InternalStep.mk 15834 551322 0) $
    .split (unitState 5 90 15834 558235 0 .cone false (0)) (InternalStep.mk 9063 558217 0) $
    .split (unitState 5 89 9063 564988 0 .cone false (0)) (InternalStep.mk 2581 564676 0) $
    .terminal (unitState 5 88 2581 571158 0 .cone false (0)) (.paired 556250 0 14908)
  right :=
    .split (unitState 133 4 20904 560912 61 .tangent true (0)) (InternalStep.mk 0 81423 0) $
    .split (unitState 133 3 0 102327 61 .cone true (0)) (InternalStep.mk 0 3015 0) $
    .terminal (unitState 133 2 0 3015 0 .cone true (0)) .square

def root_134_599215 : RootRecord where
  key := ⟨5, 134, 599215⟩
  split := ⟨false, 577660, 21555, unitBlocks 245, (-637), 0⟩
  left :=
    .split (unitState 5 133 577660 20820 245 .enhanced false (-637)) (InternalStep.mk 556605 20699 0) $
    .split (unitState 5 132 556605 41754 245 .cone false (0)) (InternalStep.mk 536184 41673 0) $
    .split (unitState 5 131 536184 62094 0 .cone false (0)) (InternalStep.mk 516140 61583 0) $
    .split (unitState 5 130 516140 81627 0 .cone false (0)) (InternalStep.mk 496431 81561 0) $
    .split (unitState 5 129 496431 101270 0 .cone false (0)) (InternalStep.mk 477171 101170 0) $
    .split (unitState 5 128 477171 120430 0 .cone false (0)) (InternalStep.mk 458336 120365 0) $
    .split (unitState 5 127 458336 139200 0 .cone false (0)) (InternalStep.mk 439928 139136 0) $
    .split (unitState 5 126 439928 157544 0 .cone false (0)) (InternalStep.mk 421974 157348 0) $
    .split (unitState 5 125 421974 175302 0 .cone false (0)) (InternalStep.mk 404400 175242 0) $
    .split (unitState 5 124 404400 192816 0 .cone false (0)) (InternalStep.mk 387221 192807 0) $
    .split (unitState 5 123 387221 209986 0 .cone false (0)) (InternalStep.mk 370476 209848 0) $
    .split (unitState 5 122 370476 226593 0 .cone false (0)) (InternalStep.mk 354105 226539 0) $
    .split (unitState 5 121 354105 242910 0 .cone false (0)) (InternalStep.mk 338195 242570 0) $
    .split (unitState 5 120 338195 258480 0 .cone false (0)) (InternalStep.mk 322584 258472 0) $
    .split (unitState 5 119 322584 274083 0 .cone false (0)) (InternalStep.mk 307377 273966 0) $
    .split (unitState 5 118 307377 289173 0 .cone false (0)) (InternalStep.mk 292522 289129 0) $
    .split (unitState 5 117 292522 303984 0 .cone false (0)) (InternalStep.mk 278109 303632 0) $
    .split (unitState 5 116 278109 318045 0 .cone false (0)) (InternalStep.mk 263987 317960 0) $
    .split (unitState 5 115 263987 332082 0 .cone false (0)) (InternalStep.mk 250263 331816 0) $
    .split (unitState 5 114 250263 345540 0 .cone false (0)) (InternalStep.mk 236835 345474 0) $
    .split (unitState 5 113 236835 358902 0 .cone false (0)) (InternalStep.mk 223740 358866 0) $
    .split (unitState 5 112 223740 371961 0 .cone false (0)) (InternalStep.mk 210980 371924 0) $
    .split (unitState 5 111 210980 384684 0 .cone false (0)) (InternalStep.mk 198579 384528 0) $
    .split (unitState 5 110 198579 396929 0 .cone false (0)) (InternalStep.mk 186472 396889 0) $
    .split (unitState 5 109 186472 408996 0 .cone false (0)) (InternalStep.mk 174727 408780 0) $
    .split (unitState 5 108 174727 420525 0 .cone false (0)) (InternalStep.mk 163242 420515 0) $
    .split (unitState 5 107 163242 432000 0 .cone false (0)) (InternalStep.mk 152154 431631 0) $
    .split (unitState 5 106 152154 442719 0 .cone false (0)) (InternalStep.mk 141298 442623 0) $
    .split (unitState 5 105 141298 453479 0 .cone false (0)) (InternalStep.mk 130746 453349 0) $
    .split (unitState 5 104 130746 463901 0 .cone false (0)) (InternalStep.mk 120458 463874 0) $
    .split (unitState 5 103 120458 474162 0 .cone false (0)) (InternalStep.mk 110519 473880 0) $
    .split (unitState 5 102 110519 483819 0 .cone false (0)) (InternalStep.mk 100827 483665 0) $
    .split (unitState 5 101 100827 493357 0 .cone false (0)) (InternalStep.mk 91405 493219 0) $
    .split (unitState 5 100 91405 502641 0 .cone false (0)) (InternalStep.mk 82220 502629 0) $
    .split (unitState 5 99 82220 511814 0 .cone false (0)) (InternalStep.mk 73359 511563 0) $
    .split (unitState 5 98 73359 520424 0 .cone false (0)) (InternalStep.mk 64729 520282 0) $
    .split (unitState 5 97 64729 528912 0 .cone false (0)) (InternalStep.mk 56357 528752 0) $
    .split (unitState 5 96 56357 537124 0 .cone false (0)) (InternalStep.mk 48216 537033 0) $
    .split (unitState 5 95 48216 545174 0 .cone false (0)) (InternalStep.mk 40299 545160 0) $
    .split (unitState 5 94 40299 553077 0 .cone false (0)) (InternalStep.mk 32618 553073 0) $
    .split (unitState 5 93 32618 560754 0 .cone false (0)) (InternalStep.mk 25203 560622 0) $
    .split (unitState 5 92 25203 568037 0 .cone false (0)) (InternalStep.mk 17986 568027 0) $
    .split (unitState 5 91 17986 575244 0 .cone false (0)) (InternalStep.mk 11011 575163 0) $
    .split (unitState 5 90 11011 582138 0 .cone false (0)) (InternalStep.mk 4248 582086 0) $
    .terminal (unitState 5 89 4248 588849 0 .cone false (0)) (.paired 579699 0 9150)
  right :=
    .split (unitState 134 4 20820 577660 245 .tangent true (0)) (InternalStep.mk 0 83250 0) $
    .split (unitState 134 3 0 104070 245 .cone true (0)) (InternalStep.mk 0 3060 0) $
    .terminal (unitState 134 2 0 3060 0 .cone true (0)) .square

def root_134_599216 : RootRecord where
  key := ⟨5, 134, 599216⟩
  split := ⟨false, 577661, 21555, unitBlocks 250, (34), 0⟩
  left :=
    .split (unitState 5 133 577661 20805 250 .enhanced false (34)) (InternalStep.mk 556605 20683 0) $
    .split (unitState 5 132 556605 41739 250 .cone false (0)) (InternalStep.mk 536184 41673 0) $
    .split (unitState 5 131 536184 62094 0 .cone false (0)) (InternalStep.mk 516140 61583 0) $
    .split (unitState 5 130 516140 81627 0 .cone false (0)) (InternalStep.mk 496431 81561 0) $
    .split (unitState 5 129 496431 101270 0 .cone false (0)) (InternalStep.mk 477171 101170 0) $
    .split (unitState 5 128 477171 120430 0 .cone false (0)) (InternalStep.mk 458336 120365 0) $
    .split (unitState 5 127 458336 139200 0 .cone false (0)) (InternalStep.mk 439928 139136 0) $
    .split (unitState 5 126 439928 157544 0 .cone false (0)) (InternalStep.mk 421974 157348 0) $
    .split (unitState 5 125 421974 175302 0 .cone false (0)) (InternalStep.mk 404400 175242 0) $
    .split (unitState 5 124 404400 192816 0 .cone false (0)) (InternalStep.mk 387221 192807 0) $
    .split (unitState 5 123 387221 209986 0 .cone false (0)) (InternalStep.mk 370476 209848 0) $
    .split (unitState 5 122 370476 226593 0 .cone false (0)) (InternalStep.mk 354105 226539 0) $
    .split (unitState 5 121 354105 242910 0 .cone false (0)) (InternalStep.mk 338195 242570 0) $
    .split (unitState 5 120 338195 258480 0 .cone false (0)) (InternalStep.mk 322584 258472 0) $
    .split (unitState 5 119 322584 274083 0 .cone false (0)) (InternalStep.mk 307377 273966 0) $
    .split (unitState 5 118 307377 289173 0 .cone false (0)) (InternalStep.mk 292522 289129 0) $
    .split (unitState 5 117 292522 303984 0 .cone false (0)) (InternalStep.mk 278109 303632 0) $
    .split (unitState 5 116 278109 318045 0 .cone false (0)) (InternalStep.mk 263987 317960 0) $
    .split (unitState 5 115 263987 332082 0 .cone false (0)) (InternalStep.mk 250263 331816 0) $
    .split (unitState 5 114 250263 345540 0 .cone false (0)) (InternalStep.mk 236835 345474 0) $
    .split (unitState 5 113 236835 358902 0 .cone false (0)) (InternalStep.mk 223740 358866 0) $
    .split (unitState 5 112 223740 371961 0 .cone false (0)) (InternalStep.mk 210980 371924 0) $
    .split (unitState 5 111 210980 384684 0 .cone false (0)) (InternalStep.mk 198579 384528 0) $
    .split (unitState 5 110 198579 396929 0 .cone false (0)) (InternalStep.mk 186472 396889 0) $
    .split (unitState 5 109 186472 408996 0 .cone false (0)) (InternalStep.mk 174727 408780 0) $
    .split (unitState 5 108 174727 420525 0 .cone false (0)) (InternalStep.mk 163242 420515 0) $
    .split (unitState 5 107 163242 432000 0 .cone false (0)) (InternalStep.mk 152154 431631 0) $
    .split (unitState 5 106 152154 442719 0 .cone false (0)) (InternalStep.mk 141298 442623 0) $
    .split (unitState 5 105 141298 453479 0 .cone false (0)) (InternalStep.mk 130746 453349 0) $
    .split (unitState 5 104 130746 463901 0 .cone false (0)) (InternalStep.mk 120458 463874 0) $
    .split (unitState 5 103 120458 474162 0 .cone false (0)) (InternalStep.mk 110519 473880 0) $
    .split (unitState 5 102 110519 483819 0 .cone false (0)) (InternalStep.mk 100827 483665 0) $
    .split (unitState 5 101 100827 493357 0 .cone false (0)) (InternalStep.mk 91405 493219 0) $
    .split (unitState 5 100 91405 502641 0 .cone false (0)) (InternalStep.mk 82220 502629 0) $
    .split (unitState 5 99 82220 511814 0 .cone false (0)) (InternalStep.mk 73359 511563 0) $
    .split (unitState 5 98 73359 520424 0 .cone false (0)) (InternalStep.mk 64729 520282 0) $
    .split (unitState 5 97 64729 528912 0 .cone false (0)) (InternalStep.mk 56357 528752 0) $
    .split (unitState 5 96 56357 537124 0 .cone false (0)) (InternalStep.mk 48216 537033 0) $
    .split (unitState 5 95 48216 545174 0 .cone false (0)) (InternalStep.mk 40299 545160 0) $
    .split (unitState 5 94 40299 553077 0 .cone false (0)) (InternalStep.mk 32618 553073 0) $
    .split (unitState 5 93 32618 560754 0 .cone false (0)) (InternalStep.mk 25203 560622 0) $
    .split (unitState 5 92 25203 568037 0 .cone false (0)) (InternalStep.mk 17986 568027 0) $
    .split (unitState 5 91 17986 575244 0 .cone false (0)) (InternalStep.mk 11011 575163 0) $
    .split (unitState 5 90 11011 582138 0 .cone false (0)) (InternalStep.mk 4248 582086 0) $
    .terminal (unitState 5 89 4248 588849 0 .cone false (0)) (.paired 579699 0 9150)
  right :=
    .split (unitState 134 4 20805 577661 250 .tangent true (0)) (InternalStep.mk 0 83250 0) $
    .split (unitState 134 3 0 104055 250 .cone true (0)) (InternalStep.mk 0 3060 0) $
    .terminal (unitState 134 2 0 3060 0 .cone true (0)) .square

def root_135_616812 : RootRecord where
  key := ⟨5, 135, 616812⟩
  split := ⟨false, 594782, 22030, unitBlocks 514, (-616), 0⟩
  left :=
    .split (unitState 5 134 594782 20488 514 .enhanced false (-616)) (InternalStep.mk 573252 20398 0) $
    .split (unitState 5 133 573252 41928 514 .cone false (0)) (InternalStep.mk 552615 41682 0) $
    .split (unitState 5 132 552615 62319 0 .cone false (0)) (InternalStep.mk 531993 62300 0) $
    .split (unitState 5 131 531993 82922 0 .cone false (0)) (InternalStep.mk 511948 82414 0) $
    .split (unitState 5 130 511948 102459 0 .cone false (0)) (InternalStep.mk 492271 102265 0) $
    .split (unitState 5 129 492271 121942 0 .cone false (0)) (InternalStep.mk 473043 121714 0) $
    .split (unitState 5 128 473043 140942 0 .cone false (0)) (InternalStep.mk 454208 140876 0) $
    .split (unitState 5 127 454208 159711 0 .cone false (0)) (InternalStep.mk 435864 159392 0) $
    .split (unitState 5 126 435864 177736 0 .cone false (0)) (InternalStep.mk 417879 177662 0) $
    .split (unitState 5 125 417879 195647 0 .cone false (0)) (InternalStep.mk 400400 195209 0) $
    .split (unitState 5 124 400400 212688 0 .cone false (0)) (InternalStep.mk 383222 212674 0) $
    .split (unitState 5 123 383222 229852 0 .cone false (0)) (InternalStep.mk 366540 229463 0) $
    .split (unitState 5 122 366540 246145 0 .cone false (0)) (InternalStep.mk 350201 245963 0) $
    .split (unitState 5 121 350201 262302 0 .cone false (0)) (InternalStep.mk 334323 261834 0) $
    .split (unitState 5 120 334323 277712 0 .cone false (0)) (InternalStep.mk 318714 277695 0) $
    .split (unitState 5 119 318714 293304 0 .cone false (0)) (InternalStep.mk 303569 292940 0) $
    .split (unitState 5 118 303569 308085 0 .cone false (0)) (InternalStep.mk 288746 307913 0) $
    .split (unitState 5 117 288746 322736 0 .cone false (0)) (InternalStep.mk 274248 322720 0) $
    .split (unitState 5 116 274248 337218 0 .cone false (0)) (InternalStep.mk 260130 337116 0) $
    .split (unitState 5 115 260130 351234 0 .cone false (0)) (InternalStep.mk 246353 351177 0) $
    .split (unitState 5 114 246353 364954 0 .cone false (0)) (InternalStep.mk 232959 364752 0) $
    .split (unitState 5 113 232959 378146 0 .cone false (0)) (InternalStep.mk 219898 377974 0) $
    .split (unitState 5 112 219898 391035 0 .cone false (0)) (InternalStep.mk 207144 390973 0) $
    .split (unitState 5 111 207144 403727 0 .cone false (0)) (InternalStep.mk 194805 403324 0) $
    .split (unitState 5 110 194805 415663 0 .cone false (0)) (InternalStep.mk 182732 415487 0) $
    .split (unitState 5 109 182732 427560 0 .cone false (0)) (InternalStep.mk 171021 427208 0) $
    .split (unitState 5 108 171021 438919 0 .cone false (0)) (InternalStep.mk 159543 438880 0) $
    .split (unitState 5 107 159543 450358 0 .cone false (0)) (InternalStep.mk 148409 450170 0) $
    .split (unitState 5 106 148409 461304 0 .cone false (0)) (InternalStep.mk 137535 461278 0) $
    .split (unitState 5 105 137535 472152 0 .cone false (0)) (InternalStep.mk 126966 472088 0) $
    .split (unitState 5 104 126966 482657 0 .cone false (0)) (InternalStep.mk 116688 482589 0) $
    .split (unitState 5 103 116688 492867 0 .cone false (0)) (InternalStep.mk 106708 492746 0) $
    .split (unitState 5 102 106708 502726 0 .cone false (0)) (InternalStep.mk 97002 502626 0) $
    .split (unitState 5 101 97002 512332 0 .cone false (0)) (InternalStep.mk 87567 512244 0) $
    .split (unitState 5 100 87567 521679 0 .cone false (0)) (InternalStep.mk 78395 521614 0) $
    .split (unitState 5 99 78395 530786 0 .cone false (0)) (InternalStep.mk 69498 530676 0) $
    .split (unitState 5 98 69498 539573 0 .cone false (0)) (InternalStep.mk 60858 539469 0) $
    .split (unitState 5 97 60858 548109 0 .cone false (0)) (InternalStep.mk 52477 547983 0) $
    .split (unitState 5 96 52477 556364 0 .cone false (0)) (InternalStep.mk 44328 556303 0) $
    .split (unitState 5 95 44328 564452 0 .cone false (0)) (InternalStep.mk 36499 564088 0) $
    .split (unitState 5 94 36499 571917 0 .cone false (0)) (InternalStep.mk 28858 571753 0) $
    .split (unitState 5 93 28858 579394 0 .cone false (0)) (InternalStep.mk 21483 579102 0) $
    .split (unitState 5 92 21483 586477 0 .cone false (0)) (InternalStep.mk 14283 586398 0) $
    .split (unitState 5 91 14283 593598 0 .cone false (0)) (InternalStep.mk 7371 593266 0) $
    .split (unitState 5 90 7371 600178 0 .cone false (0)) (InternalStep.mk 603 600144 0) $
    .terminal (unitState 5 89 603 606912 0 .cone false (0)) (.paired 583344 0 23568)
  right :=
    .split (unitState 135 4 20488 594782 514 .tangent true (0)) (InternalStep.mk 2 84903 0) $
    .split (unitState 135 3 2 105389 514 .cone true (0)) (InternalStep.mk 1 3014 0) $
    .terminal (unitState 135 2 1 3015 0 .cone true (0)) .square

def records14 : List RootRecord := [root_131_548679, root_132_565154, root_132_565155, root_133_581998, root_133_581999, root_134_599215, root_134_599216, root_135_616812]

set_option maxHeartbeats 6000000 in
private theorem records14_checked_impl : records14.all RootRecord.degreeFiveChecked = true := by decide +kernel

theorem records14_checked : records14.all RootRecord.degreeFiveChecked = true := records14_checked_impl

end
end BDD.GeneralDegree.DegreeFive.Bridge
