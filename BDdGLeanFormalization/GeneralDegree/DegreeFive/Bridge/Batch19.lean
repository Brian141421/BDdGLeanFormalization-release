module

public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Support

import all Mathlib.Data.List.Sort

namespace BDD.GeneralDegree.DegreeFive.Bridge

@[expose] public section
open UnitTransfer

set_option maxRecDepth 8192

def root_151_954573 : RootRecord where
  key := ⟨5, 151, 954573⟩
  split := ⟨false, 923977, 30596, unitBlocks 435, (252), 0⟩
  left :=
    .split (unitState 5 150 923977 29291 435 .enhanced false (252)) (InternalStep.mk 894030 29064 0) $
    .split (unitState 5 149 894030 59011 435 .cone false (0)) (InternalStep.mk 864945 58980 0) $
    .split (unitState 5 148 864945 88065 0 .cone false (0)) (InternalStep.mk 836126 87959 0) $
    .split (unitState 5 147 836126 116778 0 .cone false (0)) (InternalStep.mk 807912 116525 0) $
    .split (unitState 5 146 807912 144739 0 .cone false (0)) (InternalStep.mk 780224 144623 0) $
    .split (unitState 5 145 780224 172311 0 .cone false (0)) (InternalStep.mk 753159 171917 0) $
    .split (unitState 5 144 753159 198982 0 .cone false (0)) (InternalStep.mk 726552 198936 0) $
    .split (unitState 5 143 726552 225543 0 .cone false (0)) (InternalStep.mk 700557 225204 0) $
    .split (unitState 5 142 700557 251199 0 .cone false (0)) (InternalStep.mk 675068 250959 0) $
    .split (unitState 5 141 675068 276448 0 .cone false (0)) (InternalStep.mk 650151 276016 0) $
    .split (unitState 5 140 650151 300933 0 .cone false (0)) (InternalStep.mk 625653 300888 0) $
    .split (unitState 5 139 625653 325386 0 .cone false (0)) (InternalStep.mk 601731 325076 0) $
    .split (unitState 5 138 601731 348998 0 .cone false (0)) (InternalStep.mk 578289 348776 0) $
    .split (unitState 5 137 578289 372218 0 .cone false (0)) (InternalStep.mk 555398 371774 0) $
    .split (unitState 5 136 555398 394665 0 .cone false (0)) (InternalStep.mk 532916 394535 0) $
    .split (unitState 5 135 532916 417017 0 .cone false (0)) (InternalStep.mk 511002 416542 0) $
    .split (unitState 5 134 511002 438456 0 .cone false (0)) (InternalStep.mk 489502 438220 0) $
    .split (unitState 5 133 489502 459720 0 .cone false (0)) (InternalStep.mk 468426 459656 0) $
    .split (unitState 5 132 468426 480732 0 .cone false (0)) (InternalStep.mk 447810 480670 0) $
    .split (unitState 5 131 447810 501286 0 .cone false (0)) (InternalStep.mk 427715 500957 0) $
    .split (unitState 5 130 427715 521052 0 .cone false (0)) (InternalStep.mk 408031 520866 0) $
    .split (unitState 5 129 408031 540550 0 .cone false (0)) (InternalStep.mk 388806 540290 0) $
    .split (unitState 5 128 388806 559515 0 .cone false (0)) (InternalStep.mk 369952 559504 0) $
    .split (unitState 5 127 369952 578358 0 .cone false (0)) (InternalStep.mk 351536 578304 0) $
    .split (unitState 5 126 351536 596720 0 .cone false (0)) (InternalStep.mk 333585 596490 0) $
    .split (unitState 5 125 333585 614441 0 .cone false (0)) (InternalStep.mk 316025 614303 0) $
    .split (unitState 5 124 316025 631863 0 .cone false (0)) (InternalStep.mk 298840 631855 0) $
    .split (unitState 5 123 298840 649040 0 .cone false (0)) (InternalStep.mk 282162 648613 0) $
    .split (unitState 5 122 282162 665291 0 .cone false (0)) (InternalStep.mk 265777 665269 0) $
    .split (unitState 5 121 265777 681654 0 .cone false (0)) (InternalStep.mk 249865 681298 0) $
    .split (unitState 5 120 249865 697210 0 .cone false (0)) (InternalStep.mk 234264 697138 0) $
    .split (unitState 5 119 234264 712739 0 .cone false (0)) (InternalStep.mk 219079 712510 0) $
    .split (unitState 5 118 219079 727695 0 .cone false (0)) (InternalStep.mk 204258 727491 0) $
    .split (unitState 5 117 204258 742312 0 .cone false (0)) (InternalStep.mk 189774 742216 0) $
    .split (unitState 5 116 189774 756700 0 .cone false (0)) (InternalStep.mk 175624 756700 0) $
    .split (unitState 5 115 175624 770850 0 .cone false (0)) (InternalStep.mk 161828 770843 0) $
    .split (unitState 5 114 161828 784639 0 .cone false (0)) (InternalStep.mk 148428 784435 0) $
    .split (unitState 5 113 148428 797835 0 .cone false (0)) (InternalStep.mk 135374 797609 0) $
    .split (unitState 5 112 135374 810663 0 .cone false (0)) (InternalStep.mk 122612 810606 0) $
    .split (unitState 5 111 122612 823368 0 .cone false (0)) (InternalStep.mk 110223 823136 0) $
    .split (unitState 5 110 110223 835525 0 .cone false (0)) (InternalStep.mk 98142 835353 0) $
    .split (unitState 5 109 98142 847434 0 .cone false (0)) (InternalStep.mk 86437 847030 0) $
    .split (unitState 5 108 86437 858735 0 .cone false (0)) (InternalStep.mk 74952 858695 0) $
    .split (unitState 5 107 74952 870180 0 .cone false (0)) (InternalStep.mk 63772 870145 0) $
    .split (unitState 5 106 63772 881325 0 .cone false (0)) (InternalStep.mk 52894 881285 0) $
    .split (unitState 5 105 52894 892163 0 .cone false (0)) (InternalStep.mk 42336 892025 0) $
    .split (unitState 5 104 42336 902583 0 .cone false (0)) (InternalStep.mk 32058 902484 0) $
    .split (unitState 5 103 32058 912762 0 .cone false (0)) (InternalStep.mk 22042 912752 0) $
    .split (unitState 5 102 22042 922768 0 .cone false (0)) (InternalStep.mk 12342 922612 0) $
    .split (unitState 5 101 12342 932312 0 .cone false (0)) (InternalStep.mk 2929 932104 0) $
    .terminal (unitState 5 100 2929 941517 0 .cone false (0)) (.paired 916696 20 24781)
  right :=
    .split (unitState 151 4 29291 923977 435 .tangent true (0)) (InternalStep.mk 0 118630 0) $
    .split (unitState 151 3 0 147921 435 .cone true (0)) (InternalStep.mk 0 3876 0) $
    .terminal (unitState 151 2 0 3876 0 .cone true (0)) .square

def root_152_979494 : RootRecord where
  key := ⟨5, 152, 979494⟩
  split := ⟨false, 948299, 31195, unitBlocks 535, (-717), 0⟩
  left :=
    .split (unitState 5 151 948299 29590 535 .enhanced false (-717)) (InternalStep.mk 917778 29302 0) $
    .split (unitState 5 150 917778 59823 535 .cone false (0)) (InternalStep.mk 888180 59812 0) $
    .split (unitState 5 149 888180 89410 0 .cone false (0)) (InternalStep.mk 858836 89102 0) $
    .split (unitState 5 148 858836 118446 0 .cone false (0)) (InternalStep.mk 830021 118323 0) $
    .split (unitState 5 147 830021 147138 0 .cone false (0)) (InternalStep.mk 801885 146574 0) $
    .split (unitState 5 146 801885 174710 0 .cone false (0)) (InternalStep.mk 774238 174430 0) $
    .split (unitState 5 145 774238 202077 0 .cone false (0)) (InternalStep.mk 747214 201519 0) $
    .split (unitState 5 144 747214 228543 0 .cone false (0)) (InternalStep.mk 720612 228476 0) $
    .split (unitState 5 143 720612 255078 0 .cone false (0)) (InternalStep.mk 694551 255000 0) $
    .split (unitState 5 142 694551 281061 0 .cone false (0)) (InternalStep.mk 669033 280935 0) $
    .split (unitState 5 141 669033 306453 0 .cone false (0)) (InternalStep.mk 644088 306131 0) $
    .split (unitState 5 140 644088 331076 0 .cone false (0)) (InternalStep.mk 619598 330998 0) $
    .split (unitState 5 139 619598 355488 0 .cone false (0)) (InternalStep.mk 595615 355419 0) $
    .split (unitState 5 138 595615 379402 0 .cone false (0)) (InternalStep.mk 572148 379278 0) $
    .split (unitState 5 137 572148 402745 0 .cone false (0)) (InternalStep.mk 549233 402395 0) $
    .split (unitState 5 136 549233 425310 0 .cone false (0)) (InternalStep.mk 526728 425270 0) $
    .split (unitState 5 135 526728 447775 0 .cone false (0)) (InternalStep.mk 504792 447386 0) $
    .split (unitState 5 134 504792 469322 0 .cone false (0)) (InternalStep.mk 483271 469168 0) $
    .split (unitState 5 133 483271 490689 0 .cone false (0)) (InternalStep.mk 462308 490175 0) $
    .split (unitState 5 132 462308 511138 0 .cone false (0)) (InternalStep.mk 441705 511023 0) $
    .split (unitState 5 131 441705 531626 0 .cone false (0)) (InternalStep.mk 421558 531502 0) $
    .split (unitState 5 130 421558 551649 0 .cone false (0)) (InternalStep.mk 401856 551533 0) $
    .split (unitState 5 129 401856 571235 0 .cone false (0)) (InternalStep.mk 382614 571041 0) $
    .split (unitState 5 128 382614 590283 0 .cone false (0)) (InternalStep.mk 363776 590207 0) $
    .split (unitState 5 127 363776 609045 0 .cone false (0)) (InternalStep.mk 345440 608672 0) $
    .split (unitState 5 126 345440 627008 0 .cone false (0)) (InternalStep.mk 327474 626836 0) $
    .split (unitState 5 125 327474 644802 0 .cone false (0)) (InternalStep.mk 309900 644718 0) $
    .split (unitState 5 124 309900 662292 0 .cone false (0)) (InternalStep.mk 292733 662211 0) $
    .split (unitState 5 123 292733 679378 0 .cone false (0)) (InternalStep.mk 276012 679120 0) $
    .split (unitState 5 122 276012 695841 0 .cone false (0)) (InternalStep.mk 259677 695619 0) $
    .split (unitState 5 121 259677 711954 0 .cone false (0)) (InternalStep.mk 243694 711878 0) $
    .split (unitState 5 120 243694 727861 0 .cone false (0)) (InternalStep.mk 228084 727823 0) $
    .split (unitState 5 119 228084 743433 0 .cone false (0)) (InternalStep.mk 212891 743234 0) $
    .split (unitState 5 118 212891 758427 0 .cone false (0)) (InternalStep.mk 198063 758249 0) $
    .split (unitState 5 117 198063 773077 0 .cone false (0)) (InternalStep.mk 183573 773003 0) $
    .split (unitState 5 116 183573 787493 0 .cone false (0)) (InternalStep.mk 169447 787396 0) $
    .split (unitState 5 115 169447 801522 0 .cone false (0)) (InternalStep.mk 155733 801188 0) $
    .split (unitState 5 114 155733 814902 0 .cone false (0)) (InternalStep.mk 142329 814712 0) $
    .split (unitState 5 113 142329 828116 0 .cone false (0)) (InternalStep.mk 129272 827900 0) $
    .split (unitState 5 112 129272 840957 0 .cone false (0)) (InternalStep.mk 116508 840906 0) $
    .split (unitState 5 111 116508 853670 0 .cone false (0)) (InternalStep.mk 104118 853440 0) $
    .split (unitState 5 110 104118 865830 0 .cone false (0)) (InternalStep.mk 92037 865656 0) $
    .split (unitState 5 109 92037 877737 0 .cone false (0)) (InternalStep.mk 80333 877327 0) $
    .split (unitState 5 108 80333 889031 0 .cone false (0)) (InternalStep.mk 68850 888981 0) $
    .split (unitState 5 107 68850 900464 0 .cone false (0)) (InternalStep.mk 57673 900415 0) $
    .split (unitState 5 106 57673 911592 0 .cone false (0)) (InternalStep.mk 46799 911534 0) $
    .split (unitState 5 105 46799 922408 0 .cone false (0)) (InternalStep.mk 36246 922248 0) $
    .split (unitState 5 104 36246 932801 0 .cone false (0)) (InternalStep.mk 25948 932779 0) $
    .split (unitState 5 103 25948 943077 0 .cone false (0)) (InternalStep.mk 15965 942934 0) $
    .split (unitState 5 102 15965 952917 0 .cone false (0)) (InternalStep.mk 6273 952727 0) $
    .terminal (unitState 5 101 6273 962419 0 .cone false (0)) (.paired 949773 0 12646)
  right :=
    .split (unitState 152 4 29590 948299 535 .tangent true (0)) (InternalStep.mk 1 120863 0) $
    .split (unitState 152 3 1 150452 535 .cone true (0)) (InternalStep.mk 0 3926 0) $
    .terminal (unitState 152 2 0 3927 0 .cone true (0)) .square

def root_152_979495 : RootRecord where
  key := ⟨5, 152, 979495⟩
  split := ⟨false, 948300, 31195, unitBlocks 540, (44), 0⟩
  left :=
    .split (unitState 5 151 948300 29575 540 .enhanced false (44)) (InternalStep.mk 917778 29286 0) $
    .split (unitState 5 150 917778 59808 540 .cone false (0)) (InternalStep.mk 888255 59514 0) $
    .split (unitState 5 149 888255 89037 0 .cone false (0)) (InternalStep.mk 858836 89027 0) $
    .split (unitState 5 148 858836 118446 0 .cone false (0)) (InternalStep.mk 830021 118323 0) $
    .split (unitState 5 147 830021 147138 0 .cone false (0)) (InternalStep.mk 801885 146574 0) $
    .split (unitState 5 146 801885 174710 0 .cone false (0)) (InternalStep.mk 774238 174430 0) $
    .split (unitState 5 145 774238 202077 0 .cone false (0)) (InternalStep.mk 747214 201519 0) $
    .split (unitState 5 144 747214 228543 0 .cone false (0)) (InternalStep.mk 720612 228476 0) $
    .split (unitState 5 143 720612 255078 0 .cone false (0)) (InternalStep.mk 694551 255000 0) $
    .split (unitState 5 142 694551 281061 0 .cone false (0)) (InternalStep.mk 669033 280935 0) $
    .split (unitState 5 141 669033 306453 0 .cone false (0)) (InternalStep.mk 644088 306131 0) $
    .split (unitState 5 140 644088 331076 0 .cone false (0)) (InternalStep.mk 619598 330998 0) $
    .split (unitState 5 139 619598 355488 0 .cone false (0)) (InternalStep.mk 595615 355419 0) $
    .split (unitState 5 138 595615 379402 0 .cone false (0)) (InternalStep.mk 572148 379278 0) $
    .split (unitState 5 137 572148 402745 0 .cone false (0)) (InternalStep.mk 549233 402395 0) $
    .split (unitState 5 136 549233 425310 0 .cone false (0)) (InternalStep.mk 526728 425270 0) $
    .split (unitState 5 135 526728 447775 0 .cone false (0)) (InternalStep.mk 504792 447386 0) $
    .split (unitState 5 134 504792 469322 0 .cone false (0)) (InternalStep.mk 483271 469168 0) $
    .split (unitState 5 133 483271 490689 0 .cone false (0)) (InternalStep.mk 462308 490175 0) $
    .split (unitState 5 132 462308 511138 0 .cone false (0)) (InternalStep.mk 441705 511023 0) $
    .split (unitState 5 131 441705 531626 0 .cone false (0)) (InternalStep.mk 421558 531502 0) $
    .split (unitState 5 130 421558 551649 0 .cone false (0)) (InternalStep.mk 401856 551533 0) $
    .split (unitState 5 129 401856 571235 0 .cone false (0)) (InternalStep.mk 382614 571041 0) $
    .split (unitState 5 128 382614 590283 0 .cone false (0)) (InternalStep.mk 363776 590207 0) $
    .split (unitState 5 127 363776 609045 0 .cone false (0)) (InternalStep.mk 345440 608672 0) $
    .split (unitState 5 126 345440 627008 0 .cone false (0)) (InternalStep.mk 327474 626836 0) $
    .split (unitState 5 125 327474 644802 0 .cone false (0)) (InternalStep.mk 309900 644718 0) $
    .split (unitState 5 124 309900 662292 0 .cone false (0)) (InternalStep.mk 292733 662211 0) $
    .split (unitState 5 123 292733 679378 0 .cone false (0)) (InternalStep.mk 276012 679120 0) $
    .split (unitState 5 122 276012 695841 0 .cone false (0)) (InternalStep.mk 259677 695619 0) $
    .split (unitState 5 121 259677 711954 0 .cone false (0)) (InternalStep.mk 243694 711878 0) $
    .split (unitState 5 120 243694 727861 0 .cone false (0)) (InternalStep.mk 228084 727823 0) $
    .split (unitState 5 119 228084 743433 0 .cone false (0)) (InternalStep.mk 212891 743234 0) $
    .split (unitState 5 118 212891 758427 0 .cone false (0)) (InternalStep.mk 198063 758249 0) $
    .split (unitState 5 117 198063 773077 0 .cone false (0)) (InternalStep.mk 183573 773003 0) $
    .split (unitState 5 116 183573 787493 0 .cone false (0)) (InternalStep.mk 169447 787396 0) $
    .split (unitState 5 115 169447 801522 0 .cone false (0)) (InternalStep.mk 155733 801188 0) $
    .split (unitState 5 114 155733 814902 0 .cone false (0)) (InternalStep.mk 142329 814712 0) $
    .split (unitState 5 113 142329 828116 0 .cone false (0)) (InternalStep.mk 129272 827900 0) $
    .split (unitState 5 112 129272 840957 0 .cone false (0)) (InternalStep.mk 116508 840906 0) $
    .split (unitState 5 111 116508 853670 0 .cone false (0)) (InternalStep.mk 104118 853440 0) $
    .split (unitState 5 110 104118 865830 0 .cone false (0)) (InternalStep.mk 92037 865656 0) $
    .split (unitState 5 109 92037 877737 0 .cone false (0)) (InternalStep.mk 80333 877327 0) $
    .split (unitState 5 108 80333 889031 0 .cone false (0)) (InternalStep.mk 68850 888981 0) $
    .split (unitState 5 107 68850 900464 0 .cone false (0)) (InternalStep.mk 57673 900415 0) $
    .split (unitState 5 106 57673 911592 0 .cone false (0)) (InternalStep.mk 46799 911534 0) $
    .split (unitState 5 105 46799 922408 0 .cone false (0)) (InternalStep.mk 36246 922248 0) $
    .split (unitState 5 104 36246 932801 0 .cone false (0)) (InternalStep.mk 25948 932779 0) $
    .split (unitState 5 103 25948 943077 0 .cone false (0)) (InternalStep.mk 15965 942934 0) $
    .split (unitState 5 102 15965 952917 0 .cone false (0)) (InternalStep.mk 6273 952727 0) $
    .terminal (unitState 5 101 6273 962419 0 .cone false (0)) (.paired 949773 0 12646)
  right :=
    .split (unitState 152 4 29575 948300 540 .tangent true (0)) (InternalStep.mk 1 120863 0) $
    .split (unitState 152 3 1 150437 540 .cone true (0)) (InternalStep.mk 0 3926 0) $
    .terminal (unitState 152 2 0 3927 0 .cone true (0)) .square

def root_153_1004902 : RootRecord where
  key := ⟨5, 153, 1004902⟩
  split := ⟨false, 973101, 31801, unitBlocks 183, (-54), 0⟩
  left :=
    .split (unitState 5 152 973101 31252 183 .enhanced false (-54)) (InternalStep.mk 941944 31105 0) $
    .split (unitState 5 151 941944 62262 183 .cone false (0)) (InternalStep.mk 911587 61862 0) $
    .split (unitState 5 150 911587 92219 0 .cone false (0)) (InternalStep.mk 881655 91929 0) $
    .split (unitState 5 149 881655 121861 0 .cone false (0)) (InternalStep.mk 852280 121675 0) $
    .split (unitState 5 148 852280 151050 0 .cone false (0)) (InternalStep.mk 823435 151045 0) $
    .split (unitState 5 147 823435 179890 0 .cone false (0)) (InternalStep.mk 795270 179440 0) $
    .split (unitState 5 146 795270 207605 0 .cone false (0)) (InternalStep.mk 767595 207435 0) $
    .split (unitState 5 145 767595 235110 0 .cone false (0)) (InternalStep.mk 740544 234658 0) $
    .split (unitState 5 144 740544 261709 0 .cone false (0)) (InternalStep.mk 713952 261601 0) $
    .split (unitState 5 143 713952 288193 0 .cone false (0)) (InternalStep.mk 687973 287788 0) $
    .split (unitState 5 142 687973 313767 0 .cone false (0)) (InternalStep.mk 662430 313739 0) $
    .split (unitState 5 141 662430 339282 0 .cone false (0)) (InternalStep.mk 637461 339054 0) $
    .split (unitState 5 140 637461 364023 0 .cone false (0)) (InternalStep.mk 612983 363896 0) $
    .split (unitState 5 139 612983 388374 0 .cone false (0)) (InternalStep.mk 589082 387978 0) $
    .split (unitState 5 138 589082 411879 0 .cone false (0)) (InternalStep.mk 565593 411841 0) $
    .split (unitState 5 137 565593 435330 0 .cone false (0)) (InternalStep.mk 542657 435062 0) $
    .split (unitState 5 136 542657 457998 0 .cone false (0)) (InternalStep.mk 520166 457901 0) $
    .split (unitState 5 135 520166 480392 0 .cone false (0)) (InternalStep.mk 498177 480212 0) $
    .split (unitState 5 134 498177 502201 0 .cone false (0)) (InternalStep.mk 476638 502117 0) $
    .split (unitState 5 133 476638 523656 0 .cone false (0)) (InternalStep.mk 455658 523208 0) $
    .split (unitState 5 132 455658 544188 0 .cone false (0)) (InternalStep.mk 435039 544135 0) $
    .split (unitState 5 131 435039 564754 0 .cone false (0)) (InternalStep.mk 414877 564688 0) $
    .split (unitState 5 130 414877 584850 0 .cone false (0)) (InternalStep.mk 395161 584788 0) $
    .split (unitState 5 129 395161 604504 0 .cone false (0)) (InternalStep.mk 375906 604360 0) $
    .split (unitState 5 128 375906 623615 0 .cone false (0)) (InternalStep.mk 357056 623585 0) $
    .split (unitState 5 127 357056 642435 0 .cone false (0)) (InternalStep.mk 338709 642104 0) $
    .split (unitState 5 126 338709 660451 0 .cone false (0)) (InternalStep.mk 320733 660317 0) $
    .split (unitState 5 125 320733 678293 0 .cone false (0)) (InternalStep.mk 303150 678243 0) $
    .split (unitState 5 124 303150 695826 0 .cone false (0)) (InternalStep.mk 285975 695775 0) $
    .split (unitState 5 123 285975 712950 0 .cone false (0)) (InternalStep.mk 269247 712718 0) $
    .split (unitState 5 122 269247 729446 0 .cone false (0)) (InternalStep.mk 252906 729246 0) $
    .split (unitState 5 121 252906 745587 0 .cone false (0)) (InternalStep.mk 236918 745529 0) $
    .split (unitState 5 120 236918 761517 0 .cone false (0)) (InternalStep.mk 221304 761493 0) $
    .split (unitState 5 119 221304 777107 0 .cone false (0)) (InternalStep.mk 206108 776918 0) $
    .split (unitState 5 118 206108 792114 0 .cone false (0)) (InternalStep.mk 191278 791942 0) $
    .split (unitState 5 117 191278 806772 0 .cone false (0)) (InternalStep.mk 176787 806700 0) $
    .split (unitState 5 116 176787 821191 0 .cone false (0)) (InternalStep.mk 162661 821092 0) $
    .split (unitState 5 115 162661 835218 0 .cone false (0)) (InternalStep.mk 148948 834878 0) $
    .split (unitState 5 114 148948 848591 0 .cone false (0)) (InternalStep.mk 135546 848391 0) $
    .split (unitState 5 113 135546 861793 0 .cone false (0)) (InternalStep.mk 122492 861563 0) $
    .split (unitState 5 112 122492 874617 0 .cone false (0)) (InternalStep.mk 109732 874548 0) $
    .split (unitState 5 111 109732 887308 0 .cone false (0)) (InternalStep.mk 97347 887056 0) $
    .split (unitState 5 110 97347 899441 0 .cone false (0)) (InternalStep.mk 85272 899241 0) $
    .split (unitState 5 109 85272 911316 0 .cone false (0)) (InternalStep.mk 73466 911308 0) $
    .split (unitState 5 108 73466 923114 0 .cone false (0)) (InternalStep.mk 61992 923026 0) $
    .split (unitState 5 107 61992 934500 0 .cone false (0)) (InternalStep.mk 50825 934409 0) $
    .split (unitState 5 106 50825 945576 0 .cone false (0)) (InternalStep.mk 39962 945472 0) $
    .split (unitState 5 105 39962 956335 0 .cone false (0)) (InternalStep.mk 29421 956125 0) $
    .split (unitState 5 104 29421 966666 0 .cone false (0)) (InternalStep.mk 19136 966590 0) $
    .split (unitState 5 103 19136 976875 0 .cone false (0)) (InternalStep.mk 9167 976674 0) $
    .terminal (unitState 5 102 9167 986643 0 .cone false (0)) (.paired 984371 0 2272)
  right :=
    .split (unitState 153 4 31252 973101 183 .tangent true (0)) (InternalStep.mk 1 123240 0) $
    .split (unitState 153 3 1 154491 183 .cone true (0)) (InternalStep.mk 1 3876 0) $
    .terminal (unitState 153 2 1 3876 0 .cone true (0)) .square

def root_153_1004903 : RootRecord where
  key := ⟨5, 153, 1004903⟩
  split := ⟨false, 973102, 31801, unitBlocks 188, (712), 0⟩
  left :=
    .split (unitState 5 152 973102 31237 188 .enhanced false (712)) (InternalStep.mk 941944 31089 0) $
    .split (unitState 5 151 941944 62247 188 .cone false (0)) (InternalStep.mk 911587 61862 0) $
    .split (unitState 5 150 911587 92219 0 .cone false (0)) (InternalStep.mk 881655 91929 0) $
    .split (unitState 5 149 881655 121861 0 .cone false (0)) (InternalStep.mk 852280 121675 0) $
    .split (unitState 5 148 852280 151050 0 .cone false (0)) (InternalStep.mk 823435 151045 0) $
    .split (unitState 5 147 823435 179890 0 .cone false (0)) (InternalStep.mk 795270 179440 0) $
    .split (unitState 5 146 795270 207605 0 .cone false (0)) (InternalStep.mk 767595 207435 0) $
    .split (unitState 5 145 767595 235110 0 .cone false (0)) (InternalStep.mk 740544 234658 0) $
    .split (unitState 5 144 740544 261709 0 .cone false (0)) (InternalStep.mk 713952 261601 0) $
    .split (unitState 5 143 713952 288193 0 .cone false (0)) (InternalStep.mk 687973 287788 0) $
    .split (unitState 5 142 687973 313767 0 .cone false (0)) (InternalStep.mk 662430 313739 0) $
    .split (unitState 5 141 662430 339282 0 .cone false (0)) (InternalStep.mk 637461 339054 0) $
    .split (unitState 5 140 637461 364023 0 .cone false (0)) (InternalStep.mk 612983 363896 0) $
    .split (unitState 5 139 612983 388374 0 .cone false (0)) (InternalStep.mk 589082 387978 0) $
    .split (unitState 5 138 589082 411879 0 .cone false (0)) (InternalStep.mk 565593 411841 0) $
    .split (unitState 5 137 565593 435330 0 .cone false (0)) (InternalStep.mk 542657 435062 0) $
    .split (unitState 5 136 542657 457998 0 .cone false (0)) (InternalStep.mk 520166 457901 0) $
    .split (unitState 5 135 520166 480392 0 .cone false (0)) (InternalStep.mk 498177 480212 0) $
    .split (unitState 5 134 498177 502201 0 .cone false (0)) (InternalStep.mk 476638 502117 0) $
    .split (unitState 5 133 476638 523656 0 .cone false (0)) (InternalStep.mk 455658 523208 0) $
    .split (unitState 5 132 455658 544188 0 .cone false (0)) (InternalStep.mk 435039 544135 0) $
    .split (unitState 5 131 435039 564754 0 .cone false (0)) (InternalStep.mk 414877 564688 0) $
    .split (unitState 5 130 414877 584850 0 .cone false (0)) (InternalStep.mk 395161 584788 0) $
    .split (unitState 5 129 395161 604504 0 .cone false (0)) (InternalStep.mk 375906 604360 0) $
    .split (unitState 5 128 375906 623615 0 .cone false (0)) (InternalStep.mk 357056 623585 0) $
    .split (unitState 5 127 357056 642435 0 .cone false (0)) (InternalStep.mk 338709 642104 0) $
    .split (unitState 5 126 338709 660451 0 .cone false (0)) (InternalStep.mk 320733 660317 0) $
    .split (unitState 5 125 320733 678293 0 .cone false (0)) (InternalStep.mk 303150 678243 0) $
    .split (unitState 5 124 303150 695826 0 .cone false (0)) (InternalStep.mk 285975 695775 0) $
    .split (unitState 5 123 285975 712950 0 .cone false (0)) (InternalStep.mk 269247 712718 0) $
    .split (unitState 5 122 269247 729446 0 .cone false (0)) (InternalStep.mk 252906 729246 0) $
    .split (unitState 5 121 252906 745587 0 .cone false (0)) (InternalStep.mk 236918 745529 0) $
    .split (unitState 5 120 236918 761517 0 .cone false (0)) (InternalStep.mk 221304 761493 0) $
    .split (unitState 5 119 221304 777107 0 .cone false (0)) (InternalStep.mk 206108 776918 0) $
    .split (unitState 5 118 206108 792114 0 .cone false (0)) (InternalStep.mk 191278 791942 0) $
    .split (unitState 5 117 191278 806772 0 .cone false (0)) (InternalStep.mk 176787 806700 0) $
    .split (unitState 5 116 176787 821191 0 .cone false (0)) (InternalStep.mk 162661 821092 0) $
    .split (unitState 5 115 162661 835218 0 .cone false (0)) (InternalStep.mk 148948 834878 0) $
    .split (unitState 5 114 148948 848591 0 .cone false (0)) (InternalStep.mk 135546 848391 0) $
    .split (unitState 5 113 135546 861793 0 .cone false (0)) (InternalStep.mk 122492 861563 0) $
    .split (unitState 5 112 122492 874617 0 .cone false (0)) (InternalStep.mk 109732 874548 0) $
    .split (unitState 5 111 109732 887308 0 .cone false (0)) (InternalStep.mk 97347 887056 0) $
    .split (unitState 5 110 97347 899441 0 .cone false (0)) (InternalStep.mk 85272 899241 0) $
    .split (unitState 5 109 85272 911316 0 .cone false (0)) (InternalStep.mk 73466 911308 0) $
    .split (unitState 5 108 73466 923114 0 .cone false (0)) (InternalStep.mk 61992 923026 0) $
    .split (unitState 5 107 61992 934500 0 .cone false (0)) (InternalStep.mk 50825 934409 0) $
    .split (unitState 5 106 50825 945576 0 .cone false (0)) (InternalStep.mk 39962 945472 0) $
    .split (unitState 5 105 39962 956335 0 .cone false (0)) (InternalStep.mk 29421 956125 0) $
    .split (unitState 5 104 29421 966666 0 .cone false (0)) (InternalStep.mk 19136 966590 0) $
    .split (unitState 5 103 19136 976875 0 .cone false (0)) (InternalStep.mk 9167 976674 0) $
    .terminal (unitState 5 102 9167 986643 0 .cone false (0)) (.paired 984371 0 2272)
  right :=
    .split (unitState 153 4 31237 973102 188 .tangent true (0)) (InternalStep.mk 1 123240 0) $
    .split (unitState 153 3 1 154476 188 .cone true (0)) (InternalStep.mk 1 3876 0) $
    .terminal (unitState 153 2 1 3876 0 .cone true (0)) .square

def root_154_1030800 : RootRecord where
  key := ⟨5, 154, 1030800⟩
  split := ⟨false, 998384, 32416, unitBlocks 547, (-231), 0⟩
  left :=
    .split (unitState 5 153 998384 30775 547 .enhanced false (-231)) (InternalStep.mk 966654 30498 0) $
    .split (unitState 5 152 966654 62228 547 .cone false (0)) (InternalStep.mk 935902 62110 0) $
    .split (unitState 5 151 935902 92862 0 .cone false (0)) (InternalStep.mk 905396 92504 0) $
    .split (unitState 5 150 905396 123010 0 .cone false (0)) (InternalStep.mk 875430 122854 0) $
    .split (unitState 5 149 875430 152820 0 .cone false (0)) (InternalStep.mk 846022 152764 0) $
    .split (unitState 5 148 846022 182172 0 .cone false (0)) (InternalStep.mk 817182 182146 0) $
    .split (unitState 5 147 817182 210986 0 .cone false (0)) (InternalStep.mk 788949 210805 0) $
    .split (unitState 5 146 788949 239038 0 .cone false (0)) (InternalStep.mk 761244 238986 0) $
    .split (unitState 5 145 761244 266691 0 .cone false (0)) (InternalStep.mk 734164 266353 0) $
    .split (unitState 5 144 734164 293433 0 .cone false (0)) (InternalStep.mk 707580 293292 0) $
    .split (unitState 5 143 707580 319876 0 .cone false (0)) (InternalStep.mk 681538 319720 0) $
    .split (unitState 5 142 681538 345762 0 .cone false (0)) (InternalStep.mk 656040 345554 0) $
    .split (unitState 5 141 656040 371052 0 .cone false (0)) (InternalStep.mk 631116 370644 0) $
    .split (unitState 5 140 631116 395568 0 .cone false (0)) (InternalStep.mk 606613 395539 0) $
    .split (unitState 5 139 606613 420042 0 .cone false (0)) (InternalStep.mk 582688 419740 0) $
    .split (unitState 5 138 582688 443665 0 .cone false (0)) (InternalStep.mk 559245 443443 0) $
    .split (unitState 5 137 559245 466886 0 .cone false (0)) (InternalStep.mk 536355 466434 0) $
    .split (unitState 5 136 536355 489324 0 .cone false (0)) (InternalStep.mk 513842 489313 0) $
    .split (unitState 5 135 513842 511826 0 .cone false (0)) (InternalStep.mk 491832 511728 0) $
    .split (unitState 5 134 491832 533738 0 .cone false (0)) (InternalStep.mk 470273 533732 0) $
    .split (unitState 5 133 470273 555291 0 .cone false (0)) (InternalStep.mk 449274 554917 0) $
    .split (unitState 5 132 449274 575916 0 .cone false (0)) (InternalStep.mk 428670 575802 0) $
    .split (unitState 5 131 428670 596406 0 .cone false (0)) (InternalStep.mk 408589 596017 0) $
    .split (unitState 5 130 408589 616098 0 .cone false (0)) (InternalStep.mk 388921 615844 0) $
    .split (unitState 5 129 388921 635512 0 .cone false (0)) (InternalStep.mk 369714 635176 0) $
    .split (unitState 5 128 369714 654383 0 .cone false (0)) (InternalStep.mk 350880 654288 0) $
    .split (unitState 5 127 350880 673122 0 .cone false (0)) (InternalStep.mk 332486 672976 0) $
    .split (unitState 5 126 332486 691370 0 .cone false (0)) (InternalStep.mk 314496 691290 0) $
    .split (unitState 5 125 314496 709280 0 .cone false (0)) (InternalStep.mk 296900 709280 0) $
    .split (unitState 5 124 296900 726876 0 .cone false (0)) (InternalStep.mk 279713 726871 0) $
    .split (unitState 5 123 279713 744058 0 .cone false (0)) (InternalStep.mk 262974 743868 0) $
    .split (unitState 5 122 262974 760607 0 .cone false (0)) (InternalStep.mk 246623 760445 0) $
    .split (unitState 5 121 246623 776796 0 .cone false (0)) (InternalStep.mk 230626 776772 0) $
    .split (unitState 5 120 230626 792769 0 .cone false (0)) (InternalStep.mk 215034 792656 0) $
    .split (unitState 5 119 215034 808248 0 .cone false (0)) (InternalStep.mk 199801 808204 0) $
    .split (unitState 5 118 199801 823437 0 .cone false (0)) (InternalStep.mk 184965 823287 0) $
    .split (unitState 5 117 184965 838123 0 .cone false (0)) (InternalStep.mk 170469 838069 0) $
    .split (unitState 5 116 170469 852565 0 .cone false (0)) (InternalStep.mk 156339 852480 0) $
    .split (unitState 5 115 156339 866610 0 .cone false (0)) (InternalStep.mk 142623 866280 0) $
    .split (unitState 5 114 142623 879996 0 .cone false (0)) (InternalStep.mk 129219 879802 0) $
    .split (unitState 5 113 129219 893206 0 .cone false (0)) (InternalStep.mk 116164 892978 0) $
    .split (unitState 5 112 116164 906033 0 .cone false (0)) (InternalStep.mk 103404 905962 0) $
    .split (unitState 5 111 103404 918722 0 .cone false (0)) (InternalStep.mk 91020 918464 0) $
    .split (unitState 5 110 91020 930848 0 .cone false (0)) (InternalStep.mk 78947 930638 0) $
    .split (unitState 5 109 78947 942711 0 .cone false (0)) (InternalStep.mk 67144 942689 0) $
    .split (unitState 5 108 67144 954492 0 .cone false (0)) (InternalStep.mk 55674 954386 0) $
    .split (unitState 5 107 55674 965856 0 .cone false (0)) (InternalStep.mk 44512 965743 0) $
    .split (unitState 5 106 44512 976905 0 .cone false (0)) (InternalStep.mk 33655 976775 0) $
    .split (unitState 5 105 33655 987632 0 .cone false (0)) (InternalStep.mk 23121 987392 0) $
    .split (unitState 5 104 23121 997926 0 .cone false (0)) (InternalStep.mk 12818 997919 0) $
    .split (unitState 5 103 12818 1008222 0 .cone false (0)) (InternalStep.mk 2884 1007880 0) $
    .terminal (unitState 5 102 2884 1017814 0 .cone false (0)) (.paired 990654 0 27160)
  right :=
    .split (unitState 154 4 30775 998384 547 .tangent true (0)) (InternalStep.mk 2 125532 0) $
    .split (unitState 154 3 2 156305 547 .cone true (0)) (InternalStep.mk 0 4028 0) $
    .terminal (unitState 154 2 0 4030 0 .cone true (0)) .square

def root_154_1030801 : RootRecord where
  key := ⟨5, 154, 1030801⟩
  split := ⟨false, 998385, 32416, unitBlocks 552, (540), 0⟩
  left :=
    .split (unitState 5 153 998385 30760 552 .enhanced false (540)) (InternalStep.mk 966654 30482 0) $
    .split (unitState 5 152 966654 62213 552 .cone false (0)) (InternalStep.mk 935902 62110 0) $
    .split (unitState 5 151 935902 92862 0 .cone false (0)) (InternalStep.mk 905396 92504 0) $
    .split (unitState 5 150 905396 123010 0 .cone false (0)) (InternalStep.mk 875430 122854 0) $
    .split (unitState 5 149 875430 152820 0 .cone false (0)) (InternalStep.mk 846022 152764 0) $
    .split (unitState 5 148 846022 182172 0 .cone false (0)) (InternalStep.mk 817182 182146 0) $
    .split (unitState 5 147 817182 210986 0 .cone false (0)) (InternalStep.mk 788949 210805 0) $
    .split (unitState 5 146 788949 239038 0 .cone false (0)) (InternalStep.mk 761244 238986 0) $
    .split (unitState 5 145 761244 266691 0 .cone false (0)) (InternalStep.mk 734164 266353 0) $
    .split (unitState 5 144 734164 293433 0 .cone false (0)) (InternalStep.mk 707580 293292 0) $
    .split (unitState 5 143 707580 319876 0 .cone false (0)) (InternalStep.mk 681538 319720 0) $
    .split (unitState 5 142 681538 345762 0 .cone false (0)) (InternalStep.mk 656040 345554 0) $
    .split (unitState 5 141 656040 371052 0 .cone false (0)) (InternalStep.mk 631116 370644 0) $
    .split (unitState 5 140 631116 395568 0 .cone false (0)) (InternalStep.mk 606613 395539 0) $
    .split (unitState 5 139 606613 420042 0 .cone false (0)) (InternalStep.mk 582688 419740 0) $
    .split (unitState 5 138 582688 443665 0 .cone false (0)) (InternalStep.mk 559245 443443 0) $
    .split (unitState 5 137 559245 466886 0 .cone false (0)) (InternalStep.mk 536355 466434 0) $
    .split (unitState 5 136 536355 489324 0 .cone false (0)) (InternalStep.mk 513842 489313 0) $
    .split (unitState 5 135 513842 511826 0 .cone false (0)) (InternalStep.mk 491832 511728 0) $
    .split (unitState 5 134 491832 533738 0 .cone false (0)) (InternalStep.mk 470273 533732 0) $
    .split (unitState 5 133 470273 555291 0 .cone false (0)) (InternalStep.mk 449274 554917 0) $
    .split (unitState 5 132 449274 575916 0 .cone false (0)) (InternalStep.mk 428670 575802 0) $
    .split (unitState 5 131 428670 596406 0 .cone false (0)) (InternalStep.mk 408589 596017 0) $
    .split (unitState 5 130 408589 616098 0 .cone false (0)) (InternalStep.mk 388921 615844 0) $
    .split (unitState 5 129 388921 635512 0 .cone false (0)) (InternalStep.mk 369714 635176 0) $
    .split (unitState 5 128 369714 654383 0 .cone false (0)) (InternalStep.mk 350880 654288 0) $
    .split (unitState 5 127 350880 673122 0 .cone false (0)) (InternalStep.mk 332486 672976 0) $
    .split (unitState 5 126 332486 691370 0 .cone false (0)) (InternalStep.mk 314496 691290 0) $
    .split (unitState 5 125 314496 709280 0 .cone false (0)) (InternalStep.mk 296900 709280 0) $
    .split (unitState 5 124 296900 726876 0 .cone false (0)) (InternalStep.mk 279713 726871 0) $
    .split (unitState 5 123 279713 744058 0 .cone false (0)) (InternalStep.mk 262974 743868 0) $
    .split (unitState 5 122 262974 760607 0 .cone false (0)) (InternalStep.mk 246623 760445 0) $
    .split (unitState 5 121 246623 776796 0 .cone false (0)) (InternalStep.mk 230626 776772 0) $
    .split (unitState 5 120 230626 792769 0 .cone false (0)) (InternalStep.mk 215034 792656 0) $
    .split (unitState 5 119 215034 808248 0 .cone false (0)) (InternalStep.mk 199801 808204 0) $
    .split (unitState 5 118 199801 823437 0 .cone false (0)) (InternalStep.mk 184965 823287 0) $
    .split (unitState 5 117 184965 838123 0 .cone false (0)) (InternalStep.mk 170469 838069 0) $
    .split (unitState 5 116 170469 852565 0 .cone false (0)) (InternalStep.mk 156339 852480 0) $
    .split (unitState 5 115 156339 866610 0 .cone false (0)) (InternalStep.mk 142623 866280 0) $
    .split (unitState 5 114 142623 879996 0 .cone false (0)) (InternalStep.mk 129219 879802 0) $
    .split (unitState 5 113 129219 893206 0 .cone false (0)) (InternalStep.mk 116164 892978 0) $
    .split (unitState 5 112 116164 906033 0 .cone false (0)) (InternalStep.mk 103404 905962 0) $
    .split (unitState 5 111 103404 918722 0 .cone false (0)) (InternalStep.mk 91020 918464 0) $
    .split (unitState 5 110 91020 930848 0 .cone false (0)) (InternalStep.mk 78947 930638 0) $
    .split (unitState 5 109 78947 942711 0 .cone false (0)) (InternalStep.mk 67144 942689 0) $
    .split (unitState 5 108 67144 954492 0 .cone false (0)) (InternalStep.mk 55674 954386 0) $
    .split (unitState 5 107 55674 965856 0 .cone false (0)) (InternalStep.mk 44512 965743 0) $
    .split (unitState 5 106 44512 976905 0 .cone false (0)) (InternalStep.mk 33655 976775 0) $
    .split (unitState 5 105 33655 987632 0 .cone false (0)) (InternalStep.mk 23121 987392 0) $
    .split (unitState 5 104 23121 997926 0 .cone false (0)) (InternalStep.mk 12818 997919 0) $
    .split (unitState 5 103 12818 1008222 0 .cone false (0)) (InternalStep.mk 2884 1007880 0) $
    .terminal (unitState 5 102 2884 1017814 0 .cone false (0)) (.paired 990654 0 27160)
  right :=
    .split (unitState 154 4 30760 998385 552 .tangent true (0)) (InternalStep.mk 2 125532 0) $
    .split (unitState 154 3 2 156290 552 .cone true (0)) (InternalStep.mk 0 4028 0) $
    .terminal (unitState 154 2 0 4030 0 .cone true (0)) .square

def root_155_1057195 : RootRecord where
  key := ⟨5, 155, 1057195⟩
  split := ⟨false, 1024157, 33038, unitBlocks 382, (-712), 0⟩
  left :=
    .split (unitState 5 154 1024157 31892 382 .enhanced false (-712)) (InternalStep.mk 991760 31826 0) $
    .split (unitState 5 153 991760 64223 382 .cone false (0)) (InternalStep.mk 960381 63691 0) $
    .split (unitState 5 152 960381 95070 0 .cone false (0)) (InternalStep.mk 929214 94959 0) $
    .split (unitState 5 151 929214 126126 0 .cone false (0)) (InternalStep.mk 898752 125592 0) $
    .split (unitState 5 150 898752 156054 0 .cone false (0)) (InternalStep.mk 868755 156020 0) $
    .split (unitState 5 149 868755 186017 0 .cone false (0)) (InternalStep.mk 839466 185487 0) $
    .split (unitState 5 148 839466 214776 0 .cone false (0)) (InternalStep.mk 810633 214721 0) $
    .split (unitState 5 147 810633 243554 0 .cone false (0)) (InternalStep.mk 782481 243050 0) $
    .split (unitState 5 146 782481 271202 0 .cone false (0)) (InternalStep.mk 754820 270974 0) $
    .split (unitState 5 145 754820 298635 0 .cone false (0)) (InternalStep.mk 727784 298121 0) $
    .split (unitState 5 144 727784 325157 0 .cone false (0)) (InternalStep.mk 701172 325126 0) $
    .split (unitState 5 143 701172 351738 0 .cone false (0)) (InternalStep.mk 675103 351688 0) $
    .split (unitState 5 142 675103 377757 0 .cone false (0)) (InternalStep.mk 649579 377651 0) $
    .split (unitState 5 141 649579 403175 0 .cone false (0)) (InternalStep.mk 624630 402865 0) $
    .split (unitState 5 140 624630 427814 0 .cone false (0)) (InternalStep.mk 600138 427740 0) $
    .split (unitState 5 139 600138 452232 0 .cone false (0)) (InternalStep.mk 576155 452159 0) $
    .split (unitState 5 138 576155 476142 0 .cone false (0)) (InternalStep.mk 552690 476006 0) $
    .split (unitState 5 137 552690 499471 0 .cone false (0)) (InternalStep.mk 529779 499101 0) $
    .split (unitState 5 136 529779 522012 0 .cone false (0)) (InternalStep.mk 507280 521944 0) $
    .split (unitState 5 135 507280 544443 0 .cone false (0)) (InternalStep.mk 485352 544018 0) $
    .split (unitState 5 134 485352 565946 0 .cone false (0)) (InternalStep.mk 463841 565748 0) $
    .split (unitState 5 133 463841 587259 0 .cone false (0)) (InternalStep.mk 442757 587221 0) $
    .split (unitState 5 132 442757 608305 0 .cone false (0)) (InternalStep.mk 422136 608257 0) $
    .split (unitState 5 131 422136 628878 0 .cone false (0)) (InternalStep.mk 402039 628551 0) $
    .split (unitState 5 130 402039 648648 0 .cone false (0)) (InternalStep.mk 382356 648452 0) $
    .split (unitState 5 129 382356 668135 0 .cone false (0)) (InternalStep.mk 363135 667853 0) $
    .split (unitState 5 128 363135 687074 0 .cone false (0)) (InternalStep.mk 344288 687029 0) $
    .split (unitState 5 127 344288 705876 0 .cone false (0)) (InternalStep.mk 325882 705776 0) $
    .split (unitState 5 126 325882 724182 0 .cone false (0)) (InternalStep.mk 307881 724144 0) $
    .split (unitState 5 125 307881 742145 0 .cone false (0)) (InternalStep.mk 290400 741687 0) $
    .split (unitState 5 124 290400 759168 0 .cone false (0)) (InternalStep.mk 273234 759078 0) $
    .split (unitState 5 123 273234 776244 0 .cone false (0)) (InternalStep.mk 256455 776211 0) $
    .split (unitState 5 122 256455 792990 0 .cone false (0)) (InternalStep.mk 240096 792858 0) $
    .split (unitState 5 121 240096 809217 0 .cone false (0)) (InternalStep.mk 224213 808739 0) $
    .split (unitState 5 120 224213 824622 0 .cone false (0)) (InternalStep.mk 208614 824535 0) $
    .split (unitState 5 119 208614 840134 0 .cone false (0)) (InternalStep.mk 193375 840112 0) $
    .split (unitState 5 118 193375 855351 0 .cone false (0)) (InternalStep.mk 178534 855219 0) $
    .split (unitState 5 117 178534 870060 0 .cone false (0)) (InternalStep.mk 164034 870020 0) $
    .split (unitState 5 116 164034 884520 0 .cone false (0)) (InternalStep.mk 149901 884445 0) $
    .split (unitState 5 115 149901 898578 0 .cone false (0)) (InternalStep.mk 136183 898254 0) $
    .split (unitState 5 114 136183 911972 0 .cone false (0)) (InternalStep.mk 122778 911780 0) $
    .split (unitState 5 113 122778 925185 0 .cone false (0)) (InternalStep.mk 109723 924955 0) $
    .split (unitState 5 112 109723 938010 0 .cone false (0)) (InternalStep.mk 96964 937933 0) $
    .split (unitState 5 111 96964 950692 0 .cone false (0)) (InternalStep.mk 84582 950424 0) $
    .split (unitState 5 110 84582 962806 0 .cone false (0)) (InternalStep.mk 72457 962800 0) $
    .split (unitState 5 109 72457 974925 0 .cone false (0)) (InternalStep.mk 60713 974667 0) $
    .split (unitState 5 108 60713 986411 0 .cone false (0)) (InternalStep.mk 49221 986390 0) $
    .split (unitState 5 107 49221 997882 0 .cone false (0)) (InternalStep.mk 38092 997636 0) $
    .split (unitState 5 106 38092 1008765 0 .cone false (0)) (InternalStep.mk 27242 1008605 0) $
    .split (unitState 5 105 27242 1019455 0 .cone false (0)) (InternalStep.mk 16716 1019181 0) $
    .split (unitState 5 104 16716 1029707 0 .cone false (0)) (InternalStep.mk 6422 1029662 0) $
    .terminal (unitState 5 103 6422 1039956 0 .cone false (0)) (.paired 1025700 0 14256)
  right :=
    .split (unitState 155 4 31892 1024157 382 .tangent true (0)) (InternalStep.mk 0 128201 0) $
    .split (unitState 155 3 0 160093 382 .cone true (0)) (InternalStep.mk 0 4082 0) $
    .terminal (unitState 155 2 0 4082 0 .cone true (0)) .square

def records19 : List RootRecord := [root_151_954573, root_152_979494, root_152_979495, root_153_1004902, root_153_1004903, root_154_1030800, root_154_1030801, root_155_1057195]

set_option maxHeartbeats 6000000 in
private theorem records19_checked_impl : records19.all RootRecord.degreeFiveChecked = true := by decide +kernel

theorem records19_checked : records19.all RootRecord.degreeFiveChecked = true := records19_checked_impl

end
end BDD.GeneralDegree.DegreeFive.Bridge
