module

public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Support

import all Mathlib.Data.List.Sort

namespace BDD.GeneralDegree.DegreeFive.Bridge

@[expose] public section
open UnitTransfer

set_option maxRecDepth 8192

def root_155_1057196 : RootRecord where
  key := ⟨5, 155, 1057196⟩
  split := ⟨false, 1024158, 33038, unitBlocks 387, (64), 0⟩
  left :=
    .split (unitState 5 154 1024158 31877 387 .enhanced false (64)) (InternalStep.mk 991760 31810 0) $
    .split (unitState 5 153 991760 64208 387 .cone false (0)) (InternalStep.mk 960381 63691 0) $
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
    .split (unitState 155 4 31877 1024158 387 .tangent true (0)) (InternalStep.mk 0 128201 0) $
    .split (unitState 155 3 0 160078 387 .cone true (0)) (InternalStep.mk 0 4082 0) $
    .terminal (unitState 155 2 0 4082 0 .cone true (0)) .square

def root_156_1084095 : RootRecord where
  key := ⟨5, 156, 1084095⟩
  split := ⟨false, 1050427, 33668, unitBlocks 275, (-197), 0⟩
  left :=
    .split (unitState 5 155 1050427 32843 275 .enhanced false (-197)) (InternalStep.mk 1017451 32601 0) $
    .split (unitState 5 154 1017451 65577 275 .cone false (0)) (InternalStep.mk 985292 65382 0) $
    .split (unitState 5 153 985292 97541 0 .cone false (0)) (InternalStep.mk 953496 97519 0) $
    .split (unitState 5 152 953496 129315 0 .cone false (0)) (InternalStep.mk 922336 129175 0) $
    .split (unitState 5 151 922336 160335 0 .cone false (0)) (InternalStep.mk 891806 160070 0) $
    .split (unitState 5 150 891806 190600 0 .cone false (0)) (InternalStep.mk 861855 190382 0) $
    .split (unitState 5 149 861855 220333 0 .cone false (0)) (InternalStep.mk 832463 220211 0) $
    .split (unitState 5 148 832463 249603 0 .cone false (0)) (InternalStep.mk 803640 249507 0) $
    .split (unitState 5 147 803640 278330 0 .cone false (0)) (InternalStep.mk 775425 278075 0) $
    .split (unitState 5 146 775425 306290 0 .cone false (0)) (InternalStep.mk 747739 306160 0) $
    .split (unitState 5 145 747739 333846 0 .cone false (0)) (InternalStep.mk 720679 333426 0) $
    .split (unitState 5 144 720679 360486 0 .cone false (0)) (InternalStep.mk 694080 360402 0) $
    .split (unitState 5 143 694080 387001 0 .cone false (0)) (InternalStep.mk 668096 386612 0) $
    .split (unitState 5 142 668096 412596 0 .cone false (0)) (InternalStep.mk 642550 412576 0) $
    .split (unitState 5 141 642550 438122 0 .cone false (0)) (InternalStep.mk 617580 437894 0) $
    .split (unitState 5 140 617580 462864 0 .cone false (0)) (InternalStep.mk 593103 462729 0) $
    .split (unitState 5 139 593103 487206 0 .cone false (0)) (InternalStep.mk 569205 486794 0) $
    .split (unitState 5 138 569205 510692 0 .cone false (0)) (InternalStep.mk 545721 510630 0) $
    .split (unitState 5 137 545721 534114 0 .cone false (0)) (InternalStep.mk 522792 533814 0) $
    .split (unitState 5 136 522792 556743 0 .cone false (0)) (InternalStep.mk 500276 556741 0) $
    .split (unitState 5 135 500276 579257 0 .cone false (0)) (InternalStep.mk 478332 578894 0) $
    .split (unitState 5 134 478332 600838 0 .cone false (0)) (InternalStep.mk 456806 600698 0) $
    .split (unitState 5 133 456806 622224 0 .cone false (0)) (InternalStep.mk 435841 621712 0) $
    .split (unitState 5 132 435841 642677 0 .cone false (0)) (InternalStep.mk 415239 642552 0) $
    .split (unitState 5 131 415239 663154 0 .cone false (0)) (InternalStep.mk 395096 663008 0) $
    .split (unitState 5 130 395096 683151 0 .cone false (0)) (InternalStep.mk 375401 683001 0) $
    .split (unitState 5 129 375401 702696 0 .cone false (0)) (InternalStep.mk 356169 702456 0) $
    .split (unitState 5 128 356169 721688 0 .cone false (0)) (InternalStep.mk 337312 721681 0) $
    .split (unitState 5 127 337312 740538 0 .cone false (0)) (InternalStep.mk 318897 740472 0) $
    .split (unitState 5 126 318897 758887 0 .cone false (0)) (InternalStep.mk 300888 758879 0) $
    .split (unitState 5 125 300888 776888 0 .cone false (0)) (InternalStep.mk 283400 776456 0) $
    .split (unitState 5 124 283400 793944 0 .cone false (0)) (InternalStep.mk 266228 793876 0) $
    .split (unitState 5 123 266228 811048 0 .cone false (0)) (InternalStep.mk 249444 811033 0) $
    .split (unitState 5 122 249444 827817 0 .cone false (0)) (InternalStep.mk 233081 827699 0) $
    .split (unitState 5 121 233081 844062 0 .cone false (0)) (InternalStep.mk 217195 843594 0) $
    .split (unitState 5 120 217195 859480 0 .cone false (0)) (InternalStep.mk 201594 859399 0) $
    .split (unitState 5 119 201594 875000 0 .cone false (0)) (InternalStep.mk 186354 874980 0) $
    .split (unitState 5 118 186354 890220 0 .cone false (0)) (InternalStep.mk 171513 890086 0) $
    .split (unitState 5 117 171513 904927 0 .cone false (0)) (InternalStep.mk 157014 904881 0) $
    .split (unitState 5 116 157014 919380 0 .cone false (0)) (InternalStep.mk 142883 919295 0) $
    .split (unitState 5 115 142883 933426 0 .cone false (0)) (InternalStep.mk 129168 933088 0) $
    .split (unitState 5 114 129168 946803 0 .cone false (0)) (InternalStep.mk 115767 946593 0) $
    .split (unitState 5 113 115767 959994 0 .cone false (0)) (InternalStep.mk 102717 959742 0) $
    .split (unitState 5 112 102717 972792 0 .cone false (0)) (InternalStep.mk 89964 972689 0) $
    .split (unitState 5 111 89964 985442 0 .cone false (0)) (InternalStep.mk 77589 985144 0) $
    .split (unitState 5 110 77589 997519 0 .cone false (0)) (InternalStep.mk 65472 997479 0) $
    .split (unitState 5 109 65472 1009596 0 .cone false (0)) (InternalStep.mk 53737 1009300 0) $
    .split (unitState 5 108 53737 1021035 0 .cone false (0)) (InternalStep.mk 42255 1020972 0) $
    .split (unitState 5 107 42255 1032454 0 .cone false (0)) (InternalStep.mk 31137 1032162 0) $
    .split (unitState 5 106 31137 1043280 0 .cone false (0)) (InternalStep.mk 20246 1043280 0) $
    .split (unitState 5 105 20246 1054171 0 .cone false (0)) (InternalStep.mk 9681 1054049 0) $
    .terminal (unitState 5 104 9681 1064614 0 .cone false (0)) (.paired 1062138 0 2476)
  right :=
    .split (unitState 156 4 32843 1050427 275 .tangent true (0)) (InternalStep.mk 3 130323 0) $
    .split (unitState 156 3 3 163163 275 .cone true (0)) (InternalStep.mk 1 4028 0) $
    .terminal (unitState 156 2 1 4030 0 .cone true (0)) .square

def root_156_1084096 : RootRecord where
  key := ⟨5, 156, 1084096⟩
  split := ⟨false, 1050428, 33668, unitBlocks 280, (584), 0⟩
  left :=
    .split (unitState 5 155 1050428 32828 280 .enhanced false (584)) (InternalStep.mk 1017451 32585 0) $
    .split (unitState 5 154 1017451 65562 280 .cone false (0)) (InternalStep.mk 985292 65382 0) $
    .split (unitState 5 153 985292 97541 0 .cone false (0)) (InternalStep.mk 953496 97519 0) $
    .split (unitState 5 152 953496 129315 0 .cone false (0)) (InternalStep.mk 922336 129175 0) $
    .split (unitState 5 151 922336 160335 0 .cone false (0)) (InternalStep.mk 891806 160070 0) $
    .split (unitState 5 150 891806 190600 0 .cone false (0)) (InternalStep.mk 861855 190382 0) $
    .split (unitState 5 149 861855 220333 0 .cone false (0)) (InternalStep.mk 832463 220211 0) $
    .split (unitState 5 148 832463 249603 0 .cone false (0)) (InternalStep.mk 803640 249507 0) $
    .split (unitState 5 147 803640 278330 0 .cone false (0)) (InternalStep.mk 775425 278075 0) $
    .split (unitState 5 146 775425 306290 0 .cone false (0)) (InternalStep.mk 747739 306160 0) $
    .split (unitState 5 145 747739 333846 0 .cone false (0)) (InternalStep.mk 720679 333426 0) $
    .split (unitState 5 144 720679 360486 0 .cone false (0)) (InternalStep.mk 694080 360402 0) $
    .split (unitState 5 143 694080 387001 0 .cone false (0)) (InternalStep.mk 668096 386612 0) $
    .split (unitState 5 142 668096 412596 0 .cone false (0)) (InternalStep.mk 642550 412576 0) $
    .split (unitState 5 141 642550 438122 0 .cone false (0)) (InternalStep.mk 617580 437894 0) $
    .split (unitState 5 140 617580 462864 0 .cone false (0)) (InternalStep.mk 593103 462729 0) $
    .split (unitState 5 139 593103 487206 0 .cone false (0)) (InternalStep.mk 569205 486794 0) $
    .split (unitState 5 138 569205 510692 0 .cone false (0)) (InternalStep.mk 545721 510630 0) $
    .split (unitState 5 137 545721 534114 0 .cone false (0)) (InternalStep.mk 522792 533814 0) $
    .split (unitState 5 136 522792 556743 0 .cone false (0)) (InternalStep.mk 500276 556741 0) $
    .split (unitState 5 135 500276 579257 0 .cone false (0)) (InternalStep.mk 478332 578894 0) $
    .split (unitState 5 134 478332 600838 0 .cone false (0)) (InternalStep.mk 456806 600698 0) $
    .split (unitState 5 133 456806 622224 0 .cone false (0)) (InternalStep.mk 435841 621712 0) $
    .split (unitState 5 132 435841 642677 0 .cone false (0)) (InternalStep.mk 415239 642552 0) $
    .split (unitState 5 131 415239 663154 0 .cone false (0)) (InternalStep.mk 395096 663008 0) $
    .split (unitState 5 130 395096 683151 0 .cone false (0)) (InternalStep.mk 375401 683001 0) $
    .split (unitState 5 129 375401 702696 0 .cone false (0)) (InternalStep.mk 356169 702456 0) $
    .split (unitState 5 128 356169 721688 0 .cone false (0)) (InternalStep.mk 337312 721681 0) $
    .split (unitState 5 127 337312 740538 0 .cone false (0)) (InternalStep.mk 318897 740472 0) $
    .split (unitState 5 126 318897 758887 0 .cone false (0)) (InternalStep.mk 300888 758879 0) $
    .split (unitState 5 125 300888 776888 0 .cone false (0)) (InternalStep.mk 283400 776456 0) $
    .split (unitState 5 124 283400 793944 0 .cone false (0)) (InternalStep.mk 266228 793876 0) $
    .split (unitState 5 123 266228 811048 0 .cone false (0)) (InternalStep.mk 249444 811033 0) $
    .split (unitState 5 122 249444 827817 0 .cone false (0)) (InternalStep.mk 233081 827699 0) $
    .split (unitState 5 121 233081 844062 0 .cone false (0)) (InternalStep.mk 217195 843594 0) $
    .split (unitState 5 120 217195 859480 0 .cone false (0)) (InternalStep.mk 201594 859399 0) $
    .split (unitState 5 119 201594 875000 0 .cone false (0)) (InternalStep.mk 186354 874980 0) $
    .split (unitState 5 118 186354 890220 0 .cone false (0)) (InternalStep.mk 171513 890086 0) $
    .split (unitState 5 117 171513 904927 0 .cone false (0)) (InternalStep.mk 157014 904881 0) $
    .split (unitState 5 116 157014 919380 0 .cone false (0)) (InternalStep.mk 142883 919295 0) $
    .split (unitState 5 115 142883 933426 0 .cone false (0)) (InternalStep.mk 129168 933088 0) $
    .split (unitState 5 114 129168 946803 0 .cone false (0)) (InternalStep.mk 115767 946593 0) $
    .split (unitState 5 113 115767 959994 0 .cone false (0)) (InternalStep.mk 102717 959742 0) $
    .split (unitState 5 112 102717 972792 0 .cone false (0)) (InternalStep.mk 89964 972689 0) $
    .split (unitState 5 111 89964 985442 0 .cone false (0)) (InternalStep.mk 77589 985144 0) $
    .split (unitState 5 110 77589 997519 0 .cone false (0)) (InternalStep.mk 65472 997479 0) $
    .split (unitState 5 109 65472 1009596 0 .cone false (0)) (InternalStep.mk 53737 1009300 0) $
    .split (unitState 5 108 53737 1021035 0 .cone false (0)) (InternalStep.mk 42255 1020972 0) $
    .split (unitState 5 107 42255 1032454 0 .cone false (0)) (InternalStep.mk 31137 1032162 0) $
    .split (unitState 5 106 31137 1043280 0 .cone false (0)) (InternalStep.mk 20246 1043280 0) $
    .split (unitState 5 105 20246 1054171 0 .cone false (0)) (InternalStep.mk 9681 1054049 0) $
    .terminal (unitState 5 104 9681 1064614 0 .cone false (0)) (.paired 1062138 0 2476)
  right :=
    .split (unitState 156 4 32828 1050428 280 .tangent true (0)) (InternalStep.mk 3 130323 0) $
    .split (unitState 156 3 3 163148 280 .cone true (0)) (InternalStep.mk 1 4028 0) $
    .terminal (unitState 156 2 1 4030 0 .cone true (0)) .square

def root_157_1111504 : RootRecord where
  key := ⟨5, 157, 1111504⟩
  split := ⟨false, 1077198, 34306, unitBlocks 184, (-528), 0⟩
  left :=
    .split (unitState 5 156 1077198 33754 184 .enhanced false (-528)) (InternalStep.mk 1043562 33632 0) $
    .split (unitState 5 155 1043562 67268 184 .cone false (0)) (InternalStep.mk 1010786 66779 0) $
    .split (unitState 5 154 1010786 99555 0 .cone false (0)) (InternalStep.mk 978439 99281 0) $
    .split (unitState 5 153 978439 131628 0 .cone false (0)) (InternalStep.mk 946764 131124 0) $
    .split (unitState 5 152 946764 162799 0 .cone false (0)) (InternalStep.mk 915572 162785 0) $
    .split (unitState 5 151 915572 193977 0 .cone false (0)) (InternalStep.mk 885011 193834 0) $
    .split (unitState 5 150 885011 224395 0 .cone false (0)) (InternalStep.mk 855030 224295 0) $
    .split (unitState 5 149 855030 254276 0 .cone false (0)) (InternalStep.mk 825609 254268 0) $
    .split (unitState 5 148 825609 283689 0 .cone false (0)) (InternalStep.mk 796795 283556 0) $
    .split (unitState 5 147 796795 312370 0 .cone false (0)) (InternalStep.mk 768516 312368 0) $
    .split (unitState 5 146 768516 340647 0 .cone false (0)) (InternalStep.mk 740804 340619 0) $
    .split (unitState 5 145 740804 368331 0 .cone false (0)) (InternalStep.mk 713719 368009 0) $
    .split (unitState 5 144 713719 395094 0 .cone false (0)) (InternalStep.mk 687132 394961 0) $
    .split (unitState 5 143 687132 421548 0 .cone false (0)) (InternalStep.mk 661089 421392 0) $
    .split (unitState 5 142 661089 447435 0 .cone false (0)) (InternalStep.mk 635592 447219 0) $
    .split (unitState 5 141 635592 472716 0 .cone false (0)) (InternalStep.mk 610671 472292 0) $
    .split (unitState 5 140 610671 497213 0 .cone false (0)) (InternalStep.mk 586173 497160 0) $
    .split (unitState 5 139 586173 521658 0 .cone false (0)) (InternalStep.mk 562255 521324 0) $
    .split (unitState 5 138 562255 545242 0 .cone false (0)) (InternalStep.mk 538821 544980 0) $
    .split (unitState 5 137 538821 568414 0 .cone false (0)) (InternalStep.mk 515942 567914 0) $
    .split (unitState 5 136 515942 590793 0 .cone false (0)) (InternalStep.mk 493442 590726 0) $
    .split (unitState 5 135 493442 613226 0 .cone false (0)) (InternalStep.mk 471447 613064 0) $
    .split (unitState 5 134 471447 635059 0 .cone false (0)) (InternalStep.mk 449905 634981 0) $
    .split (unitState 5 133 449905 656523 0 .cone false (0)) (InternalStep.mk 428925 656069 0) $
    .split (unitState 5 132 428925 677049 0 .cone false (0)) (InternalStep.mk 408309 676978 0) $
    .split (unitState 5 131 408309 697594 0 .cone false (0)) (InternalStep.mk 388153 697498 0) $
    .split (unitState 5 130 388153 717654 0 .cone false (0)) (InternalStep.mk 368446 717550 0) $
    .split (unitState 5 129 368446 737257 0 .cone false (0)) (InternalStep.mk 349203 737059 0) $
    .split (unitState 5 128 349203 756302 0 .cone false (0)) (InternalStep.mk 330368 756206 0) $
    .split (unitState 5 127 330368 775041 0 .cone false (0)) (InternalStep.mk 312039 774632 0) $
    .split (unitState 5 126 312039 792961 0 .cone false (0)) (InternalStep.mk 294084 792737 0) $
    .split (unitState 5 125 294084 810692 0 .cone false (0)) (InternalStep.mk 276525 810540 0) $
    .split (unitState 5 124 276525 828099 0 .cone false (0)) (InternalStep.mk 259346 828057 0) $
    .split (unitState 5 123 259346 845236 0 .cone false (0)) (InternalStep.mk 242679 844755 0) $
    .split (unitState 5 122 242679 861422 0 .cone false (0)) (InternalStep.mk 226310 861326 0) $
    .split (unitState 5 121 226310 877695 0 .cone false (0)) (InternalStep.mk 210419 877245 0) $
    .split (unitState 5 120 210419 893136 0 .cone false (0)) (InternalStep.mk 194814 893069 0) $
    .split (unitState 5 119 194814 908674 0 .cone false (0)) (InternalStep.mk 179571 908664 0) $
    .split (unitState 5 118 179571 923907 0 .cone false (0)) (InternalStep.mk 164728 923779 0) $
    .split (unitState 5 117 164728 938622 0 .cone false (0)) (InternalStep.mk 150228 938578 0) $
    .split (unitState 5 116 150228 953078 0 .cone false (0)) (InternalStep.mk 136097 952991 0) $
    .split (unitState 5 115 136097 967122 0 .cone false (0)) (InternalStep.mk 122383 966778 0) $
    .split (unitState 5 114 122383 980492 0 .cone false (0)) (InternalStep.mk 108984 980272 0) $
    .split (unitState 5 113 108984 993671 0 .cone false (0)) (InternalStep.mk 95937 993405 0) $
    .split (unitState 5 112 95937 1006452 0 .cone false (0)) (InternalStep.mk 83160 1006442 0) $
    .split (unitState 5 111 83160 1019219 0 .cone false (0)) (InternalStep.mk 70818 1018788 0) $
    .split (unitState 5 110 70818 1031130 0 .cone false (0)) (InternalStep.mk 58707 1031064 0) $
    .split (unitState 5 109 58707 1043175 0 .cone false (0)) (InternalStep.mk 46979 1042849 0) $
    .split (unitState 5 108 46979 1054577 0 .cone false (0)) (InternalStep.mk 35505 1054480 0) $
    .split (unitState 5 107 35505 1065954 0 .cone false (0)) (InternalStep.mk 24396 1065624 0) $
    .split (unitState 5 106 24396 1076733 0 .cone false (0)) (InternalStep.mk 13515 1076691 0) $
    .split (unitState 5 105 13515 1087572 0 .cone false (0)) (InternalStep.mk 2961 1087404 0) $
    .terminal (unitState 5 104 2961 1097958 0 .cone false (0)) (.paired 1068858 0 29100)
  right :=
    .split (unitState 157 4 33754 1077198 184 .tangent true (0)) (InternalStep.mk 0 133174 0) $
    .split (unitState 157 3 0 166928 184 .cone true (0)) (InternalStep.mk 0 4187 0) $
    .terminal (unitState 157 2 0 4187 0 .cone true (0)) .square

def root_157_1111505 : RootRecord where
  key := ⟨5, 157, 1111505⟩
  split := ⟨false, 1077199, 34306, unitBlocks 189, (258), 0⟩
  left :=
    .split (unitState 5 156 1077199 33739 189 .enhanced false (258)) (InternalStep.mk 1043562 33616 0) $
    .split (unitState 5 155 1043562 67253 189 .cone false (0)) (InternalStep.mk 1010786 66779 0) $
    .split (unitState 5 154 1010786 99555 0 .cone false (0)) (InternalStep.mk 978439 99281 0) $
    .split (unitState 5 153 978439 131628 0 .cone false (0)) (InternalStep.mk 946764 131124 0) $
    .split (unitState 5 152 946764 162799 0 .cone false (0)) (InternalStep.mk 915572 162785 0) $
    .split (unitState 5 151 915572 193977 0 .cone false (0)) (InternalStep.mk 885011 193834 0) $
    .split (unitState 5 150 885011 224395 0 .cone false (0)) (InternalStep.mk 855030 224295 0) $
    .split (unitState 5 149 855030 254276 0 .cone false (0)) (InternalStep.mk 825609 254268 0) $
    .split (unitState 5 148 825609 283689 0 .cone false (0)) (InternalStep.mk 796795 283556 0) $
    .split (unitState 5 147 796795 312370 0 .cone false (0)) (InternalStep.mk 768516 312368 0) $
    .split (unitState 5 146 768516 340647 0 .cone false (0)) (InternalStep.mk 740804 340619 0) $
    .split (unitState 5 145 740804 368331 0 .cone false (0)) (InternalStep.mk 713719 368009 0) $
    .split (unitState 5 144 713719 395094 0 .cone false (0)) (InternalStep.mk 687132 394961 0) $
    .split (unitState 5 143 687132 421548 0 .cone false (0)) (InternalStep.mk 661089 421392 0) $
    .split (unitState 5 142 661089 447435 0 .cone false (0)) (InternalStep.mk 635592 447219 0) $
    .split (unitState 5 141 635592 472716 0 .cone false (0)) (InternalStep.mk 610671 472292 0) $
    .split (unitState 5 140 610671 497213 0 .cone false (0)) (InternalStep.mk 586173 497160 0) $
    .split (unitState 5 139 586173 521658 0 .cone false (0)) (InternalStep.mk 562255 521324 0) $
    .split (unitState 5 138 562255 545242 0 .cone false (0)) (InternalStep.mk 538821 544980 0) $
    .split (unitState 5 137 538821 568414 0 .cone false (0)) (InternalStep.mk 515942 567914 0) $
    .split (unitState 5 136 515942 590793 0 .cone false (0)) (InternalStep.mk 493442 590726 0) $
    .split (unitState 5 135 493442 613226 0 .cone false (0)) (InternalStep.mk 471447 613064 0) $
    .split (unitState 5 134 471447 635059 0 .cone false (0)) (InternalStep.mk 449905 634981 0) $
    .split (unitState 5 133 449905 656523 0 .cone false (0)) (InternalStep.mk 428925 656069 0) $
    .split (unitState 5 132 428925 677049 0 .cone false (0)) (InternalStep.mk 408309 676978 0) $
    .split (unitState 5 131 408309 697594 0 .cone false (0)) (InternalStep.mk 388153 697498 0) $
    .split (unitState 5 130 388153 717654 0 .cone false (0)) (InternalStep.mk 368446 717550 0) $
    .split (unitState 5 129 368446 737257 0 .cone false (0)) (InternalStep.mk 349203 737059 0) $
    .split (unitState 5 128 349203 756302 0 .cone false (0)) (InternalStep.mk 330368 756206 0) $
    .split (unitState 5 127 330368 775041 0 .cone false (0)) (InternalStep.mk 312039 774632 0) $
    .split (unitState 5 126 312039 792961 0 .cone false (0)) (InternalStep.mk 294084 792737 0) $
    .split (unitState 5 125 294084 810692 0 .cone false (0)) (InternalStep.mk 276525 810540 0) $
    .split (unitState 5 124 276525 828099 0 .cone false (0)) (InternalStep.mk 259346 828057 0) $
    .split (unitState 5 123 259346 845236 0 .cone false (0)) (InternalStep.mk 242679 844755 0) $
    .split (unitState 5 122 242679 861422 0 .cone false (0)) (InternalStep.mk 226310 861326 0) $
    .split (unitState 5 121 226310 877695 0 .cone false (0)) (InternalStep.mk 210419 877245 0) $
    .split (unitState 5 120 210419 893136 0 .cone false (0)) (InternalStep.mk 194814 893069 0) $
    .split (unitState 5 119 194814 908674 0 .cone false (0)) (InternalStep.mk 179571 908664 0) $
    .split (unitState 5 118 179571 923907 0 .cone false (0)) (InternalStep.mk 164728 923779 0) $
    .split (unitState 5 117 164728 938622 0 .cone false (0)) (InternalStep.mk 150228 938578 0) $
    .split (unitState 5 116 150228 953078 0 .cone false (0)) (InternalStep.mk 136097 952991 0) $
    .split (unitState 5 115 136097 967122 0 .cone false (0)) (InternalStep.mk 122383 966778 0) $
    .split (unitState 5 114 122383 980492 0 .cone false (0)) (InternalStep.mk 108984 980272 0) $
    .split (unitState 5 113 108984 993671 0 .cone false (0)) (InternalStep.mk 95937 993405 0) $
    .split (unitState 5 112 95937 1006452 0 .cone false (0)) (InternalStep.mk 83160 1006442 0) $
    .split (unitState 5 111 83160 1019219 0 .cone false (0)) (InternalStep.mk 70818 1018788 0) $
    .split (unitState 5 110 70818 1031130 0 .cone false (0)) (InternalStep.mk 58707 1031064 0) $
    .split (unitState 5 109 58707 1043175 0 .cone false (0)) (InternalStep.mk 46979 1042849 0) $
    .split (unitState 5 108 46979 1054577 0 .cone false (0)) (InternalStep.mk 35505 1054480 0) $
    .split (unitState 5 107 35505 1065954 0 .cone false (0)) (InternalStep.mk 24396 1065624 0) $
    .split (unitState 5 106 24396 1076733 0 .cone false (0)) (InternalStep.mk 13515 1076691 0) $
    .split (unitState 5 105 13515 1087572 0 .cone false (0)) (InternalStep.mk 2961 1087404 0) $
    .terminal (unitState 5 104 2961 1097958 0 .cone false (0)) (.paired 1068858 0 29100)
  right :=
    .split (unitState 157 4 33739 1077199 189 .tangent true (0)) (InternalStep.mk 0 133174 0) $
    .split (unitState 157 3 0 166913 189 .cone true (0)) (InternalStep.mk 0 4187 0) $
    .terminal (unitState 157 2 0 4187 0 .cone true (0)) .square

def root_158_1139430 : RootRecord where
  key := ⟨5, 158, 1139430⟩
  split := ⟨false, 1104478, 34952, unitBlocks 86, (-462), 0⟩
  left :=
    .split (unitState 5 157 1104478 34694 86 .enhanced false (-462)) (InternalStep.mk 1070269 34312 0) $
    .split (unitState 5 156 1070269 68521 86 .cone false (0)) (InternalStep.mk 1036698 68393 0) $
    .split (unitState 5 155 1036698 101964 0 .cone false (0)) (InternalStep.mk 1003811 101363 0) $
    .split (unitState 5 154 1003811 134250 0 .cone false (0)) (InternalStep.mk 971432 134102 0) $
    .split (unitState 5 153 971432 166481 0 .cone false (0)) (InternalStep.mk 939726 166099 0) $
    .split (unitState 5 152 939726 197805 0 .cone false (0)) (InternalStep.mk 908542 197758 0) $
    .split (unitState 5 151 908542 228942 0 .cone false (0)) (InternalStep.mk 878065 228464 0) $
    .split (unitState 5 150 878065 258941 0 .cone false (0)) (InternalStep.mk 848130 258657 0) $
    .split (unitState 5 149 848130 288592 0 .cone false (0)) (InternalStep.mk 818755 288400 0) $
    .split (unitState 5 148 818755 317775 0 .cone false (0)) (InternalStep.mk 789913 317752 0) $
    .split (unitState 5 147 789913 346594 0 .cone false (0)) (InternalStep.mk 761754 346114 0) $
    .split (unitState 5 146 761754 374273 0 .cone false (0)) (InternalStep.mk 734088 374061 0) $
    .split (unitState 5 145 734088 401727 0 .cone false (0)) (InternalStep.mk 707049 401221 0) $
    .split (unitState 5 144 707049 428260 0 .cone false (0)) (InternalStep.mk 680436 428229 0) $
    .split (unitState 5 143 680436 454842 0 .cone false (0)) (InternalStep.mk 654368 454784 0) $
    .split (unitState 5 142 654368 480852 0 .cone false (0)) (InternalStep.mk 628847 480730 0) $
    .split (unitState 5 141 628847 506251 0 .cone false (0)) (InternalStep.mk 603903 505917 0) $
    .split (unitState 5 140 603903 530861 0 .cone false (0)) (InternalStep.mk 579418 530755 0) $
    .split (unitState 5 139 579418 555240 0 .cone false (0)) (InternalStep.mk 555444 555127 0) $
    .split (unitState 5 138 555444 579101 0 .cone false (0)) (InternalStep.mk 531990 578917 0) $
    .split (unitState 5 137 531990 602371 0 .cone false (0)) (InternalStep.mk 509092 601945 0) $
    .split (unitState 5 136 509092 624843 0 .cone false (0)) (InternalStep.mk 486608 624711 0) $
    .split (unitState 5 135 486608 647195 0 .cone false (0)) (InternalStep.mk 464697 646698 0) $
    .split (unitState 5 134 464697 668609 0 .cone false (0)) (InternalStep.mk 443138 668597 0) $
    .split (unitState 5 133 443138 690156 0 .cone false (0)) (InternalStep.mk 422142 689764 0) $
    .split (unitState 5 132 422142 710760 0 .cone false (0)) (InternalStep.mk 401511 710747 0) $
    .split (unitState 5 131 401511 731378 0 .cone false (0)) (InternalStep.mk 381341 731336 0) $
    .split (unitState 5 130 381341 751506 0 .cone false (0)) (InternalStep.mk 361621 751452 0) $
    .split (unitState 5 129 361621 771172 0 .cone false (0)) (InternalStep.mk 342366 771020 0) $
    .split (unitState 5 128 342366 790275 0 .cone false (0)) (InternalStep.mk 323520 790221 0) $
    .split (unitState 5 127 323520 809067 0 .cone false (0)) (InternalStep.mk 305181 808696 0) $
    .split (unitState 5 126 305181 827035 0 .cone false (0)) (InternalStep.mk 287217 826845 0) $
    .split (unitState 5 125 287217 844809 0 .cone false (0)) (InternalStep.mk 269650 844687 0) $
    .split (unitState 5 124 269650 862254 0 .cone false (0)) (InternalStep.mk 252464 862238 0) $
    .split (unitState 5 123 252464 879424 0 .cone false (0)) (InternalStep.mk 235791 878965 0) $
    .split (unitState 5 122 235791 895638 0 .cone false (0)) (InternalStep.mk 219417 895560 0) $
    .split (unitState 5 121 219417 911934 0 .cone false (0)) (InternalStep.mk 203522 911498 0) $
    .split (unitState 5 120 203522 927393 0 .cone false (0)) (InternalStep.mk 187914 927336 0) $
    .split (unitState 5 119 187914 942944 0 .cone false (0)) (InternalStep.mk 172669 942940 0) $
    .split (unitState 5 118 172669 958185 0 .cone false (0)) (InternalStep.mk 157825 958059 0) $
    .split (unitState 5 117 157825 972903 0 .cone false (0)) (InternalStep.mk 143325 972857 0) $
    .split (unitState 5 116 143325 987357 0 .cone false (0)) (InternalStep.mk 129195 987264 0) $
    .split (unitState 5 115 129195 1001394 0 .cone false (0)) (InternalStep.mk 115483 1001040 0) $
    .split (unitState 5 114 115483 1014752 0 .cone false (0)) (InternalStep.mk 102030 1014744 0) $
    .split (unitState 5 113 102030 1028197 0 .cone false (0)) (InternalStep.mk 88931 1028135 0) $
    .split (unitState 5 112 88931 1041234 0 .cone false (0)) (InternalStep.mk 76160 1041198 0) $
    .split (unitState 5 111 76160 1053969 0 .cone false (0)) (InternalStep.mk 63714 1053948 0) $
    .split (unitState 5 110 63714 1066394 0 .cone false (0)) (InternalStep.mk 51612 1066290 0) $
    .split (unitState 5 109 51612 1078392 0 .cone false (0)) (InternalStep.mk 39894 1078024 0) $
    .split (unitState 5 108 39894 1089742 0 .cone false (0)) (InternalStep.mk 28404 1089706 0) $
    .split (unitState 5 107 28404 1101196 0 .cone false (0)) (InternalStep.mk 17227 1101133 0) $
    .split (unitState 5 106 17227 1112310 0 .cone false (0)) (InternalStep.mk 6360 1112210 0) $
    .terminal (unitState 5 105 6360 1123077 0 .cone false (0)) (.paired 1106290 21 16745)
  right :=
    .split (unitState 158 4 34694 1104478 86 .tangent true (0)) (InternalStep.mk 0 135708 0) $
    .split (unitState 158 3 0 170402 86 .cone true (0)) (InternalStep.mk 0 4240 0) $
    .terminal (unitState 158 2 0 4240 0 .cone true (0)) .square

def root_158_1139431 : RootRecord where
  key := ⟨5, 158, 1139431⟩
  split := ⟨false, 1104479, 34952, unitBlocks 91, (329), 0⟩
  left :=
    .split (unitState 5 157 1104479 34679 91 .enhanced false (329)) (InternalStep.mk 1070269 34296 0) $
    .split (unitState 5 156 1070269 68506 91 .cone false (0)) (InternalStep.mk 1036698 68393 0) $
    .split (unitState 5 155 1036698 101964 0 .cone false (0)) (InternalStep.mk 1003811 101363 0) $
    .split (unitState 5 154 1003811 134250 0 .cone false (0)) (InternalStep.mk 971432 134102 0) $
    .split (unitState 5 153 971432 166481 0 .cone false (0)) (InternalStep.mk 939726 166099 0) $
    .split (unitState 5 152 939726 197805 0 .cone false (0)) (InternalStep.mk 908542 197758 0) $
    .split (unitState 5 151 908542 228942 0 .cone false (0)) (InternalStep.mk 878065 228464 0) $
    .split (unitState 5 150 878065 258941 0 .cone false (0)) (InternalStep.mk 848130 258657 0) $
    .split (unitState 5 149 848130 288592 0 .cone false (0)) (InternalStep.mk 818755 288400 0) $
    .split (unitState 5 148 818755 317775 0 .cone false (0)) (InternalStep.mk 789913 317752 0) $
    .split (unitState 5 147 789913 346594 0 .cone false (0)) (InternalStep.mk 761754 346114 0) $
    .split (unitState 5 146 761754 374273 0 .cone false (0)) (InternalStep.mk 734088 374061 0) $
    .split (unitState 5 145 734088 401727 0 .cone false (0)) (InternalStep.mk 707049 401221 0) $
    .split (unitState 5 144 707049 428260 0 .cone false (0)) (InternalStep.mk 680436 428229 0) $
    .split (unitState 5 143 680436 454842 0 .cone false (0)) (InternalStep.mk 654368 454784 0) $
    .split (unitState 5 142 654368 480852 0 .cone false (0)) (InternalStep.mk 628847 480730 0) $
    .split (unitState 5 141 628847 506251 0 .cone false (0)) (InternalStep.mk 603903 505917 0) $
    .split (unitState 5 140 603903 530861 0 .cone false (0)) (InternalStep.mk 579418 530755 0) $
    .split (unitState 5 139 579418 555240 0 .cone false (0)) (InternalStep.mk 555444 555127 0) $
    .split (unitState 5 138 555444 579101 0 .cone false (0)) (InternalStep.mk 531990 578917 0) $
    .split (unitState 5 137 531990 602371 0 .cone false (0)) (InternalStep.mk 509092 601945 0) $
    .split (unitState 5 136 509092 624843 0 .cone false (0)) (InternalStep.mk 486608 624711 0) $
    .split (unitState 5 135 486608 647195 0 .cone false (0)) (InternalStep.mk 464697 646698 0) $
    .split (unitState 5 134 464697 668609 0 .cone false (0)) (InternalStep.mk 443138 668597 0) $
    .split (unitState 5 133 443138 690156 0 .cone false (0)) (InternalStep.mk 422142 689764 0) $
    .split (unitState 5 132 422142 710760 0 .cone false (0)) (InternalStep.mk 401511 710747 0) $
    .split (unitState 5 131 401511 731378 0 .cone false (0)) (InternalStep.mk 381341 731336 0) $
    .split (unitState 5 130 381341 751506 0 .cone false (0)) (InternalStep.mk 361621 751452 0) $
    .split (unitState 5 129 361621 771172 0 .cone false (0)) (InternalStep.mk 342366 771020 0) $
    .split (unitState 5 128 342366 790275 0 .cone false (0)) (InternalStep.mk 323520 790221 0) $
    .split (unitState 5 127 323520 809067 0 .cone false (0)) (InternalStep.mk 305181 808696 0) $
    .split (unitState 5 126 305181 827035 0 .cone false (0)) (InternalStep.mk 287217 826845 0) $
    .split (unitState 5 125 287217 844809 0 .cone false (0)) (InternalStep.mk 269650 844687 0) $
    .split (unitState 5 124 269650 862254 0 .cone false (0)) (InternalStep.mk 252464 862238 0) $
    .split (unitState 5 123 252464 879424 0 .cone false (0)) (InternalStep.mk 235791 878965 0) $
    .split (unitState 5 122 235791 895638 0 .cone false (0)) (InternalStep.mk 219417 895560 0) $
    .split (unitState 5 121 219417 911934 0 .cone false (0)) (InternalStep.mk 203522 911498 0) $
    .split (unitState 5 120 203522 927393 0 .cone false (0)) (InternalStep.mk 187914 927336 0) $
    .split (unitState 5 119 187914 942944 0 .cone false (0)) (InternalStep.mk 172669 942940 0) $
    .split (unitState 5 118 172669 958185 0 .cone false (0)) (InternalStep.mk 157825 958059 0) $
    .split (unitState 5 117 157825 972903 0 .cone false (0)) (InternalStep.mk 143325 972857 0) $
    .split (unitState 5 116 143325 987357 0 .cone false (0)) (InternalStep.mk 129195 987264 0) $
    .split (unitState 5 115 129195 1001394 0 .cone false (0)) (InternalStep.mk 115483 1001040 0) $
    .split (unitState 5 114 115483 1014752 0 .cone false (0)) (InternalStep.mk 102030 1014744 0) $
    .split (unitState 5 113 102030 1028197 0 .cone false (0)) (InternalStep.mk 88931 1028135 0) $
    .split (unitState 5 112 88931 1041234 0 .cone false (0)) (InternalStep.mk 76160 1041198 0) $
    .split (unitState 5 111 76160 1053969 0 .cone false (0)) (InternalStep.mk 63714 1053948 0) $
    .split (unitState 5 110 63714 1066394 0 .cone false (0)) (InternalStep.mk 51612 1066290 0) $
    .split (unitState 5 109 51612 1078392 0 .cone false (0)) (InternalStep.mk 39894 1078024 0) $
    .split (unitState 5 108 39894 1089742 0 .cone false (0)) (InternalStep.mk 28404 1089706 0) $
    .split (unitState 5 107 28404 1101196 0 .cone false (0)) (InternalStep.mk 17227 1101133 0) $
    .split (unitState 5 106 17227 1112310 0 .cone false (0)) (InternalStep.mk 6360 1112210 0) $
    .terminal (unitState 5 105 6360 1123077 0 .cone false (0)) (.paired 1106290 21 16745)
  right :=
    .split (unitState 158 4 34679 1104479 91 .tangent true (0)) (InternalStep.mk 0 135708 0) $
    .split (unitState 158 3 0 170387 91 .cone true (0)) (InternalStep.mk 0 4240 0) $
    .terminal (unitState 158 2 0 4240 0 .cone true (0)) .square

def root_159_1167879 : RootRecord where
  key := ⟨5, 159, 1167879⟩
  split := ⟨false, 1132272, 35607, unitBlocks 579, (-348), 0⟩
  left :=
    .split (unitState 5 158 1132272 33870 579 .enhanced false (-348)) (InternalStep.mk 1097389 33601 0) $
    .split (unitState 5 157 1097389 68484 579 .cone false (0)) (InternalStep.mk 1063675 67867 0) $
    .split (unitState 5 156 1063675 101581 0 .cone false (0)) (InternalStep.mk 1030029 101492 0) $
    .split (unitState 5 155 1030029 135138 0 .cone false (0)) (InternalStep.mk 996991 135136 0) $
    .split (unitState 5 154 996991 168174 0 .cone false (0)) (InternalStep.mk 964579 168156 0) $
    .split (unitState 5 153 964579 200568 0 .cone false (0)) (InternalStep.mk 932841 200312 0) $
    .split (unitState 5 152 932841 232050 0 .cone false (0)) (InternalStep.mk 901664 231974 0) $
    .split (unitState 5 151 901664 263151 0 .cone false (0)) (InternalStep.mk 871119 262942 0) $
    .split (unitState 5 150 871119 293487 0 .cone false (0)) (InternalStep.mk 841155 293317 0) $
    .split (unitState 5 149 841155 323281 0 .cone false (0)) (InternalStep.mk 811752 323199 0) $
    .split (unitState 5 148 811752 352602 0 .cone false (0)) (InternalStep.mk 782920 352538 0) $
    .split (unitState 5 147 782920 381370 0 .cone false (0)) (InternalStep.mk 754698 381139 0) $
    .split (unitState 5 146 754698 409361 0 .cone false (0)) (InternalStep.mk 727007 409247 0) $
    .split (unitState 5 145 727007 436938 0 .cone false (0)) (InternalStep.mk 699944 436526 0) $
    .split (unitState 5 144 699944 463589 0 .cone false (0)) (InternalStep.mk 673344 463505 0) $
    .split (unitState 5 143 673344 490105 0 .cone false (0)) (InternalStep.mk 647361 489708 0) $
    .split (unitState 5 142 647361 515691 0 .cone false (0)) (InternalStep.mk 621818 515655 0) $
    .split (unitState 5 141 621818 541198 0 .cone false (0)) (InternalStep.mk 596853 540946 0) $
    .split (unitState 5 140 596853 565911 0 .cone false (0)) (InternalStep.mk 572348 565883 0) $
    .split (unitState 5 139 572348 590388 0 .cone false (0)) (InternalStep.mk 548355 590349 0) $
    .split (unitState 5 138 548355 614342 0 .cone false (0)) (InternalStep.mk 524883 614228 0) $
    .split (unitState 5 137 524883 637700 0 .cone false (0)) (InternalStep.mk 501968 637340 0) $
    .split (unitState 5 136 501968 660255 0 .cone false (0)) (InternalStep.mk 479468 660185 0) $
    .split (unitState 5 135 479468 682685 0 .cone false (0)) (InternalStep.mk 457542 682246 0) $
    .split (unitState 5 134 457542 704172 0 .cone false (0)) (InternalStep.mk 436036 703948 0) $
    .split (unitState 5 133 436036 725454 0 .cone false (0)) (InternalStep.mk 414960 725378 0) $
    .split (unitState 5 132 414960 746454 0 .cone false (0)) (InternalStep.mk 394350 746356 0) $
    .split (unitState 5 131 394350 766966 0 .cone false (0)) (InternalStep.mk 374267 766577 0) $
    .split (unitState 5 130 374267 786660 0 .cone false (0)) (InternalStep.mk 354536 786648 0) $
    .split (unitState 5 129 354536 806379 0 .cone false (0)) (InternalStep.mk 335271 806265 0) $
    .split (unitState 5 128 335271 825530 0 .cone false (0)) (InternalStep.mk 316416 825510 0) $
    .split (unitState 5 127 316416 844365 0 .cone false (0)) (InternalStep.mk 298069 844024 0) $
    .split (unitState 5 126 298069 862371 0 .cone false (0)) (InternalStep.mk 280098 862207 0) $
    .split (unitState 5 125 280098 880178 0 .cone false (0)) (InternalStep.mk 262525 880078 0) $
    .split (unitState 5 124 262525 897651 0 .cone false (0)) (InternalStep.mk 245365 897530 0) $
    .split (unitState 5 123 245365 914690 0 .cone false (0)) (InternalStep.mk 228657 914368 0) $
    .split (unitState 5 122 228657 931076 0 .cone false (0)) (InternalStep.mk 212280 931008 0) $
    .split (unitState 5 121 212280 947385 0 .cone false (0)) (InternalStep.mk 196383 946955 0) $
    .split (unitState 5 120 196383 962852 0 .cone false (0)) (InternalStep.mk 180774 962797 0) $
    .split (unitState 5 119 180774 978406 0 .cone false (0)) (InternalStep.mk 165529 978400 0) $
    .split (unitState 5 118 165529 993645 0 .cone false (0)) (InternalStep.mk 150686 993513 0) $
    .split (unitState 5 117 150686 1008356 0 .cone false (0)) (InternalStep.mk 136188 1008300 0) $
    .split (unitState 5 116 136188 1022798 0 .cone false (0)) (InternalStep.mk 122061 1022691 0) $
    .split (unitState 5 115 122061 1036818 0 .cone false (0)) (InternalStep.mk 108353 1036446 0) $
    .split (unitState 5 114 108353 1050154 0 .cone false (0)) (InternalStep.mk 94905 1050124 0) $
    .split (unitState 5 113 94905 1063572 0 .cone false (0)) (InternalStep.mk 81812 1063484 0) $
    .split (unitState 5 112 81812 1076577 0 .cone false (0)) (InternalStep.mk 69048 1076511 0) $
    .split (unitState 5 111 69048 1089275 0 .cone false (0)) (InternalStep.mk 56610 1089220 0) $
    .split (unitState 5 110 56610 1101658 0 .cone false (0)) (InternalStep.mk 44517 1101516 0) $
    .split (unitState 5 109 44517 1113609 0 .cone false (0)) (InternalStep.mk 32809 1113199 0) $
    .split (unitState 5 108 32809 1124907 0 .cone false (0)) (InternalStep.mk 21330 1124825 0) $
    .split (unitState 5 107 21330 1136304 0 .cone false (0)) (InternalStep.mk 10165 1136191 0) $
    .terminal (unitState 5 106 10165 1147356 0 .cone false (0)) (.paired 1144472 0 2884)
  right :=
    .split (unitState 159 4 33870 1132272 579 .tangent true (0)) (InternalStep.mk 2 138036 0) $
    .split (unitState 159 3 2 171904 579 .cone true (0)) (InternalStep.mk 1 4186 0) $
    .terminal (unitState 159 2 1 4187 0 .cone true (0)) .square

def records20 : List RootRecord := [root_155_1057196, root_156_1084095, root_156_1084096, root_157_1111504, root_157_1111505, root_158_1139430, root_158_1139431, root_159_1167879]

set_option maxHeartbeats 6000000 in
private theorem records20_checked_impl : records20.all RootRecord.degreeFiveChecked = true := by decide +kernel

theorem records20_checked : records20.all RootRecord.degreeFiveChecked = true := records20_checked_impl

end
end BDD.GeneralDegree.DegreeFive.Bridge
