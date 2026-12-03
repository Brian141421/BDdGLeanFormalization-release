module

public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Support

import all Mathlib.Data.List.Sort

namespace BDD.GeneralDegree.DegreeFive.Bridge

@[expose] public section
open UnitTransfer

set_option maxRecDepth 8192

def root_147_859609 : RootRecord where
  key := ⟨5, 147, 859609⟩
  split := ⟨false, 831332, 28277, unitBlocks 238, (344), 0⟩
  left :=
    .split (unitState 5 146 831332 27563 238 .enhanced false (344)) (InternalStep.mk 803657 27399 0) $
    .split (unitState 5 145 803657 55074 238 .cone false (0)) (InternalStep.mk 776794 54596 0) $
    .split (unitState 5 144 776794 81459 0 .cone false (0)) (InternalStep.mk 750204 81350 0) $
    .split (unitState 5 143 750204 107940 0 .cone false (0)) (InternalStep.mk 724152 107832 0) $
    .split (unitState 5 142 724152 133884 0 .cone false (0)) (InternalStep.mk 698640 133740 0) $
    .split (unitState 5 141 698640 159252 0 .cone false (0)) (InternalStep.mk 673698 158924 0) $
    .split (unitState 5 140 673698 183866 0 .cone false (0)) (InternalStep.mk 649208 183794 0) $
    .split (unitState 5 139 649208 208284 0 .cone false (0)) (InternalStep.mk 625222 208233 0) $
    .split (unitState 5 138 625222 232219 0 .cone false (0)) (InternalStep.mk 601749 232125 0) $
    .split (unitState 5 137 601749 255598 0 .cone false (0)) (InternalStep.mk 578825 255290 0) $
    .split (unitState 5 136 578825 278214 0 .cone false (0)) (InternalStep.mk 556342 278093 0) $
    .split (unitState 5 135 556342 300576 0 .cone false (0)) (InternalStep.mk 534357 300388 0) $
    .split (unitState 5 134 534357 322373 0 .cone false (0)) (InternalStep.mk 512818 322297 0) $
    .split (unitState 5 133 512818 343836 0 .cone false (0)) (InternalStep.mk 491834 343412 0) $
    .split (unitState 5 132 491834 364396 0 .cone false (0)) (InternalStep.mk 471207 364383 0) $
    .split (unitState 5 131 471207 385010 0 .cone false (0)) (InternalStep.mk 451033 385000 0) $
    .split (unitState 5 130 451033 405174 0 .cone false (0)) (InternalStep.mk 431366 404926 0) $
    .split (unitState 5 129 431366 424593 0 .cone false (0)) (InternalStep.mk 412155 424283 0) $
    .split (unitState 5 128 412155 443494 0 .cone false (0)) (InternalStep.mk 393312 443445 0) $
    .split (unitState 5 127 393312 462288 0 .cone false (0)) (InternalStep.mk 374904 462208 0) $
    .split (unitState 5 126 374904 480616 0 .cone false (0)) (InternalStep.mk 356958 480372 0) $
    .split (unitState 5 125 356958 498318 0 .cone false (0)) (InternalStep.mk 339400 498178 0) $
    .split (unitState 5 124 339400 515736 0 .cone false (0)) (InternalStep.mk 322245 515615 0) $
    .split (unitState 5 123 322245 532770 0 .cone false (0)) (InternalStep.mk 305532 532488 0) $
    .split (unitState 5 122 305532 549201 0 .cone false (0)) (InternalStep.mk 289201 548971 0) $
    .split (unitState 5 121 289201 565302 0 .cone false (0)) (InternalStep.mk 273218 565234 0) $
    .split (unitState 5 120 273218 581217 0 .cone false (0)) (InternalStep.mk 257604 581203 0) $
    .split (unitState 5 119 257604 596817 0 .cone false (0)) (InternalStep.mk 242403 596658 0) $
    .split (unitState 5 118 242403 611859 0 .cone false (0)) (InternalStep.mk 227563 611737 0) $
    .split (unitState 5 117 227563 626577 0 .cone false (0)) (InternalStep.mk 213057 626575 0) $
    .split (unitState 5 116 213057 641081 0 .cone false (0)) (InternalStep.mk 198911 641072 0) $
    .split (unitState 5 115 198911 655218 0 .cone false (0)) (InternalStep.mk 185173 654988 0) $
    .split (unitState 5 114 185173 668726 0 .cone false (0)) (InternalStep.mk 171741 668656 0) $
    .split (unitState 5 113 171741 682088 0 .cone false (0)) (InternalStep.mk 158652 682008 0) $
    .split (unitState 5 112 158652 695097 0 .cone false (0)) (InternalStep.mk 145880 695087 0) $
    .split (unitState 5 111 145880 707859 0 .cone false (0)) (InternalStep.mk 133533 707468 0) $
    .split (unitState 5 110 133533 719815 0 .cone false (0)) (InternalStep.mk 121462 719611 0) $
    .split (unitState 5 109 121462 731682 0 .cone false (0)) (InternalStep.mk 109763 731262 0) $
    .split (unitState 5 108 109763 742961 0 .cone false (0)) (InternalStep.mk 98280 742921 0) $
    .split (unitState 5 107 98280 754404 0 .cone false (0)) (InternalStep.mk 87098 754385 0) $
    .split (unitState 5 106 87098 765567 0 .cone false (0)) (InternalStep.mk 76214 765559 0) $
    .split (unitState 5 105 76214 776443 0 .cone false (0)) (InternalStep.mk 65646 776353 0) $
    .split (unitState 5 104 65646 786921 0 .cone false (0)) (InternalStep.mk 55354 786886 0) $
    .split (unitState 5 103 55354 797178 0 .cone false (0)) (InternalStep.mk 45423 796840 0) $
    .split (unitState 5 102 45423 806771 0 .cone false (0)) (InternalStep.mk 35700 806715 0) $
    .split (unitState 5 101 35700 816438 0 .cone false (0)) (InternalStep.mk 26260 816346 0) $
    .split (unitState 5 100 26260 825786 0 .cone false (0)) (InternalStep.mk 17070 825768 0) $
    .split (unitState 5 99 17070 834958 0 .cone false (0)) (InternalStep.mk 8217 834649 0) $
    .terminal (unitState 5 98 8217 843502 0 .cone false (0)) (.paired 841698 0 1804)
  right :=
    .split (unitState 147 4 27563 831332 238 .tangent true (0)) (InternalStep.mk 2 109329 0) $
    .split (unitState 147 3 2 136890 238 .cone true (0)) (InternalStep.mk 1 3576 0) $
    .terminal (unitState 147 2 1 3577 0 .cone true (0)) .square

def root_148_882653 : RootRecord where
  key := ⟨5, 148, 882653⟩
  split := ⟨false, 853808, 28845, unitBlocks 75, (-57), 0⟩
  left :=
    .split (unitState 5 147 853808 28620 75 .enhanced false (-57)) (InternalStep.mk 825552 28538 0) $
    .split (unitState 5 146 825552 56794 75 .cone false (0)) (InternalStep.mk 797963 56513 0) $
    .split (unitState 5 145 797963 84102 0 .cone false (0)) (InternalStep.mk 770849 83906 0) $
    .split (unitState 5 144 770849 111020 0 .cone false (0)) (InternalStep.mk 744264 110890 0) $
    .split (unitState 5 143 744264 137475 0 .cone false (0)) (InternalStep.mk 718289 137060 0) $
    .split (unitState 5 142 718289 163035 0 .cone false (0)) (InternalStep.mk 692747 163009 0) $
    .split (unitState 5 141 692747 188551 0 .cone false (0)) (InternalStep.mk 667776 188337 0) $
    .split (unitState 5 140 667776 213308 0 .cone false (0)) (InternalStep.mk 643293 213207 0) $
    .split (unitState 5 139 643293 237690 0 .cone false (0)) (InternalStep.mk 619384 237332 0) $
    .split (unitState 5 138 619384 261241 0 .cone false (0)) (InternalStep.mk 595953 260979 0) $
    .split (unitState 5 137 595953 284410 0 .cone false (0)) (InternalStep.mk 573071 283934 0) $
    .split (unitState 5 136 573071 306816 0 .cone false (0)) (InternalStep.mk 550562 306797 0) $
    .split (unitState 5 135 550562 329306 0 .cone false (0)) (InternalStep.mk 528552 329216 0) $
    .split (unitState 5 134 528552 351226 0 .cone false (0)) (InternalStep.mk 507056 350978 0) $
    .split (unitState 5 133 507056 372474 0 .cone false (0)) (InternalStep.mk 485982 372406 0) $
    .split (unitState 5 132 485982 393480 0 .cone false (0)) (InternalStep.mk 465366 393422 0) $
    .split (unitState 5 131 465366 414038 0 .cone false (0)) (InternalStep.mk 445269 413721 0) $
    .split (unitState 5 130 445269 433818 0 .cone false (0)) (InternalStep.mk 425581 433652 0) $
    .split (unitState 5 129 425581 453340 0 .cone false (0)) (InternalStep.mk 406350 453108 0) $
    .split (unitState 5 128 406350 472339 0 .cone false (0)) (InternalStep.mk 387520 472237 0) $
    .split (unitState 5 127 387520 491067 0 .cone false (0)) (InternalStep.mk 369189 490680 0) $
    .split (unitState 5 126 369189 509011 0 .cone false (0)) (InternalStep.mk 351225 508837 0) $
    .split (unitState 5 125 351225 526801 0 .cone false (0)) (InternalStep.mk 333650 526727 0) $
    .split (unitState 5 124 333650 544302 0 .cone false (0)) (InternalStep.mk 316479 544243 0) $
    .split (unitState 5 123 316479 561414 0 .cone false (0)) (InternalStep.mk 299751 561190 0) $
    .split (unitState 5 122 299751 577918 0 .cone false (0)) (InternalStep.mk 283406 577742 0) $
    .split (unitState 5 121 283406 594087 0 .cone false (0)) (InternalStep.mk 267410 594069 0) $
    .split (unitState 5 120 267410 610065 0 .cone false (0)) (InternalStep.mk 251814 609978 0) $
    .split (unitState 5 119 251814 625574 0 .cone false (0)) (InternalStep.mk 236691 625104 0) $
    .split (unitState 5 118 236691 640227 0 .cone false (0)) (InternalStep.mk 221840 640147 0) $
    .split (unitState 5 117 221840 654998 0 .cone false (0)) (InternalStep.mk 207441 654570 0) $
    .split (unitState 5 116 207441 668969 0 .cone false (0)) (InternalStep.mk 193314 668883 0) $
    .split (unitState 5 115 193314 683010 0 .cone false (0)) (InternalStep.mk 179538 682929 0) $
    .split (unitState 5 114 179538 696705 0 .cone false (0)) (InternalStep.mk 166098 696665 0) $
    .split (unitState 5 113 166098 710105 0 .cone false (0)) (InternalStep.mk 153002 710051 0) $
    .split (unitState 5 112 153002 723147 0 .cone false (0)) (InternalStep.mk 140252 723048 0) $
    .split (unitState 5 111 140252 735798 0 .cone false (0)) (InternalStep.mk 127872 735536 0) $
    .split (unitState 5 110 127872 747916 0 .cone false (0)) (InternalStep.mk 115797 747726 0) $
    .split (unitState 5 109 115797 759801 0 .cone false (0)) (InternalStep.mk 104095 759391 0) $
    .split (unitState 5 108 104095 771093 0 .cone false (0)) (InternalStep.mk 92610 771059 0) $
    .split (unitState 5 107 92610 782544 0 .cone false (0)) (InternalStep.mk 81427 782527 0) $
    .split (unitState 5 106 81427 793710 0 .cone false (0)) (InternalStep.mk 70543 793700 0) $
    .split (unitState 5 105 70543 804584 0 .cone false (0)) (InternalStep.mk 59976 804488 0) $
    .split (unitState 5 104 59976 815055 0 .cone false (0)) (InternalStep.mk 49686 815010 0) $
    .split (unitState 5 103 49686 825300 0 .cone false (0)) (InternalStep.mk 39758 824948 0) $
    .split (unitState 5 102 39758 834876 0 .cone false (0)) (InternalStep.mk 30039 834802 0) $
    .split (unitState 5 101 30039 844521 0 .cone false (0)) (InternalStep.mk 20604 844407 0) $
    .split (unitState 5 100 20604 853842 0 .cone false (0)) (InternalStep.mk 11420 853798 0) $
    .split (unitState 5 99 11420 862982 0 .cone false (0)) (InternalStep.mk 2574 862643 0) $
    .terminal (unitState 5 98 2574 871489 0 .cone false (0)) (.paired 847341 0 24148)
  right :=
    .split (unitState 148 4 28620 853808 75 .tangent true (0)) (InternalStep.mk 3 111443 0) $
    .split (unitState 148 3 3 140060 75 .cone true (0)) (InternalStep.mk 0 3722 0) $
    .terminal (unitState 148 2 0 3725 0 .cone true (0)) .square

def root_148_882654 : RootRecord where
  key := ⟨5, 148, 882654⟩
  split := ⟨false, 853809, 28845, unitBlocks 80, (684), 0⟩
  left :=
    .split (unitState 5 147 853809 28605 80 .enhanced false (684)) (InternalStep.mk 825552 28522 0) $
    .split (unitState 5 146 825552 56779 80 .cone false (0)) (InternalStep.mk 797963 56513 0) $
    .split (unitState 5 145 797963 84102 0 .cone false (0)) (InternalStep.mk 770849 83906 0) $
    .split (unitState 5 144 770849 111020 0 .cone false (0)) (InternalStep.mk 744264 110890 0) $
    .split (unitState 5 143 744264 137475 0 .cone false (0)) (InternalStep.mk 718289 137060 0) $
    .split (unitState 5 142 718289 163035 0 .cone false (0)) (InternalStep.mk 692747 163009 0) $
    .split (unitState 5 141 692747 188551 0 .cone false (0)) (InternalStep.mk 667776 188337 0) $
    .split (unitState 5 140 667776 213308 0 .cone false (0)) (InternalStep.mk 643293 213207 0) $
    .split (unitState 5 139 643293 237690 0 .cone false (0)) (InternalStep.mk 619384 237332 0) $
    .split (unitState 5 138 619384 261241 0 .cone false (0)) (InternalStep.mk 595953 260979 0) $
    .split (unitState 5 137 595953 284410 0 .cone false (0)) (InternalStep.mk 573071 283934 0) $
    .split (unitState 5 136 573071 306816 0 .cone false (0)) (InternalStep.mk 550562 306797 0) $
    .split (unitState 5 135 550562 329306 0 .cone false (0)) (InternalStep.mk 528552 329216 0) $
    .split (unitState 5 134 528552 351226 0 .cone false (0)) (InternalStep.mk 507056 350978 0) $
    .split (unitState 5 133 507056 372474 0 .cone false (0)) (InternalStep.mk 485982 372406 0) $
    .split (unitState 5 132 485982 393480 0 .cone false (0)) (InternalStep.mk 465366 393422 0) $
    .split (unitState 5 131 465366 414038 0 .cone false (0)) (InternalStep.mk 445269 413721 0) $
    .split (unitState 5 130 445269 433818 0 .cone false (0)) (InternalStep.mk 425581 433652 0) $
    .split (unitState 5 129 425581 453340 0 .cone false (0)) (InternalStep.mk 406350 453108 0) $
    .split (unitState 5 128 406350 472339 0 .cone false (0)) (InternalStep.mk 387520 472237 0) $
    .split (unitState 5 127 387520 491067 0 .cone false (0)) (InternalStep.mk 369189 490680 0) $
    .split (unitState 5 126 369189 509011 0 .cone false (0)) (InternalStep.mk 351225 508837 0) $
    .split (unitState 5 125 351225 526801 0 .cone false (0)) (InternalStep.mk 333650 526727 0) $
    .split (unitState 5 124 333650 544302 0 .cone false (0)) (InternalStep.mk 316479 544243 0) $
    .split (unitState 5 123 316479 561414 0 .cone false (0)) (InternalStep.mk 299751 561190 0) $
    .split (unitState 5 122 299751 577918 0 .cone false (0)) (InternalStep.mk 283406 577742 0) $
    .split (unitState 5 121 283406 594087 0 .cone false (0)) (InternalStep.mk 267410 594069 0) $
    .split (unitState 5 120 267410 610065 0 .cone false (0)) (InternalStep.mk 251814 609978 0) $
    .split (unitState 5 119 251814 625574 0 .cone false (0)) (InternalStep.mk 236691 625104 0) $
    .split (unitState 5 118 236691 640227 0 .cone false (0)) (InternalStep.mk 221840 640147 0) $
    .split (unitState 5 117 221840 654998 0 .cone false (0)) (InternalStep.mk 207441 654570 0) $
    .split (unitState 5 116 207441 668969 0 .cone false (0)) (InternalStep.mk 193314 668883 0) $
    .split (unitState 5 115 193314 683010 0 .cone false (0)) (InternalStep.mk 179538 682929 0) $
    .split (unitState 5 114 179538 696705 0 .cone false (0)) (InternalStep.mk 166098 696665 0) $
    .split (unitState 5 113 166098 710105 0 .cone false (0)) (InternalStep.mk 153002 710051 0) $
    .split (unitState 5 112 153002 723147 0 .cone false (0)) (InternalStep.mk 140252 723048 0) $
    .split (unitState 5 111 140252 735798 0 .cone false (0)) (InternalStep.mk 127872 735536 0) $
    .split (unitState 5 110 127872 747916 0 .cone false (0)) (InternalStep.mk 115797 747726 0) $
    .split (unitState 5 109 115797 759801 0 .cone false (0)) (InternalStep.mk 104095 759391 0) $
    .split (unitState 5 108 104095 771093 0 .cone false (0)) (InternalStep.mk 92610 771059 0) $
    .split (unitState 5 107 92610 782544 0 .cone false (0)) (InternalStep.mk 81427 782527 0) $
    .split (unitState 5 106 81427 793710 0 .cone false (0)) (InternalStep.mk 70543 793700 0) $
    .split (unitState 5 105 70543 804584 0 .cone false (0)) (InternalStep.mk 59976 804488 0) $
    .split (unitState 5 104 59976 815055 0 .cone false (0)) (InternalStep.mk 49686 815010 0) $
    .split (unitState 5 103 49686 825300 0 .cone false (0)) (InternalStep.mk 39758 824948 0) $
    .split (unitState 5 102 39758 834876 0 .cone false (0)) (InternalStep.mk 30039 834802 0) $
    .split (unitState 5 101 30039 844521 0 .cone false (0)) (InternalStep.mk 20604 844407 0) $
    .split (unitState 5 100 20604 853842 0 .cone false (0)) (InternalStep.mk 11420 853798 0) $
    .split (unitState 5 99 11420 862982 0 .cone false (0)) (InternalStep.mk 2574 862643 0) $
    .terminal (unitState 5 98 2574 871489 0 .cone false (0)) (.paired 847341 0 24148)
  right :=
    .split (unitState 148 4 28605 853809 80 .tangent true (0)) (InternalStep.mk 3 111443 0) $
    .split (unitState 148 3 3 140045 80 .cone true (0)) (InternalStep.mk 0 3722 0) $
    .terminal (unitState 148 2 0 3725 0 .cone true (0)) .square

def root_149_906157 : RootRecord where
  key := ⟨5, 149, 906157⟩
  split := ⟨false, 876736, 29421, unitBlocks 167, (-658), 0⟩
  left :=
    .split (unitState 5 148 876736 28920 167 .enhanced false (-658)) (InternalStep.mk 847929 28774 0) $
    .split (unitState 5 147 847929 57581 167 .cone false (0)) (InternalStep.mk 819819 57418 0) $
    .split (unitState 5 146 819819 85528 0 .cone false (0)) (InternalStep.mk 792123 85446 0) $
    .split (unitState 5 145 792123 113142 0 .cone false (0)) (InternalStep.mk 765049 112786 0) $
    .split (unitState 5 144 765049 139860 0 .cone false (0)) (InternalStep.mk 738432 139856 0) $
    .split (unitState 5 143 738432 166473 0 .cone false (0)) (InternalStep.mk 712426 166180 0) $
    .split (unitState 5 142 712426 192186 0 .cone false (0)) (InternalStep.mk 686925 191996 0) $
    .split (unitState 5 141 686925 217497 0 .cone false (0)) (InternalStep.mk 661995 217119 0) $
    .split (unitState 5 140 661995 242049 0 .cone false (0)) (InternalStep.mk 637518 241923 0) $
    .split (unitState 5 139 637518 266400 0 .cone false (0)) (InternalStep.mk 613546 266291 0) $
    .split (unitState 5 138 613546 290263 0 .cone false (0)) (InternalStep.mk 590088 290107 0) $
    .split (unitState 5 137 590088 313565 0 .cone false (0)) (InternalStep.mk 567180 313191 0) $
    .split (unitState 5 136 567180 336099 0 .cone false (0)) (InternalStep.mk 544680 336043 0) $
    .split (unitState 5 135 544680 358543 0 .cone false (0)) (InternalStep.mk 522747 358146 0) $
    .split (unitState 5 134 522747 380079 0 .cone false (0)) (InternalStep.mk 501227 379925 0) $
    .split (unitState 5 133 501227 401445 0 .cone false (0)) (InternalStep.mk 480263 400939 0) $
    .split (unitState 5 132 480263 421903 0 .cone false (0)) (InternalStep.mk 459657 421804 0) $
    .split (unitState 5 131 459657 442410 0 .cone false (0)) (InternalStep.mk 439505 442310 0) $
    .split (unitState 5 130 439505 462462 0 .cone false (0)) (InternalStep.mk 419796 462378 0) $
    .split (unitState 5 129 419796 482087 0 .cone false (0)) (InternalStep.mk 400545 481933 0) $
    .split (unitState 5 128 400545 501184 0 .cone false (0)) (InternalStep.mk 381696 501156 0) $
    .split (unitState 5 127 381696 520005 0 .cone false (0)) (InternalStep.mk 363347 519688 0) $
    .split (unitState 5 126 363347 538037 0 .cone false (0)) (InternalStep.mk 345366 537929 0) $
    .split (unitState 5 125 345366 555910 0 .cone false (0)) (InternalStep.mk 327775 555898 0) $
    .split (unitState 5 124 327775 573489 0 .cone false (0)) (InternalStep.mk 310589 573488 0) $
    .split (unitState 5 123 310589 590674 0 .cone false (0)) (InternalStep.mk 293847 590504 0) $
    .split (unitState 5 122 293847 607246 0 .cone false (0)) (InternalStep.mk 277489 607120 0) $
    .split (unitState 5 121 277489 623478 0 .cone false (0)) (InternalStep.mk 261602 623026 0) $
    .split (unitState 5 120 261602 638913 0 .cone false (0)) (InternalStep.mk 245994 638872 0) $
    .split (unitState 5 119 245994 654480 0 .cone false (0)) (InternalStep.mk 230860 654052 0) $
    .split (unitState 5 118 230860 669186 0 .cone false (0)) (InternalStep.mk 215999 669144 0) $
    .split (unitState 5 117 215999 684005 0 .cone false (0)) (InternalStep.mk 201591 683611 0) $
    .split (unitState 5 116 201591 698019 0 .cone false (0)) (InternalStep.mk 187456 697963 0) $
    .split (unitState 5 115 187456 712098 0 .cone false (0)) (InternalStep.mk 173673 712043 0) $
    .split (unitState 5 114 173673 725826 0 .cone false (0)) (InternalStep.mk 160227 725808 0) $
    .split (unitState 5 113 160227 739254 0 .cone false (0)) (InternalStep.mk 147126 739218 0) $
    .split (unitState 5 112 147126 752319 0 .cone false (0)) (InternalStep.mk 134372 752234 0) $
    .split (unitState 5 111 134372 764988 0 .cone false (0)) (InternalStep.mk 121989 764736 0) $
    .split (unitState 5 110 121989 777119 0 .cone false (0)) (InternalStep.mk 109912 776935 0) $
    .split (unitState 5 109 109912 789012 0 .cone false (0)) (InternalStep.mk 98209 788604 0) $
    .split (unitState 5 108 98209 800307 0 .cone false (0)) (InternalStep.mk 86724 800271 0) $
    .split (unitState 5 107 86724 811756 0 .cone false (0)) (InternalStep.mk 75542 811733 0) $
    .split (unitState 5 106 75542 822915 0 .cone false (0)) (InternalStep.mk 64660 822895 0) $
    .split (unitState 5 105 64660 833777 0 .cone false (0)) (InternalStep.mk 54096 833667 0) $
    .split (unitState 5 104 54096 844231 0 .cone false (0)) (InternalStep.mk 43810 844168 0) $
    .split (unitState 5 103 43810 854454 0 .cone false (0)) (InternalStep.mk 33887 854080 0) $
    .split (unitState 5 102 33887 864003 0 .cone false (0)) (InternalStep.mk 24174 863903 0) $
    .split (unitState 5 101 24174 873616 0 .cone false (0)) (InternalStep.mk 14746 873472 0) $
    .split (unitState 5 100 14746 882900 0 .cone false (0)) (InternalStep.mk 5570 882822 0) $
    .terminal (unitState 5 99 5570 891998 0 .cone false (0)) (.paired 878685 0 13313)
  right :=
    .split (unitState 149 4 28920 876736 167 .tangent true (0)) (InternalStep.mk 0 114029 0) $
    .split (unitState 149 3 0 142949 167 .cone true (0)) (InternalStep.mk 0 3775 0) $
    .terminal (unitState 149 2 0 3775 0 .cone true (0)) .square

def root_149_906158 : RootRecord where
  key := ⟨5, 149, 906158⟩
  split := ⟨false, 876737, 29421, unitBlocks 172, (88), 0⟩
  left :=
    .split (unitState 5 148 876737 28905 172 .enhanced false (88)) (InternalStep.mk 847892 28905 0) $
    .split (unitState 5 147 847892 57750 172 .cone false (0)) (InternalStep.mk 819819 57455 0) $
    .split (unitState 5 146 819819 85528 0 .cone false (0)) (InternalStep.mk 792123 85446 0) $
    .split (unitState 5 145 792123 113142 0 .cone false (0)) (InternalStep.mk 765049 112786 0) $
    .split (unitState 5 144 765049 139860 0 .cone false (0)) (InternalStep.mk 738432 139856 0) $
    .split (unitState 5 143 738432 166473 0 .cone false (0)) (InternalStep.mk 712426 166180 0) $
    .split (unitState 5 142 712426 192186 0 .cone false (0)) (InternalStep.mk 686925 191996 0) $
    .split (unitState 5 141 686925 217497 0 .cone false (0)) (InternalStep.mk 661995 217119 0) $
    .split (unitState 5 140 661995 242049 0 .cone false (0)) (InternalStep.mk 637518 241923 0) $
    .split (unitState 5 139 637518 266400 0 .cone false (0)) (InternalStep.mk 613546 266291 0) $
    .split (unitState 5 138 613546 290263 0 .cone false (0)) (InternalStep.mk 590088 290107 0) $
    .split (unitState 5 137 590088 313565 0 .cone false (0)) (InternalStep.mk 567180 313191 0) $
    .split (unitState 5 136 567180 336099 0 .cone false (0)) (InternalStep.mk 544680 336043 0) $
    .split (unitState 5 135 544680 358543 0 .cone false (0)) (InternalStep.mk 522747 358146 0) $
    .split (unitState 5 134 522747 380079 0 .cone false (0)) (InternalStep.mk 501227 379925 0) $
    .split (unitState 5 133 501227 401445 0 .cone false (0)) (InternalStep.mk 480263 400939 0) $
    .split (unitState 5 132 480263 421903 0 .cone false (0)) (InternalStep.mk 459657 421804 0) $
    .split (unitState 5 131 459657 442410 0 .cone false (0)) (InternalStep.mk 439505 442310 0) $
    .split (unitState 5 130 439505 462462 0 .cone false (0)) (InternalStep.mk 419796 462378 0) $
    .split (unitState 5 129 419796 482087 0 .cone false (0)) (InternalStep.mk 400545 481933 0) $
    .split (unitState 5 128 400545 501184 0 .cone false (0)) (InternalStep.mk 381696 501156 0) $
    .split (unitState 5 127 381696 520005 0 .cone false (0)) (InternalStep.mk 363347 519688 0) $
    .split (unitState 5 126 363347 538037 0 .cone false (0)) (InternalStep.mk 345366 537929 0) $
    .split (unitState 5 125 345366 555910 0 .cone false (0)) (InternalStep.mk 327775 555898 0) $
    .split (unitState 5 124 327775 573489 0 .cone false (0)) (InternalStep.mk 310589 573488 0) $
    .split (unitState 5 123 310589 590674 0 .cone false (0)) (InternalStep.mk 293847 590504 0) $
    .split (unitState 5 122 293847 607246 0 .cone false (0)) (InternalStep.mk 277489 607120 0) $
    .split (unitState 5 121 277489 623478 0 .cone false (0)) (InternalStep.mk 261602 623026 0) $
    .split (unitState 5 120 261602 638913 0 .cone false (0)) (InternalStep.mk 245994 638872 0) $
    .split (unitState 5 119 245994 654480 0 .cone false (0)) (InternalStep.mk 230860 654052 0) $
    .split (unitState 5 118 230860 669186 0 .cone false (0)) (InternalStep.mk 215999 669144 0) $
    .split (unitState 5 117 215999 684005 0 .cone false (0)) (InternalStep.mk 201591 683611 0) $
    .split (unitState 5 116 201591 698019 0 .cone false (0)) (InternalStep.mk 187456 697963 0) $
    .split (unitState 5 115 187456 712098 0 .cone false (0)) (InternalStep.mk 173673 712043 0) $
    .split (unitState 5 114 173673 725826 0 .cone false (0)) (InternalStep.mk 160227 725808 0) $
    .split (unitState 5 113 160227 739254 0 .cone false (0)) (InternalStep.mk 147126 739218 0) $
    .split (unitState 5 112 147126 752319 0 .cone false (0)) (InternalStep.mk 134372 752234 0) $
    .split (unitState 5 111 134372 764988 0 .cone false (0)) (InternalStep.mk 121989 764736 0) $
    .split (unitState 5 110 121989 777119 0 .cone false (0)) (InternalStep.mk 109912 776935 0) $
    .split (unitState 5 109 109912 789012 0 .cone false (0)) (InternalStep.mk 98209 788604 0) $
    .split (unitState 5 108 98209 800307 0 .cone false (0)) (InternalStep.mk 86724 800271 0) $
    .split (unitState 5 107 86724 811756 0 .cone false (0)) (InternalStep.mk 75542 811733 0) $
    .split (unitState 5 106 75542 822915 0 .cone false (0)) (InternalStep.mk 64660 822895 0) $
    .split (unitState 5 105 64660 833777 0 .cone false (0)) (InternalStep.mk 54096 833667 0) $
    .split (unitState 5 104 54096 844231 0 .cone false (0)) (InternalStep.mk 43810 844168 0) $
    .split (unitState 5 103 43810 854454 0 .cone false (0)) (InternalStep.mk 33887 854080 0) $
    .split (unitState 5 102 33887 864003 0 .cone false (0)) (InternalStep.mk 24174 863903 0) $
    .split (unitState 5 101 24174 873616 0 .cone false (0)) (InternalStep.mk 14746 873472 0) $
    .split (unitState 5 100 14746 882900 0 .cone false (0)) (InternalStep.mk 5570 882822 0) $
    .terminal (unitState 5 99 5570 891998 0 .cone false (0)) (.paired 878685 0 13313)
  right :=
    .split (unitState 149 4 28905 876737 172 .tangent true (0)) (InternalStep.mk 0 114029 0) $
    .split (unitState 149 3 0 142934 172 .cone true (0)) (InternalStep.mk 0 3775 0) $
    .terminal (unitState 149 2 0 3775 0 .cone true (0)) .square

def root_150_930129 : RootRecord where
  key := ⟨5, 150, 930129⟩
  split := ⟨false, 900124, 30005, unitBlocks 499, (-27), 0⟩
  left :=
    .split (unitState 5 149 900124 28508 499 .enhanced false (-27)) (InternalStep.mk 870756 28301 0) $
    .split (unitState 5 148 870756 57669 499 .cone false (0)) (InternalStep.mk 842305 57599 0) $
    .split (unitState 5 147 842305 86050 0 .cone false (0)) (InternalStep.mk 814086 85818 0) $
    .split (unitState 5 146 814086 114037 0 .cone false (0)) (InternalStep.mk 786429 113799 0) $
    .split (unitState 5 145 786429 141456 0 .cone false (0)) (InternalStep.mk 759394 140944 0) $
    .split (unitState 5 144 759394 167979 0 .cone false (0)) (InternalStep.mk 732780 167962 0) $
    .split (unitState 5 143 732780 194576 0 .cone false (0)) (InternalStep.mk 706706 194552 0) $
    .split (unitState 5 142 706706 220626 0 .cone false (0)) (InternalStep.mk 681174 220558 0) $
    .split (unitState 5 141 681174 246090 0 .cone false (0)) (InternalStep.mk 656214 245830 0) $
    .split (unitState 5 140 656214 270790 0 .cone false (0)) (InternalStep.mk 631708 270778 0) $
    .split (unitState 5 139 631708 295284 0 .cone false (0)) (InternalStep.mk 607847 294733 0) $
    .split (unitState 5 138 607847 318594 0 .cone false (0)) (InternalStep.mk 584361 318548 0) $
    .split (unitState 5 137 584361 342034 0 .cone false (0)) (InternalStep.mk 561426 341766 0) $
    .split (unitState 5 136 561426 364701 0 .cone false (0)) (InternalStep.mk 538934 364612 0) $
    .split (unitState 5 135 538934 387104 0 .cone false (0)) (InternalStep.mk 516942 386940 0) $
    .split (unitState 5 134 516942 408932 0 .cone false (0)) (InternalStep.mk 495398 408872 0) $
    .split (unitState 5 133 495398 430416 0 .cone false (0)) (InternalStep.mk 474411 430000 0) $
    .split (unitState 5 132 474411 450987 0 .cone false (0)) (InternalStep.mk 453783 450974 0) $
    .split (unitState 5 131 453783 471602 0 .cone false (0)) (InternalStep.mk 433610 471584 0) $
    .split (unitState 5 130 433610 491757 0 .cone false (0)) (InternalStep.mk 413881 491751 0) $
    .split (unitState 5 129 413881 511480 0 .cone false (0)) (InternalStep.mk 394611 511400 0) $
    .split (unitState 5 128 394611 530670 0 .cone false (0)) (InternalStep.mk 375776 530585 0) $
    .split (unitState 5 127 375776 549420 0 .cone false (0)) (InternalStep.mk 357378 549296 0) $
    .split (unitState 5 126 357378 567694 0 .cone false (0)) (InternalStep.mk 339381 567648 0) $
    .split (unitState 5 125 339381 585645 0 .cone false (0)) (InternalStep.mk 321900 585195 0) $
    .split (unitState 5 124 321900 602676 0 .cone false (0)) (InternalStep.mk 304730 602610 0) $
    .split (unitState 5 123 304730 619780 0 .cone false (0)) (InternalStep.mk 288066 619299 0) $
    .split (unitState 5 122 288066 635963 0 .cone false (0)) (InternalStep.mk 271694 635891 0) $
    .split (unitState 5 121 271694 652263 0 .cone false (0)) (InternalStep.mk 255794 651861 0) $
    .split (unitState 5 120 255794 667761 0 .cone false (0)) (InternalStep.mk 240204 667647 0) $
    .split (unitState 5 119 240204 683237 0 .cone false (0)) (InternalStep.mk 225029 682970 0) $
    .split (unitState 5 118 225029 698145 0 .cone false (0)) (InternalStep.mk 210158 698141 0) $
    .split (unitState 5 117 210158 713012 0 .cone false (0)) (InternalStep.mk 195741 712652 0) $
    .split (unitState 5 116 195741 727069 0 .cone false (0)) (InternalStep.mk 181598 727043 0) $
    .split (unitState 5 115 181598 741186 0 .cone false (0)) (InternalStep.mk 167808 741157 0) $
    .split (unitState 5 114 167808 754947 0 .cone false (0)) (InternalStep.mk 154413 754725 0) $
    .split (unitState 5 113 154413 768120 0 .cone false (0)) (InternalStep.mk 141363 767880 0) $
    .split (unitState 5 112 141363 780930 0 .cone false (0)) (InternalStep.mk 128604 780863 0) $
    .split (unitState 5 111 128604 793622 0 .cone false (0)) (InternalStep.mk 116217 793384 0) $
    .split (unitState 5 110 116217 805771 0 .cone false (0)) (InternalStep.mk 104137 805597 0) $
    .split (unitState 5 109 104137 817677 0 .cone false (0)) (InternalStep.mk 92432 817275 0) $
    .split (unitState 5 108 92432 828980 0 .cone false (0)) (InternalStep.mk 80946 828946 0) $
    .split (unitState 5 107 80946 840432 0 .cone false (0)) (InternalStep.mk 69764 840407 0) $
    .split (unitState 5 106 69764 851589 0 .cone false (0)) (InternalStep.mk 58883 851563 0) $
    .split (unitState 5 105 58883 862444 0 .cone false (0)) (InternalStep.mk 48321 862324 0) $
    .split (unitState 5 104 48321 872886 0 .cone false (0)) (InternalStep.mk 38038 872809 0) $
    .split (unitState 5 103 38038 883092 0 .cone false (0)) (InternalStep.mk 28119 882700 0) $
    .split (unitState 5 102 28119 892619 0 .cone false (0)) (InternalStep.mk 18411 892497 0) $
    .split (unitState 5 101 18411 902205 0 .cone false (0)) (InternalStep.mk 8989 902035 0) $
    .terminal (unitState 5 100 8989 911457 0 .cone false (0)) (.paired 910636 20 781)
  right :=
    .split (unitState 150 4 28508 900124 499 .tangent true (0)) (InternalStep.mk 4 115867 0) $
    .split (unitState 150 3 4 144371 499 .cone true (0)) (InternalStep.mk 1 3722 0) $
    .terminal (unitState 150 2 1 3725 0 .cone true (0)) .square

def root_150_930130 : RootRecord where
  key := ⟨5, 150, 930130⟩
  split := ⟨false, 900125, 30005, unitBlocks 504, (724), 0⟩
  left :=
    .split (unitState 5 149 900125 28493 504 .enhanced false (724)) (InternalStep.mk 870756 28285 0) $
    .split (unitState 5 148 870756 57654 504 .cone false (0)) (InternalStep.mk 842305 57599 0) $
    .split (unitState 5 147 842305 86050 0 .cone false (0)) (InternalStep.mk 814086 85818 0) $
    .split (unitState 5 146 814086 114037 0 .cone false (0)) (InternalStep.mk 786429 113799 0) $
    .split (unitState 5 145 786429 141456 0 .cone false (0)) (InternalStep.mk 759394 140944 0) $
    .split (unitState 5 144 759394 167979 0 .cone false (0)) (InternalStep.mk 732780 167962 0) $
    .split (unitState 5 143 732780 194576 0 .cone false (0)) (InternalStep.mk 706706 194552 0) $
    .split (unitState 5 142 706706 220626 0 .cone false (0)) (InternalStep.mk 681174 220558 0) $
    .split (unitState 5 141 681174 246090 0 .cone false (0)) (InternalStep.mk 656214 245830 0) $
    .split (unitState 5 140 656214 270790 0 .cone false (0)) (InternalStep.mk 631708 270778 0) $
    .split (unitState 5 139 631708 295284 0 .cone false (0)) (InternalStep.mk 607847 294733 0) $
    .split (unitState 5 138 607847 318594 0 .cone false (0)) (InternalStep.mk 584361 318548 0) $
    .split (unitState 5 137 584361 342034 0 .cone false (0)) (InternalStep.mk 561426 341766 0) $
    .split (unitState 5 136 561426 364701 0 .cone false (0)) (InternalStep.mk 538934 364612 0) $
    .split (unitState 5 135 538934 387104 0 .cone false (0)) (InternalStep.mk 516942 386940 0) $
    .split (unitState 5 134 516942 408932 0 .cone false (0)) (InternalStep.mk 495398 408872 0) $
    .split (unitState 5 133 495398 430416 0 .cone false (0)) (InternalStep.mk 474411 430000 0) $
    .split (unitState 5 132 474411 450987 0 .cone false (0)) (InternalStep.mk 453783 450974 0) $
    .split (unitState 5 131 453783 471602 0 .cone false (0)) (InternalStep.mk 433610 471584 0) $
    .split (unitState 5 130 433610 491757 0 .cone false (0)) (InternalStep.mk 413881 491751 0) $
    .split (unitState 5 129 413881 511480 0 .cone false (0)) (InternalStep.mk 394611 511400 0) $
    .split (unitState 5 128 394611 530670 0 .cone false (0)) (InternalStep.mk 375776 530585 0) $
    .split (unitState 5 127 375776 549420 0 .cone false (0)) (InternalStep.mk 357378 549296 0) $
    .split (unitState 5 126 357378 567694 0 .cone false (0)) (InternalStep.mk 339381 567648 0) $
    .split (unitState 5 125 339381 585645 0 .cone false (0)) (InternalStep.mk 321900 585195 0) $
    .split (unitState 5 124 321900 602676 0 .cone false (0)) (InternalStep.mk 304730 602610 0) $
    .split (unitState 5 123 304730 619780 0 .cone false (0)) (InternalStep.mk 288066 619299 0) $
    .split (unitState 5 122 288066 635963 0 .cone false (0)) (InternalStep.mk 271694 635891 0) $
    .split (unitState 5 121 271694 652263 0 .cone false (0)) (InternalStep.mk 255794 651861 0) $
    .split (unitState 5 120 255794 667761 0 .cone false (0)) (InternalStep.mk 240204 667647 0) $
    .split (unitState 5 119 240204 683237 0 .cone false (0)) (InternalStep.mk 225029 682970 0) $
    .split (unitState 5 118 225029 698145 0 .cone false (0)) (InternalStep.mk 210158 698141 0) $
    .split (unitState 5 117 210158 713012 0 .cone false (0)) (InternalStep.mk 195741 712652 0) $
    .split (unitState 5 116 195741 727069 0 .cone false (0)) (InternalStep.mk 181598 727043 0) $
    .split (unitState 5 115 181598 741186 0 .cone false (0)) (InternalStep.mk 167808 741157 0) $
    .split (unitState 5 114 167808 754947 0 .cone false (0)) (InternalStep.mk 154413 754725 0) $
    .split (unitState 5 113 154413 768120 0 .cone false (0)) (InternalStep.mk 141363 767880 0) $
    .split (unitState 5 112 141363 780930 0 .cone false (0)) (InternalStep.mk 128604 780863 0) $
    .split (unitState 5 111 128604 793622 0 .cone false (0)) (InternalStep.mk 116217 793384 0) $
    .split (unitState 5 110 116217 805771 0 .cone false (0)) (InternalStep.mk 104137 805597 0) $
    .split (unitState 5 109 104137 817677 0 .cone false (0)) (InternalStep.mk 92432 817275 0) $
    .split (unitState 5 108 92432 828980 0 .cone false (0)) (InternalStep.mk 80946 828946 0) $
    .split (unitState 5 107 80946 840432 0 .cone false (0)) (InternalStep.mk 69764 840407 0) $
    .split (unitState 5 106 69764 851589 0 .cone false (0)) (InternalStep.mk 58883 851563 0) $
    .split (unitState 5 105 58883 862444 0 .cone false (0)) (InternalStep.mk 48321 862324 0) $
    .split (unitState 5 104 48321 872886 0 .cone false (0)) (InternalStep.mk 38038 872809 0) $
    .split (unitState 5 103 38038 883092 0 .cone false (0)) (InternalStep.mk 28119 882700 0) $
    .split (unitState 5 102 28119 892619 0 .cone false (0)) (InternalStep.mk 18411 892497 0) $
    .split (unitState 5 101 18411 902205 0 .cone false (0)) (InternalStep.mk 8989 902035 0) $
    .terminal (unitState 5 100 8989 911457 0 .cone false (0)) (.paired 910636 20 781)
  right :=
    .split (unitState 150 4 28493 900125 504 .tangent true (0)) (InternalStep.mk 4 115867 0) $
    .split (unitState 150 3 4 144356 504 .cone true (0)) (InternalStep.mk 1 3722 0) $
    .terminal (unitState 150 2 1 3725 0 .cone true (0)) .square

def root_151_954572 : RootRecord where
  key := ⟨5, 151, 954572⟩
  split := ⟨false, 923976, 30596, unitBlocks 430, (-504), 0⟩
  left :=
    .split (unitState 5 150 923976 29306 430 .enhanced false (-504)) (InternalStep.mk 894030 29080 0) $
    .split (unitState 5 149 894030 59026 430 .cone false (0)) (InternalStep.mk 864945 58980 0) $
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
    .split (unitState 151 4 29306 923976 430 .tangent true (0)) (InternalStep.mk 0 118630 0) $
    .split (unitState 151 3 0 147936 430 .cone true (0)) (InternalStep.mk 0 3876 0) $
    .terminal (unitState 151 2 0 3876 0 .cone true (0)) .square

def records18 : List RootRecord := [root_147_859609, root_148_882653, root_148_882654, root_149_906157, root_149_906158, root_150_930129, root_150_930130, root_151_954572]

set_option maxHeartbeats 6000000 in
private theorem records18_checked_impl : records18.all RootRecord.degreeFiveChecked = true := by decide +kernel

theorem records18_checked : records18.all RootRecord.degreeFiveChecked = true := records18_checked_impl

end
end BDD.GeneralDegree.DegreeFive.Bridge
