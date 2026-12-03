module

public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Support

import all Mathlib.Data.List.Sort

namespace BDD.GeneralDegree.DegreeFive.Bridge

@[expose] public section
open UnitTransfer

set_option maxRecDepth 8192

def root_143_771913 : RootRecord where
  key := ⟨5, 143, 771913⟩
  split := ⟨false, 745834, 26079, unitBlocks 497, (284), 0⟩
  left :=
    .split (unitState 5 142 745834 24588 497 .enhanced false (284)) (InternalStep.mk 720295 24557 0) $
    .split (unitState 5 141 720295 50096 497 .cone false (0)) (InternalStep.mk 695694 49909 0) $
    .split (unitState 5 140 695694 74510 0 .cone false (0)) (InternalStep.mk 671188 74506 0) $
    .split (unitState 5 139 671188 99012 0 .cone false (0)) (InternalStep.mk 647323 98485 0) $
    .split (unitState 5 138 647323 122350 0 .cone false (0)) (InternalStep.mk 623829 122344 0) $
    .split (unitState 5 137 623829 145838 0 .cone false (0)) (InternalStep.mk 600882 145626 0) $
    .split (unitState 5 136 600882 168573 0 .cone false (0)) (InternalStep.mk 578374 168556 0) $
    .split (unitState 5 135 578374 191064 0 .cone false (0)) (InternalStep.mk 556362 190988 0) $
    .split (unitState 5 134 556362 213000 0 .cone false (0)) (InternalStep.mk 534861 212778 0) $
    .split (unitState 5 133 534861 234279 0 .cone false (0)) (InternalStep.mk 513779 234249 0) $
    .split (unitState 5 132 513779 255331 0 .cone false (0)) (InternalStep.mk 493152 255323 0) $
    .split (unitState 5 131 493152 275950 0 .cone false (0)) (InternalStep.mk 473041 275695 0) $
    .split (unitState 5 130 473041 295806 0 .cone false (0)) (InternalStep.mk 453336 295714 0) $
    .split (unitState 5 129 453336 315419 0 .cone false (0)) (InternalStep.mk 434085 315273 0) $
    .split (unitState 5 128 434085 334524 0 .cone false (0)) (InternalStep.mk 415232 334520 0) $
    .split (unitState 5 127 415232 353373 0 .cone false (0)) (InternalStep.mk 396875 353096 0) $
    .split (unitState 5 126 396875 371453 0 .cone false (0)) (InternalStep.mk 378882 371401 0) $
    .split (unitState 5 125 378882 389394 0 .cone false (0)) (InternalStep.mk 361400 388958 0) $
    .split (unitState 5 124 361400 406440 0 .cone false (0)) (InternalStep.mk 344224 406408 0) $
    .split (unitState 5 123 344224 423584 0 .cone false (0)) (InternalStep.mk 327549 423157 0) $
    .split (unitState 5 122 327549 439832 0 .cone false (0)) (InternalStep.mk 311222 439592 0) $
    .split (unitState 5 121 311222 455919 0 .cone false (0)) (InternalStep.mk 295240 455853 0) $
    .split (unitState 5 120 295240 471835 0 .cone false (0)) (InternalStep.mk 279624 471835 0) $
    .split (unitState 5 119 279624 487451 0 .cone false (0)) (InternalStep.mk 264418 487318 0) $
    .split (unitState 5 118 264418 502524 0 .cone false (0)) (InternalStep.mk 249570 502440 0) $
    .split (unitState 5 117 249570 517288 0 .cone false (0)) (InternalStep.mk 235170 516872 0) $
    .split (unitState 5 116 235170 531272 0 .cone false (0)) (InternalStep.mk 221038 531214 0) $
    .split (unitState 5 115 221038 545346 0 .cone false (0)) (InternalStep.mk 207253 545309 0) $
    .split (unitState 5 114 207253 559094 0 .cone false (0)) (InternalStep.mk 193857 558888 0) $
    .split (unitState 5 113 193857 572284 0 .cone false (0)) (InternalStep.mk 180800 572084 0) $
    .split (unitState 5 112 180800 585141 0 .cone false (0)) (InternalStep.mk 168028 585138 0) $
    .split (unitState 5 111 168028 597910 0 .cone false (0)) (InternalStep.mk 155622 597760 0) $
    .split (unitState 5 110 155622 610166 0 .cone false (0)) (InternalStep.mk 143517 610104 0) $
    .split (unitState 5 109 143517 622209 0 .cone false (0)) (InternalStep.mk 131781 621943 0) $
    .split (unitState 5 108 131781 633679 0 .cone false (0)) (InternalStep.mk 120312 633591 0) $
    .split (unitState 5 107 120312 645060 0 .cone false (0)) (InternalStep.mk 109140 645009 0) $
    .split (unitState 5 106 109140 656181 0 .cone false (0)) (InternalStep.mk 98262 656157 0) $
    .split (unitState 5 105 98262 667035 0 .cone false (0)) (InternalStep.mk 87696 666945 0) $
    .split (unitState 5 104 87696 677511 0 .cone false (0)) (InternalStep.mk 77402 677492 0) $
    .split (unitState 5 103 77402 687786 0 .cone false (0)) (InternalStep.mk 67465 687480 0) $
    .split (unitState 5 102 67465 697417 0 .cone false (0)) (InternalStep.mk 57732 697409 0) $
    .split (unitState 5 101 57732 707142 0 .cone false (0)) (InternalStep.mk 48278 707114 0) $
    .split (unitState 5 100 48278 716568 0 .cone false (0)) (InternalStep.mk 39095 716531 0) $
    .split (unitState 5 99 39095 725714 0 .cone false (0)) (InternalStep.mk 30195 725600 0) $
    .split (unitState 5 98 30195 734500 0 .cone false (0)) (InternalStep.mk 21560 734360 0) $
    .split (unitState 5 97 21560 742995 0 .cone false (0)) (InternalStep.mk 13192 742801 0) $
    .split (unitState 5 96 13192 751169 0 .cone false (0)) (InternalStep.mk 5040 751103 0) $
    .terminal (unitState 5 95 5040 759255 0 .cone false (0)) (.paired 747835 19 11382)
  right :=
    .split (unitState 143 4 24588 745834 497 .tangent true (0)) (InternalStep.mk 0 100941 0) $
    .split (unitState 143 3 0 125529 497 .cone true (0)) (InternalStep.mk 0 3480 0) $
    .terminal (unitState 143 2 0 3480 0 .cone true (0)) .square

def root_144_793176 : RootRecord where
  key := ⟨5, 144, 793176⟩
  split := ⟨false, 766559, 26617, unitBlocks 199, (-133), 0⟩
  left :=
    .split (unitState 5 143 766559 26020 199 .enhanced false (-133)) (InternalStep.mk 740597 25560 0) $
    .split (unitState 5 142 740597 51522 199 .cone false (0)) (InternalStep.mk 715254 51307 0) $
    .split (unitState 5 141 715254 76650 0 .cone false (0)) (InternalStep.mk 690336 76230 0) $
    .split (unitState 5 140 690336 101148 0 .cone false (0)) (InternalStep.mk 665833 101131 0) $
    .split (unitState 5 139 665833 125634 0 .cone false (0)) (InternalStep.mk 641902 125368 0) $
    .split (unitState 5 138 641902 149299 0 .cone false (0)) (InternalStep.mk 618447 149137 0) $
    .split (unitState 5 137 618447 172592 0 .cone false (0)) (InternalStep.mk 595539 172224 0) $
    .split (unitState 5 136 595539 195132 0 .cone false (0)) (InternalStep.mk 573036 195094 0) $
    .split (unitState 5 135 573036 217597 0 .cone false (0)) (InternalStep.mk 551097 217230 0) $
    .split (unitState 5 134 551097 239169 0 .cone false (0)) (InternalStep.mk 529568 239057 0) $
    .split (unitState 5 133 529568 260586 0 .cone false (0)) (InternalStep.mk 508592 260134 0) $
    .split (unitState 5 132 508592 281110 0 .cone false (0)) (InternalStep.mk 487971 281077 0) $
    .split (unitState 5 131 487971 301698 0 .cone false (0)) (InternalStep.mk 467801 301676 0) $
    .split (unitState 5 130 467801 321846 0 .cone false (0)) (InternalStep.mk 448136 321594 0) $
    .split (unitState 5 129 448136 341259 0 .cone false (0)) (InternalStep.mk 428925 340953 0) $
    .split (unitState 5 128 428925 360164 0 .cone false (0)) (InternalStep.mk 410080 360127 0) $
    .split (unitState 5 127 410080 378972 0 .cone false (0)) (InternalStep.mk 391668 378912 0) $
    .split (unitState 5 126 391668 397324 0 .cone false (0)) (InternalStep.mk 373716 397108 0) $
    .split (unitState 5 125 373716 415060 0 .cone false (0)) (InternalStep.mk 356150 414956 0) $
    .split (unitState 5 124 356150 432522 0 .cone false (0)) (InternalStep.mk 338985 432445 0) $
    .split (unitState 5 123 338985 449610 0 .cone false (0)) (InternalStep.mk 322260 449380 0) $
    .split (unitState 5 122 322260 466105 0 .cone false (0)) (InternalStep.mk 305915 465935 0) $
    .split (unitState 5 121 305915 482280 0 .cone false (0)) (InternalStep.mk 289916 482280 0) $
    .split (unitState 5 120 289916 498279 0 .cone false (0)) (InternalStep.mk 274314 498222 0) $
    .split (unitState 5 119 274314 513824 0 .cone false (0)) (InternalStep.mk 259182 513396 0) $
    .split (unitState 5 118 259182 528528 0 .cone false (0)) (InternalStep.mk 244319 528502 0) $
    .split (unitState 5 117 244319 543365 0 .cone false (0)) (InternalStep.mk 229905 543003 0) $
    .split (unitState 5 116 229905 557417 0 .cone false (0)) (InternalStep.mk 215760 557409 0) $
    .split (unitState 5 115 215760 571554 0 .cone false (0)) (InternalStep.mk 202078 571107 0) $
    .split (unitState 5 114 202078 584789 0 .cone false (0)) (InternalStep.mk 188670 584629 0) $
    .split (unitState 5 113 188670 598037 0 .cone false (0)) (InternalStep.mk 175602 597879 0) $
    .split (unitState 5 112 175602 610947 0 .cone false (0)) (InternalStep.mk 162848 610871 0) $
    .split (unitState 5 111 162848 623625 0 .cone false (0)) (InternalStep.mk 150405 623620 0) $
    .split (unitState 5 110 150405 636063 0 .cone false (0)) (InternalStep.mk 138292 636031 0) $
    .split (unitState 5 109 138292 648144 0 .cone false (0)) (InternalStep.mk 126549 647904 0) $
    .split (unitState 5 108 126549 659647 0 .cone false (0)) (InternalStep.mk 115074 659581 0) $
    .split (unitState 5 107 115074 671056 0 .cone false (0)) (InternalStep.mk 103897 671023 0) $
    .split (unitState 5 106 103897 682200 0 .cone false (0)) (InternalStep.mk 93015 682190 0) $
    .split (unitState 5 105 93015 693072 0 .cone false (0)) (InternalStep.mk 82446 692992 0) $
    .split (unitState 5 104 82446 703561 0 .cone false (0)) (InternalStep.mk 72150 703548 0) $
    .split (unitState 5 103 72150 713844 0 .cone false (0)) (InternalStep.mk 62212 713540 0) $
    .split (unitState 5 102 62212 723478 0 .cone false (0)) (InternalStep.mk 52479 723468 0) $
    .split (unitState 5 101 52479 733201 0 .cone false (0)) (InternalStep.mk 43026 733167 0) $
    .split (unitState 5 100 43026 742620 0 .cone false (0)) (InternalStep.mk 33845 742573 0) $
    .split (unitState 5 99 33845 751754 0 .cone false (0)) (InternalStep.mk 24948 751626 0) $
    .split (unitState 5 98 24948 760523 0 .cone false (0)) (InternalStep.mk 16317 760365 0) $
    .split (unitState 5 97 16317 768996 0 .cone false (0)) (InternalStep.mk 7954 768780 0) $
    .terminal (unitState 5 96 7954 777143 0 .cone false (0)) (.paired 776291 0 852)
  right :=
    .split (unitState 144 4 26020 766559 199 .tangent true (0)) (InternalStep.mk 1 102942 0) $
    .split (unitState 144 3 1 128961 199 .cone true (0)) (InternalStep.mk 1 3432 0) $
    .terminal (unitState 144 2 1 3432 0 .cone true (0)) .square

def root_144_793177 : RootRecord where
  key := ⟨5, 144, 793177⟩
  split := ⟨false, 766560, 26617, unitBlocks 204, (588), 0⟩
  left :=
    .split (unitState 5 143 766560 26005 204 .enhanced false (588)) (InternalStep.mk 740597 25544 0) $
    .split (unitState 5 142 740597 51507 204 .cone false (0)) (InternalStep.mk 715254 51307 0) $
    .split (unitState 5 141 715254 76650 0 .cone false (0)) (InternalStep.mk 690336 76230 0) $
    .split (unitState 5 140 690336 101148 0 .cone false (0)) (InternalStep.mk 665833 101131 0) $
    .split (unitState 5 139 665833 125634 0 .cone false (0)) (InternalStep.mk 641902 125368 0) $
    .split (unitState 5 138 641902 149299 0 .cone false (0)) (InternalStep.mk 618447 149137 0) $
    .split (unitState 5 137 618447 172592 0 .cone false (0)) (InternalStep.mk 595539 172224 0) $
    .split (unitState 5 136 595539 195132 0 .cone false (0)) (InternalStep.mk 573036 195094 0) $
    .split (unitState 5 135 573036 217597 0 .cone false (0)) (InternalStep.mk 551097 217230 0) $
    .split (unitState 5 134 551097 239169 0 .cone false (0)) (InternalStep.mk 529568 239057 0) $
    .split (unitState 5 133 529568 260586 0 .cone false (0)) (InternalStep.mk 508592 260134 0) $
    .split (unitState 5 132 508592 281110 0 .cone false (0)) (InternalStep.mk 487971 281077 0) $
    .split (unitState 5 131 487971 301698 0 .cone false (0)) (InternalStep.mk 467801 301676 0) $
    .split (unitState 5 130 467801 321846 0 .cone false (0)) (InternalStep.mk 448136 321594 0) $
    .split (unitState 5 129 448136 341259 0 .cone false (0)) (InternalStep.mk 428925 340953 0) $
    .split (unitState 5 128 428925 360164 0 .cone false (0)) (InternalStep.mk 410080 360127 0) $
    .split (unitState 5 127 410080 378972 0 .cone false (0)) (InternalStep.mk 391668 378912 0) $
    .split (unitState 5 126 391668 397324 0 .cone false (0)) (InternalStep.mk 373716 397108 0) $
    .split (unitState 5 125 373716 415060 0 .cone false (0)) (InternalStep.mk 356150 414956 0) $
    .split (unitState 5 124 356150 432522 0 .cone false (0)) (InternalStep.mk 338985 432445 0) $
    .split (unitState 5 123 338985 449610 0 .cone false (0)) (InternalStep.mk 322260 449380 0) $
    .split (unitState 5 122 322260 466105 0 .cone false (0)) (InternalStep.mk 305915 465935 0) $
    .split (unitState 5 121 305915 482280 0 .cone false (0)) (InternalStep.mk 289916 482280 0) $
    .split (unitState 5 120 289916 498279 0 .cone false (0)) (InternalStep.mk 274314 498222 0) $
    .split (unitState 5 119 274314 513824 0 .cone false (0)) (InternalStep.mk 259182 513396 0) $
    .split (unitState 5 118 259182 528528 0 .cone false (0)) (InternalStep.mk 244319 528502 0) $
    .split (unitState 5 117 244319 543365 0 .cone false (0)) (InternalStep.mk 229905 543003 0) $
    .split (unitState 5 116 229905 557417 0 .cone false (0)) (InternalStep.mk 215760 557409 0) $
    .split (unitState 5 115 215760 571554 0 .cone false (0)) (InternalStep.mk 202078 571107 0) $
    .split (unitState 5 114 202078 584789 0 .cone false (0)) (InternalStep.mk 188670 584629 0) $
    .split (unitState 5 113 188670 598037 0 .cone false (0)) (InternalStep.mk 175602 597879 0) $
    .split (unitState 5 112 175602 610947 0 .cone false (0)) (InternalStep.mk 162848 610871 0) $
    .split (unitState 5 111 162848 623625 0 .cone false (0)) (InternalStep.mk 150405 623620 0) $
    .split (unitState 5 110 150405 636063 0 .cone false (0)) (InternalStep.mk 138292 636031 0) $
    .split (unitState 5 109 138292 648144 0 .cone false (0)) (InternalStep.mk 126549 647904 0) $
    .split (unitState 5 108 126549 659647 0 .cone false (0)) (InternalStep.mk 115074 659581 0) $
    .split (unitState 5 107 115074 671056 0 .cone false (0)) (InternalStep.mk 103897 671023 0) $
    .split (unitState 5 106 103897 682200 0 .cone false (0)) (InternalStep.mk 93015 682190 0) $
    .split (unitState 5 105 93015 693072 0 .cone false (0)) (InternalStep.mk 82446 692992 0) $
    .split (unitState 5 104 82446 703561 0 .cone false (0)) (InternalStep.mk 72150 703548 0) $
    .split (unitState 5 103 72150 713844 0 .cone false (0)) (InternalStep.mk 62212 713540 0) $
    .split (unitState 5 102 62212 723478 0 .cone false (0)) (InternalStep.mk 52479 723468 0) $
    .split (unitState 5 101 52479 733201 0 .cone false (0)) (InternalStep.mk 43026 733167 0) $
    .split (unitState 5 100 43026 742620 0 .cone false (0)) (InternalStep.mk 33845 742573 0) $
    .split (unitState 5 99 33845 751754 0 .cone false (0)) (InternalStep.mk 24948 751626 0) $
    .split (unitState 5 98 24948 760523 0 .cone false (0)) (InternalStep.mk 16317 760365 0) $
    .split (unitState 5 97 16317 768996 0 .cone false (0)) (InternalStep.mk 7954 768780 0) $
    .terminal (unitState 5 96 7954 777143 0 .cone false (0)) (.paired 776291 0 852)
  right :=
    .split (unitState 144 4 26005 766560 204 .tangent true (0)) (InternalStep.mk 1 102942 0) $
    .split (unitState 144 3 1 128946 204 .cone true (0)) (InternalStep.mk 1 3432 0) $
    .terminal (unitState 144 2 1 3432 0 .cone true (0)) .square

def root_145_814876 : RootRecord where
  key := ⟨5, 145, 814876⟩
  split := ⟨false, 787713, 27163, unitBlocks 267, (-54), 0⟩
  left :=
    .split (unitState 5 144 787713 26362 267 .enhanced false (-54)) (InternalStep.mk 761112 26301 0) $
    .split (unitState 5 143 761112 52902 267 .cone false (0)) (InternalStep.mk 735306 52620 0) $
    .split (unitState 5 142 735306 78426 0 .cone false (0)) (InternalStep.mk 709787 78312 0) $
    .split (unitState 5 141 709787 103831 0 .cone false (0)) (InternalStep.mk 684837 103537 0) $
    .split (unitState 5 140 684837 128487 0 .cone false (0)) (InternalStep.mk 660338 128453 0) $
    .split (unitState 5 139 660338 152952 0 .cone false (0)) (InternalStep.mk 636342 152943 0) $
    .split (unitState 5 138 636342 176939 0 .cone false (0)) (InternalStep.mk 612858 176891 0) $
    .split (unitState 5 137 612858 200375 0 .cone false (0)) (InternalStep.mk 589922 200117 0) $
    .split (unitState 5 136 589922 223053 0 .cone false (0)) (InternalStep.mk 567426 222986 0) $
    .split (unitState 5 135 567426 245482 0 .cone false (0)) (InternalStep.mk 545427 245352 0) $
    .split (unitState 5 134 545427 267351 0 .cone false (0)) (InternalStep.mk 523873 267337 0) $
    .split (unitState 5 133 523873 288891 0 .cone false (0)) (InternalStep.mk 502873 288533 0) $
    .split (unitState 5 132 502873 309533 0 .cone false (0)) (InternalStep.mk 482262 309459 0) $
    .split (unitState 5 131 482262 330070 0 .cone false (0)) (InternalStep.mk 462168 329745 0) $
    .split (unitState 5 130 462168 349839 0 .cone false (0)) (InternalStep.mk 442481 349673 0) $
    .split (unitState 5 129 442481 369360 0 .cone false (0)) (InternalStep.mk 423249 369136 0) $
    .split (unitState 5 128 423249 388368 0 .cone false (0)) (InternalStep.mk 404416 388282 0) $
    .split (unitState 5 127 404416 407115 0 .cone false (0)) (InternalStep.mk 386080 406752 0) $
    .split (unitState 5 126 386080 425088 0 .cone false (0)) (InternalStep.mk 368109 424946 0) $
    .split (unitState 5 125 368109 442917 0 .cone false (0)) (InternalStep.mk 350525 442883 0) $
    .split (unitState 5 124 350525 460467 0 .cone false (0)) (InternalStep.mk 333343 460456 0) $
    .split (unitState 5 123 333343 477638 0 .cone false (0)) (InternalStep.mk 316602 477470 0) $
    .split (unitState 5 122 316602 494211 0 .cone false (0)) (InternalStep.mk 300242 494099 0) $
    .split (unitState 5 121 300242 510459 0 .cone false (0)) (InternalStep.mk 284350 510033 0) $
    .split (unitState 5 120 284350 525925 0 .cone false (0)) (InternalStep.mk 268734 525922 0) $
    .split (unitState 5 119 268734 541538 0 .cone false (0)) (InternalStep.mk 253589 541160 0) $
    .split (unitState 5 118 253589 556305 0 .cone false (0)) (InternalStep.mk 238773 556091 0) $
    .split (unitState 5 117 238773 570907 0 .cone false (0)) (InternalStep.mk 224289 570821 0) $
    .split (unitState 5 116 224289 585305 0 .cone false (0)) (InternalStep.mk 210163 585220 0) $
    .split (unitState 5 115 210163 599346 0 .cone false (0)) (InternalStep.mk 196443 599048 0) $
    .split (unitState 5 114 196443 612768 0 .cone false (0)) (InternalStep.mk 183027 612638 0) $
    .split (unitState 5 113 183027 626054 0 .cone false (0)) (InternalStep.mk 169952 625922 0) $
    .split (unitState 5 112 169952 638997 0 .cone false (0)) (InternalStep.mk 157192 638943 0) $
    .split (unitState 5 111 157192 651703 0 .cone false (0)) (InternalStep.mk 144855 651276 0) $
    .split (unitState 5 110 144855 663613 0 .cone false (0)) (InternalStep.mk 132737 663599 0) $
    .split (unitState 5 109 132737 675717 0 .cone false (0)) (InternalStep.mk 120990 675491 0) $
    .split (unitState 5 108 120990 687238 0 .cone false (0)) (InternalStep.mk 109512 687182 0) $
    .split (unitState 5 107 109512 698660 0 .cone false (0)) (InternalStep.mk 98333 698633 0) $
    .split (unitState 5 106 98333 709812 0 .cone false (0)) (InternalStep.mk 87450 709804 0) $
    .split (unitState 5 105 87450 720687 0 .cone false (0)) (InternalStep.mk 76881 720605 0) $
    .split (unitState 5 104 76881 731174 0 .cone false (0)) (InternalStep.mk 66586 731155 0) $
    .split (unitState 5 103 66586 741450 0 .cone false (0)) (InternalStep.mk 56650 741136 0) $
    .split (unitState 5 102 56650 751072 0 .cone false (0)) (InternalStep.mk 46920 751048 0) $
    .split (unitState 5 101 46920 760778 0 .cone false (0)) (InternalStep.mk 37471 760726 0) $
    .split (unitState 5 100 37471 770175 0 .cone false (0)) (InternalStep.mk 28295 770106 0) $
    .split (unitState 5 99 28295 779282 0 .cone false (0)) (InternalStep.mk 19404 779128 0) $
    .split (unitState 5 98 19404 788019 0 .cone false (0)) (InternalStep.mk 10780 787831 0) $
    .split (unitState 5 97 10780 796455 0 .cone false (0)) (InternalStep.mk 2425 796205 0) $
    .terminal (unitState 5 96 2425 804560 0 .cone false (0)) (.paired 781820 0 22740)
  right :=
    .split (unitState 145 4 26362 787713 267 .tangent true (0)) (InternalStep.mk 0 105186 0) $
    .split (unitState 145 3 0 131548 267 .cone true (0)) (InternalStep.mk 0 3577 0) $
    .terminal (unitState 145 2 0 3577 0 .cone true (0)) .square

def root_145_814877 : RootRecord where
  key := ⟨5, 145, 814877⟩
  split := ⟨false, 787714, 27163, unitBlocks 272, (672), 0⟩
  left :=
    .split (unitState 5 144 787714 26347 272 .enhanced false (672)) (InternalStep.mk 761112 26285 0) $
    .split (unitState 5 143 761112 52887 272 .cone false (0)) (InternalStep.mk 735306 52620 0) $
    .split (unitState 5 142 735306 78426 0 .cone false (0)) (InternalStep.mk 709787 78312 0) $
    .split (unitState 5 141 709787 103831 0 .cone false (0)) (InternalStep.mk 684837 103537 0) $
    .split (unitState 5 140 684837 128487 0 .cone false (0)) (InternalStep.mk 660338 128453 0) $
    .split (unitState 5 139 660338 152952 0 .cone false (0)) (InternalStep.mk 636342 152943 0) $
    .split (unitState 5 138 636342 176939 0 .cone false (0)) (InternalStep.mk 612858 176891 0) $
    .split (unitState 5 137 612858 200375 0 .cone false (0)) (InternalStep.mk 589922 200117 0) $
    .split (unitState 5 136 589922 223053 0 .cone false (0)) (InternalStep.mk 567426 222986 0) $
    .split (unitState 5 135 567426 245482 0 .cone false (0)) (InternalStep.mk 545427 245352 0) $
    .split (unitState 5 134 545427 267351 0 .cone false (0)) (InternalStep.mk 523873 267337 0) $
    .split (unitState 5 133 523873 288891 0 .cone false (0)) (InternalStep.mk 502873 288533 0) $
    .split (unitState 5 132 502873 309533 0 .cone false (0)) (InternalStep.mk 482262 309459 0) $
    .split (unitState 5 131 482262 330070 0 .cone false (0)) (InternalStep.mk 462168 329745 0) $
    .split (unitState 5 130 462168 349839 0 .cone false (0)) (InternalStep.mk 442481 349673 0) $
    .split (unitState 5 129 442481 369360 0 .cone false (0)) (InternalStep.mk 423249 369136 0) $
    .split (unitState 5 128 423249 388368 0 .cone false (0)) (InternalStep.mk 404416 388282 0) $
    .split (unitState 5 127 404416 407115 0 .cone false (0)) (InternalStep.mk 386080 406752 0) $
    .split (unitState 5 126 386080 425088 0 .cone false (0)) (InternalStep.mk 368109 424946 0) $
    .split (unitState 5 125 368109 442917 0 .cone false (0)) (InternalStep.mk 350525 442883 0) $
    .split (unitState 5 124 350525 460467 0 .cone false (0)) (InternalStep.mk 333343 460456 0) $
    .split (unitState 5 123 333343 477638 0 .cone false (0)) (InternalStep.mk 316602 477470 0) $
    .split (unitState 5 122 316602 494211 0 .cone false (0)) (InternalStep.mk 300242 494099 0) $
    .split (unitState 5 121 300242 510459 0 .cone false (0)) (InternalStep.mk 284350 510033 0) $
    .split (unitState 5 120 284350 525925 0 .cone false (0)) (InternalStep.mk 268734 525922 0) $
    .split (unitState 5 119 268734 541538 0 .cone false (0)) (InternalStep.mk 253589 541160 0) $
    .split (unitState 5 118 253589 556305 0 .cone false (0)) (InternalStep.mk 238773 556091 0) $
    .split (unitState 5 117 238773 570907 0 .cone false (0)) (InternalStep.mk 224289 570821 0) $
    .split (unitState 5 116 224289 585305 0 .cone false (0)) (InternalStep.mk 210163 585220 0) $
    .split (unitState 5 115 210163 599346 0 .cone false (0)) (InternalStep.mk 196443 599048 0) $
    .split (unitState 5 114 196443 612768 0 .cone false (0)) (InternalStep.mk 183027 612638 0) $
    .split (unitState 5 113 183027 626054 0 .cone false (0)) (InternalStep.mk 169952 625922 0) $
    .split (unitState 5 112 169952 638997 0 .cone false (0)) (InternalStep.mk 157192 638943 0) $
    .split (unitState 5 111 157192 651703 0 .cone false (0)) (InternalStep.mk 144855 651276 0) $
    .split (unitState 5 110 144855 663613 0 .cone false (0)) (InternalStep.mk 132737 663599 0) $
    .split (unitState 5 109 132737 675717 0 .cone false (0)) (InternalStep.mk 120990 675491 0) $
    .split (unitState 5 108 120990 687238 0 .cone false (0)) (InternalStep.mk 109512 687182 0) $
    .split (unitState 5 107 109512 698660 0 .cone false (0)) (InternalStep.mk 98333 698633 0) $
    .split (unitState 5 106 98333 709812 0 .cone false (0)) (InternalStep.mk 87450 709804 0) $
    .split (unitState 5 105 87450 720687 0 .cone false (0)) (InternalStep.mk 76881 720605 0) $
    .split (unitState 5 104 76881 731174 0 .cone false (0)) (InternalStep.mk 66586 731155 0) $
    .split (unitState 5 103 66586 741450 0 .cone false (0)) (InternalStep.mk 56650 741136 0) $
    .split (unitState 5 102 56650 751072 0 .cone false (0)) (InternalStep.mk 46920 751048 0) $
    .split (unitState 5 101 46920 760778 0 .cone false (0)) (InternalStep.mk 37471 760726 0) $
    .split (unitState 5 100 37471 770175 0 .cone false (0)) (InternalStep.mk 28295 770106 0) $
    .split (unitState 5 99 28295 779282 0 .cone false (0)) (InternalStep.mk 19404 779128 0) $
    .split (unitState 5 98 19404 788019 0 .cone false (0)) (InternalStep.mk 10780 787831 0) $
    .split (unitState 5 97 10780 796455 0 .cone false (0)) (InternalStep.mk 2425 796205 0) $
    .terminal (unitState 5 96 2425 804560 0 .cone false (0)) (.paired 781820 0 22740)
  right :=
    .split (unitState 145 4 26347 787714 272 .tangent true (0)) (InternalStep.mk 0 105186 0) $
    .split (unitState 145 3 0 131533 272 .cone true (0)) (InternalStep.mk 0 3577 0) $
    .terminal (unitState 145 2 0 3577 0 .cone true (0)) .square

def root_146_837018 : RootRecord where
  key := ⟨5, 146, 837018⟩
  split := ⟨false, 809302, 27716, unitBlocks 95, (-147), 0⟩
  left :=
    .split (unitState 5 145 809302 27431 95 .enhanced false (-147)) (InternalStep.mk 782159 27354 0) $
    .split (unitState 5 144 782159 54497 95 .cone false (0)) (InternalStep.mk 755640 54392 0) $
    .split (unitState 5 143 755640 80911 0 .cone false (0)) (InternalStep.mk 729586 80812 0) $
    .split (unitState 5 142 729586 106866 0 .cone false (0)) (InternalStep.mk 704107 106592 0) $
    .split (unitState 5 141 704107 132071 0 .cone false (0)) (InternalStep.mk 679197 131617 0) $
    .split (unitState 5 140 679197 156527 0 .cone false (0)) (InternalStep.mk 654703 156472 0) $
    .split (unitState 5 139 654703 180966 0 .cone false (0)) (InternalStep.mk 630782 180658 0) $
    .split (unitState 5 138 630782 204579 0 .cone false (0)) (InternalStep.mk 607338 204371 0) $
    .split (unitState 5 137 607338 227815 0 .cone false (0)) (InternalStep.mk 584442 227397 0) $
    .split (unitState 5 136 584442 250293 0 .cone false (0)) (InternalStep.mk 561952 250201 0) $
    .split (unitState 5 135 561952 272691 0 .cone false (0)) (InternalStep.mk 540027 272266 0) $
    .split (unitState 5 134 540027 294191 0 .cone false (0)) (InternalStep.mk 518513 294017 0) $
    .split (unitState 5 133 518513 315531 0 .cone false (0)) (InternalStep.mk 497553 315013 0) $
    .split (unitState 5 132 497553 335973 0 .cone false (0)) (InternalStep.mk 476949 335870 0) $
    .split (unitState 5 131 476949 356474 0 .cone false (0)) (InternalStep.mk 456797 356378 0) $
    .split (unitState 5 130 456797 376530 0 .cone false (0)) (InternalStep.mk 437086 376458 0) $
    .split (unitState 5 129 437086 396169 0 .cone false (0)) (InternalStep.mk 417831 396035 0) $
    .split (unitState 5 128 417831 415290 0 .cone false (0)) (InternalStep.mk 398976 415290 0) $
    .split (unitState 5 127 398976 434145 0 .cone false (0)) (InternalStep.mk 380619 433864 0) $
    .split (unitState 5 126 380619 452221 0 .cone false (0)) (InternalStep.mk 362628 452157 0) $
    .split (unitState 5 125 362628 470148 0 .cone false (0)) (InternalStep.mk 345150 469692 0) $
    .split (unitState 5 124 345150 487170 0 .cone false (0)) (InternalStep.mk 327980 487110 0) $
    .split (unitState 5 123 327980 504280 0 .cone false (0)) (InternalStep.mk 311313 503817 0) $
    .split (unitState 5 122 311313 520484 0 .cone false (0)) (InternalStep.mk 294935 520442 0) $
    .split (unitState 5 121 294935 536820 0 .cone false (0)) (InternalStep.mk 279026 536460 0) $
    .split (unitState 5 120 279026 552369 0 .cone false (0)) (InternalStep.mk 263424 552309 0) $
    .split (unitState 5 119 263424 567911 0 .cone false (0)) (InternalStep.mk 248234 567710 0) $
    .split (unitState 5 118 248234 582900 0 .cone false (0)) (InternalStep.mk 233404 582740 0) $
    .split (unitState 5 117 233404 597570 0 .cone false (0)) (InternalStep.mk 218907 597534 0) $
    .split (unitState 5 116 218907 612031 0 .cone false (0)) (InternalStep.mk 204769 611992 0) $
    .split (unitState 5 115 204769 626130 0 .cone false (0)) (InternalStep.mk 191038 625874 0) $
    .split (unitState 5 114 191038 639605 0 .cone false (0)) (InternalStep.mk 177612 639513 0) $
    .split (unitState 5 113 177612 652939 0 .cone false (0)) (InternalStep.mk 164528 652841 0) $
    .split (unitState 5 112 164528 665925 0 .cone false (0)) (InternalStep.mk 151760 665901 0) $
    .split (unitState 5 111 151760 678669 0 .cone false (0)) (InternalStep.mk 139416 678268 0) $
    .split (unitState 5 110 139416 690612 0 .cone false (0)) (InternalStep.mk 127347 690402 0) $
    .split (unitState 5 109 127347 702471 0 .cone false (0)) (InternalStep.mk 115649 702049 0) $
    .split (unitState 5 108 115649 713747 0 .cone false (0)) (InternalStep.mk 104166 713709 0) $
    .split (unitState 5 107 104166 725192 0 .cone false (0)) (InternalStep.mk 92983 725179 0) $
    .split (unitState 5 106 92983 736362 0 .cone false (0)) (InternalStep.mk 82150 736154 0) $
    .split (unitState 5 105 82150 746987 0 .cone false (0)) (InternalStep.mk 71631 746705 0) $
    .split (unitState 5 104 71631 757224 0 .cone false (0)) (InternalStep.mk 61334 757211 0) $
    .split (unitState 5 103 61334 767508 0 .cone false (0)) (InternalStep.mk 51397 767196 0) $
    .split (unitState 5 102 51397 777133 0 .cone false (0)) (InternalStep.mk 41667 777107 0) $
    .split (unitState 5 101 41667 786837 0 .cone false (0)) (InternalStep.mk 32219 786779 0) $
    .split (unitState 5 100 32219 796227 0 .cone false (0)) (InternalStep.mk 23045 796148 0) $
    .split (unitState 5 99 23045 805322 0 .cone false (0)) (InternalStep.mk 14157 805154 0) $
    .split (unitState 5 98 14157 814042 0 .cone false (0)) (InternalStep.mk 5488 814030 0) $
    .terminal (unitState 5 97 5488 822699 0 .cone false (0)) (.paired 811097 0 11602)
  right :=
    .split (unitState 146 4 27431 809302 95 .tangent true (0)) (InternalStep.mk 2 107135 0) $
    .split (unitState 146 3 2 134564 95 .cone true (0)) (InternalStep.mk 0 3624 0) $
    .terminal (unitState 146 2 0 3626 0 .cone true (0)) .square

def root_146_837019 : RootRecord where
  key := ⟨5, 146, 837019⟩
  split := ⟨false, 809303, 27716, unitBlocks 100, (584), 0⟩
  left :=
    .split (unitState 5 145 809303 27416 100 .enhanced false (584)) (InternalStep.mk 782159 27338 0) $
    .split (unitState 5 144 782159 54482 100 .cone false (0)) (InternalStep.mk 755640 54392 0) $
    .split (unitState 5 143 755640 80911 0 .cone false (0)) (InternalStep.mk 729586 80812 0) $
    .split (unitState 5 142 729586 106866 0 .cone false (0)) (InternalStep.mk 704107 106592 0) $
    .split (unitState 5 141 704107 132071 0 .cone false (0)) (InternalStep.mk 679197 131617 0) $
    .split (unitState 5 140 679197 156527 0 .cone false (0)) (InternalStep.mk 654703 156472 0) $
    .split (unitState 5 139 654703 180966 0 .cone false (0)) (InternalStep.mk 630782 180658 0) $
    .split (unitState 5 138 630782 204579 0 .cone false (0)) (InternalStep.mk 607338 204371 0) $
    .split (unitState 5 137 607338 227815 0 .cone false (0)) (InternalStep.mk 584442 227397 0) $
    .split (unitState 5 136 584442 250293 0 .cone false (0)) (InternalStep.mk 561952 250201 0) $
    .split (unitState 5 135 561952 272691 0 .cone false (0)) (InternalStep.mk 540027 272266 0) $
    .split (unitState 5 134 540027 294191 0 .cone false (0)) (InternalStep.mk 518513 294017 0) $
    .split (unitState 5 133 518513 315531 0 .cone false (0)) (InternalStep.mk 497553 315013 0) $
    .split (unitState 5 132 497553 335973 0 .cone false (0)) (InternalStep.mk 476949 335870 0) $
    .split (unitState 5 131 476949 356474 0 .cone false (0)) (InternalStep.mk 456797 356378 0) $
    .split (unitState 5 130 456797 376530 0 .cone false (0)) (InternalStep.mk 437086 376458 0) $
    .split (unitState 5 129 437086 396169 0 .cone false (0)) (InternalStep.mk 417831 396035 0) $
    .split (unitState 5 128 417831 415290 0 .cone false (0)) (InternalStep.mk 398976 415290 0) $
    .split (unitState 5 127 398976 434145 0 .cone false (0)) (InternalStep.mk 380619 433864 0) $
    .split (unitState 5 126 380619 452221 0 .cone false (0)) (InternalStep.mk 362628 452157 0) $
    .split (unitState 5 125 362628 470148 0 .cone false (0)) (InternalStep.mk 345150 469692 0) $
    .split (unitState 5 124 345150 487170 0 .cone false (0)) (InternalStep.mk 327980 487110 0) $
    .split (unitState 5 123 327980 504280 0 .cone false (0)) (InternalStep.mk 311313 503817 0) $
    .split (unitState 5 122 311313 520484 0 .cone false (0)) (InternalStep.mk 294935 520442 0) $
    .split (unitState 5 121 294935 536820 0 .cone false (0)) (InternalStep.mk 279026 536460 0) $
    .split (unitState 5 120 279026 552369 0 .cone false (0)) (InternalStep.mk 263424 552309 0) $
    .split (unitState 5 119 263424 567911 0 .cone false (0)) (InternalStep.mk 248234 567710 0) $
    .split (unitState 5 118 248234 582900 0 .cone false (0)) (InternalStep.mk 233404 582740 0) $
    .split (unitState 5 117 233404 597570 0 .cone false (0)) (InternalStep.mk 218907 597534 0) $
    .split (unitState 5 116 218907 612031 0 .cone false (0)) (InternalStep.mk 204769 611992 0) $
    .split (unitState 5 115 204769 626130 0 .cone false (0)) (InternalStep.mk 191038 625874 0) $
    .split (unitState 5 114 191038 639605 0 .cone false (0)) (InternalStep.mk 177612 639513 0) $
    .split (unitState 5 113 177612 652939 0 .cone false (0)) (InternalStep.mk 164528 652841 0) $
    .split (unitState 5 112 164528 665925 0 .cone false (0)) (InternalStep.mk 151760 665901 0) $
    .split (unitState 5 111 151760 678669 0 .cone false (0)) (InternalStep.mk 139416 678268 0) $
    .split (unitState 5 110 139416 690612 0 .cone false (0)) (InternalStep.mk 127347 690402 0) $
    .split (unitState 5 109 127347 702471 0 .cone false (0)) (InternalStep.mk 115649 702049 0) $
    .split (unitState 5 108 115649 713747 0 .cone false (0)) (InternalStep.mk 104166 713709 0) $
    .split (unitState 5 107 104166 725192 0 .cone false (0)) (InternalStep.mk 92983 725179 0) $
    .split (unitState 5 106 92983 736362 0 .cone false (0)) (InternalStep.mk 82150 736154 0) $
    .split (unitState 5 105 82150 746987 0 .cone false (0)) (InternalStep.mk 71631 746705 0) $
    .split (unitState 5 104 71631 757224 0 .cone false (0)) (InternalStep.mk 61334 757211 0) $
    .split (unitState 5 103 61334 767508 0 .cone false (0)) (InternalStep.mk 51397 767196 0) $
    .split (unitState 5 102 51397 777133 0 .cone false (0)) (InternalStep.mk 41667 777107 0) $
    .split (unitState 5 101 41667 786837 0 .cone false (0)) (InternalStep.mk 32219 786779 0) $
    .split (unitState 5 100 32219 796227 0 .cone false (0)) (InternalStep.mk 23045 796148 0) $
    .split (unitState 5 99 23045 805322 0 .cone false (0)) (InternalStep.mk 14157 805154 0) $
    .split (unitState 5 98 14157 814042 0 .cone false (0)) (InternalStep.mk 5488 814030 0) $
    .terminal (unitState 5 97 5488 822699 0 .cone false (0)) (.paired 811097 0 11602)
  right :=
    .split (unitState 146 4 27416 809303 100 .tangent true (0)) (InternalStep.mk 2 107135 0) $
    .split (unitState 146 3 2 134549 100 .cone true (0)) (InternalStep.mk 0 3624 0) $
    .terminal (unitState 146 2 0 3626 0 .cone true (0)) .square

def root_147_859608 : RootRecord where
  key := ⟨5, 147, 859608⟩
  split := ⟨false, 831331, 28277, unitBlocks 233, (-392), 0⟩
  left :=
    .split (unitState 5 146 831331 27578 233 .enhanced false (-392)) (InternalStep.mk 803657 27415 0) $
    .split (unitState 5 145 803657 55089 233 .cone false (0)) (InternalStep.mk 776794 54596 0) $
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
    .split (unitState 147 4 27578 831331 233 .tangent true (0)) (InternalStep.mk 2 109329 0) $
    .split (unitState 147 3 2 136905 233 .cone true (0)) (InternalStep.mk 1 3576 0) $
    .terminal (unitState 147 2 1 3577 0 .cone true (0)) .square

def records17 : List RootRecord := [root_143_771913, root_144_793176, root_144_793177, root_145_814876, root_145_814877, root_146_837018, root_146_837019, root_147_859608]

set_option maxHeartbeats 6000000 in
private theorem records17_checked_impl : records17.all RootRecord.degreeFiveChecked = true := by decide +kernel

theorem records17_checked : records17.all RootRecord.degreeFiveChecked = true := records17_checked_impl

end
end BDD.GeneralDegree.DegreeFive.Bridge
