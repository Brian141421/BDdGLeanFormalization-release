module

public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Support

import all Mathlib.Data.List.Sort

namespace BDD.GeneralDegree.DegreeFive.Bridge

@[expose] public section
open UnitTransfer

set_option maxRecDepth 8192

def root_135_616813 : RootRecord where
  key := ⟨5, 135, 616813⟩
  split := ⟨false, 594783, 22030, unitBlocks 519, (60), 0⟩
  left :=
    .split (unitState 5 134 594783 20473 519 .enhanced false (60)) (InternalStep.mk 573252 20382 0) $
    .split (unitState 5 133 573252 41913 519 .cone false (0)) (InternalStep.mk 552615 41682 0) $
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
    .split (unitState 135 4 20473 594783 519 .tangent true (0)) (InternalStep.mk 2 84903 0) $
    .split (unitState 135 3 2 105374 519 .cone true (0)) (InternalStep.mk 1 3014 0) $
    .terminal (unitState 135 2 1 3015 0 .cone true (0)) .square

def root_136_634794 : RootRecord where
  key := ⟨5, 136, 634794⟩
  split := ⟨false, 612283, 22511, unitBlocks 295, (-429), 0⟩
  left :=
    .split (unitState 5 135 612283 21626 295 .enhanced false (-429)) (InternalStep.mk 590382 21122 0) $
    .split (unitState 5 134 590382 43023 295 .cone false (0)) (InternalStep.mk 569098 42832 0) $
    .split (unitState 5 133 569098 64116 0 .cone false (0)) (InternalStep.mk 548093 63788 0) $
    .split (unitState 5 132 548093 84793 0 .cone false (0)) (InternalStep.mk 527472 84769 0) $
    .split (unitState 5 131 527472 105390 0 .cone false (0)) (InternalStep.mk 507363 105135 0) $
    .split (unitState 5 130 507363 125244 0 .cone false (0)) (InternalStep.mk 487656 125168 0) $
    .split (unitState 5 129 487656 144875 0 .cone false (0)) (InternalStep.mk 468399 144761 0) $
    .split (unitState 5 128 468399 164018 0 .cone false (0)) (InternalStep.mk 449568 163935 0) $
    .split (unitState 5 127 449568 182766 0 .cone false (0)) (InternalStep.mk 431165 182680 0) $
    .split (unitState 5 126 431165 201083 0 .cone false (0)) (InternalStep.mk 413217 200861 0) $
    .split (unitState 5 125 413217 218809 0 .cone false (0)) (InternalStep.mk 395650 218719 0) $
    .split (unitState 5 124 395650 236286 0 .cone false (0)) (InternalStep.mk 378479 236243 0) $
    .split (unitState 5 123 378479 253414 0 .cone false (0)) (InternalStep.mk 361743 253238 0) $
    .split (unitState 5 122 361743 269974 0 .cone false (0)) (InternalStep.mk 345382 269878 0) $
    .split (unitState 5 121 345382 286239 0 .cone false (0)) (InternalStep.mk 329483 285853 0) $
    .split (unitState 5 120 329483 301752 0 .cone false (0)) (InternalStep.mk 313884 301694 0) $
    .split (unitState 5 119 313884 317293 0 .cone false (0)) (InternalStep.mk 298690 317122 0) $
    .split (unitState 5 118 298690 332316 0 .cone false (0)) (InternalStep.mk 283849 332214 0) $
    .split (unitState 5 117 283849 347055 0 .cone false (0)) (InternalStep.mk 269451 346641 0) $
    .split (unitState 5 116 269451 361039 0 .cone false (0)) (InternalStep.mk 255316 361003 0) $
    .split (unitState 5 115 255316 375138 0 .cone false (0)) (InternalStep.mk 241638 374687 0) $
    .split (unitState 5 114 241638 388365 0 .cone false (0)) (InternalStep.mk 228228 388225 0) $
    .split (unitState 5 113 228228 401635 0 .cone false (0)) (InternalStep.mk 215152 401521 0) $
    .split (unitState 5 112 215152 414597 0 .cone false (0)) (InternalStep.mk 202384 414589 0) $
    .split (unitState 5 111 202384 427357 0 .cone false (0)) (InternalStep.mk 190032 427004 0) $
    .split (unitState 5 110 190032 439356 0 .cone false (0)) (InternalStep.mk 177947 439226 0) $
    .split (unitState 5 109 177947 451311 0 .cone false (0)) (InternalStep.mk 166225 451001 0) $
    .split (unitState 5 108 166225 462723 0 .cone false (0)) (InternalStep.mk 154737 462722 0) $
    .split (unitState 5 107 154737 474210 0 .cone false (0)) (InternalStep.mk 143594 474056 0) $
    .split (unitState 5 106 143594 485199 0 .cone false (0)) (InternalStep.mk 132765 484993 0) $
    .split (unitState 5 105 132765 495822 0 .cone false (0)) (InternalStep.mk 122241 495578 0) $
    .split (unitState 5 104 122241 506102 0 .cone false (0)) (InternalStep.mk 111956 506060 0) $
    .split (unitState 5 103 111956 516345 0 .cone false (0)) (InternalStep.mk 101970 516246 0) $
    .split (unitState 5 102 101970 526232 0 .cone false (0)) (InternalStep.mk 92259 526150 0) $
    .split (unitState 5 101 92259 535861 0 .cone false (0)) (InternalStep.mk 82820 535787 0) $
    .split (unitState 5 100 82820 545226 0 .cone false (0)) (InternalStep.mk 73645 545171 0) $
    .split (unitState 5 99 73645 554346 0 .cone false (0)) (InternalStep.mk 64746 554242 0) $
    .split (unitState 5 98 64746 563141 0 .cone false (0)) (InternalStep.mk 56105 563039 0) $
    .split (unitState 5 97 56105 571680 0 .cone false (0)) (InternalStep.mk 47724 571552 0) $
    .split (unitState 5 96 47724 579933 0 .cone false (0)) (InternalStep.mk 39576 579866 0) $
    .split (unitState 5 95 39576 588014 0 .cone false (0)) (InternalStep.mk 31749 587640 0) $
    .split (unitState 5 94 31749 595467 0 .cone false (0)) (InternalStep.mk 24111 595289 0) $
    .split (unitState 5 93 24111 602927 0 .cone false (0)) (InternalStep.mk 16740 602617 0) $
    .split (unitState 5 92 16740 609988 0 .cone false (0)) (InternalStep.mk 9522 609978 0) $
    .split (unitState 5 91 9522 617196 0 .cone false (0)) (InternalStep.mk 2548 617107 0) $
    .terminal (unitState 5 90 2548 624081 0 .cone false (0)) (.paired 607352 18 16693)
  right :=
    .split (unitState 136 4 21626 612283 295 .tangent true (0)) (InternalStep.mk 1 86885 0) $
    .split (unitState 136 3 1 108510 295 .cone true (0)) (InternalStep.mk 0 3150 0) $
    .terminal (unitState 136 2 0 3151 0 .cone true (0)) .square

def root_136_634795 : RootRecord where
  key := ⟨5, 136, 634795⟩
  split := ⟨false, 612284, 22511, unitBlocks 300, (252), 0⟩
  left :=
    .split (unitState 5 135 612284 21611 300 .enhanced false (252)) (InternalStep.mk 590382 21106 0) $
    .split (unitState 5 134 590382 43008 300 .cone false (0)) (InternalStep.mk 569098 42832 0) $
    .split (unitState 5 133 569098 64116 0 .cone false (0)) (InternalStep.mk 548093 63788 0) $
    .split (unitState 5 132 548093 84793 0 .cone false (0)) (InternalStep.mk 527472 84769 0) $
    .split (unitState 5 131 527472 105390 0 .cone false (0)) (InternalStep.mk 507363 105135 0) $
    .split (unitState 5 130 507363 125244 0 .cone false (0)) (InternalStep.mk 487656 125168 0) $
    .split (unitState 5 129 487656 144875 0 .cone false (0)) (InternalStep.mk 468399 144761 0) $
    .split (unitState 5 128 468399 164018 0 .cone false (0)) (InternalStep.mk 449568 163935 0) $
    .split (unitState 5 127 449568 182766 0 .cone false (0)) (InternalStep.mk 431165 182680 0) $
    .split (unitState 5 126 431165 201083 0 .cone false (0)) (InternalStep.mk 413217 200861 0) $
    .split (unitState 5 125 413217 218809 0 .cone false (0)) (InternalStep.mk 395650 218719 0) $
    .split (unitState 5 124 395650 236286 0 .cone false (0)) (InternalStep.mk 378479 236243 0) $
    .split (unitState 5 123 378479 253414 0 .cone false (0)) (InternalStep.mk 361743 253238 0) $
    .split (unitState 5 122 361743 269974 0 .cone false (0)) (InternalStep.mk 345382 269878 0) $
    .split (unitState 5 121 345382 286239 0 .cone false (0)) (InternalStep.mk 329483 285853 0) $
    .split (unitState 5 120 329483 301752 0 .cone false (0)) (InternalStep.mk 313884 301694 0) $
    .split (unitState 5 119 313884 317293 0 .cone false (0)) (InternalStep.mk 298690 317122 0) $
    .split (unitState 5 118 298690 332316 0 .cone false (0)) (InternalStep.mk 283849 332214 0) $
    .split (unitState 5 117 283849 347055 0 .cone false (0)) (InternalStep.mk 269451 346641 0) $
    .split (unitState 5 116 269451 361039 0 .cone false (0)) (InternalStep.mk 255316 361003 0) $
    .split (unitState 5 115 255316 375138 0 .cone false (0)) (InternalStep.mk 241638 374687 0) $
    .split (unitState 5 114 241638 388365 0 .cone false (0)) (InternalStep.mk 228228 388225 0) $
    .split (unitState 5 113 228228 401635 0 .cone false (0)) (InternalStep.mk 215152 401521 0) $
    .split (unitState 5 112 215152 414597 0 .cone false (0)) (InternalStep.mk 202384 414589 0) $
    .split (unitState 5 111 202384 427357 0 .cone false (0)) (InternalStep.mk 190032 427004 0) $
    .split (unitState 5 110 190032 439356 0 .cone false (0)) (InternalStep.mk 177947 439226 0) $
    .split (unitState 5 109 177947 451311 0 .cone false (0)) (InternalStep.mk 166225 451001 0) $
    .split (unitState 5 108 166225 462723 0 .cone false (0)) (InternalStep.mk 154737 462722 0) $
    .split (unitState 5 107 154737 474210 0 .cone false (0)) (InternalStep.mk 143594 474056 0) $
    .split (unitState 5 106 143594 485199 0 .cone false (0)) (InternalStep.mk 132765 484993 0) $
    .split (unitState 5 105 132765 495822 0 .cone false (0)) (InternalStep.mk 122241 495578 0) $
    .split (unitState 5 104 122241 506102 0 .cone false (0)) (InternalStep.mk 111956 506060 0) $
    .split (unitState 5 103 111956 516345 0 .cone false (0)) (InternalStep.mk 101970 516246 0) $
    .split (unitState 5 102 101970 526232 0 .cone false (0)) (InternalStep.mk 92259 526150 0) $
    .split (unitState 5 101 92259 535861 0 .cone false (0)) (InternalStep.mk 82820 535787 0) $
    .split (unitState 5 100 82820 545226 0 .cone false (0)) (InternalStep.mk 73645 545171 0) $
    .split (unitState 5 99 73645 554346 0 .cone false (0)) (InternalStep.mk 64746 554242 0) $
    .split (unitState 5 98 64746 563141 0 .cone false (0)) (InternalStep.mk 56105 563039 0) $
    .split (unitState 5 97 56105 571680 0 .cone false (0)) (InternalStep.mk 47724 571552 0) $
    .split (unitState 5 96 47724 579933 0 .cone false (0)) (InternalStep.mk 39576 579866 0) $
    .split (unitState 5 95 39576 588014 0 .cone false (0)) (InternalStep.mk 31749 587640 0) $
    .split (unitState 5 94 31749 595467 0 .cone false (0)) (InternalStep.mk 24111 595289 0) $
    .split (unitState 5 93 24111 602927 0 .cone false (0)) (InternalStep.mk 16740 602617 0) $
    .split (unitState 5 92 16740 609988 0 .cone false (0)) (InternalStep.mk 9522 609978 0) $
    .split (unitState 5 91 9522 617196 0 .cone false (0)) (InternalStep.mk 2548 617107 0) $
    .terminal (unitState 5 90 2548 624081 0 .cone false (0)) (.paired 607352 18 16693)
  right :=
    .split (unitState 136 4 21611 612284 300 .tangent true (0)) (InternalStep.mk 1 86885 0) $
    .split (unitState 136 3 1 108495 300 .cone true (0)) (InternalStep.mk 0 3150 0) $
    .terminal (unitState 136 2 0 3151 0 .cone true (0)) .square

def root_137_653166 : RootRecord where
  key := ⟨5, 137, 653166⟩
  split := ⟨false, 630167, 22999, unitBlocks 91, (-462), 0⟩
  left :=
    .split (unitState 5 136 630167 22726 91 .enhanced false (-462)) (InternalStep.mk 607682 22628 0) $
    .split (unitState 5 135 607682 45113 91 .cone false (0)) (InternalStep.mk 585792 44832 0) $
    .split (unitState 5 134 585792 66722 0 .cone false (0)) (InternalStep.mk 564274 66574 0) $
    .split (unitState 5 133 564274 88092 0 .cone false (0)) (InternalStep.mk 543305 87620 0) $
    .split (unitState 5 132 543305 108589 0 .cone false (0)) (InternalStep.mk 522687 108552 0) $
    .split (unitState 5 131 522687 129170 0 .cone false (0)) (InternalStep.mk 502516 129160 0) $
    .split (unitState 5 130 502516 149331 0 .cone false (0)) (InternalStep.mk 482846 149107 0) $
    .split (unitState 5 129 482846 168777 0 .cone false (0)) (InternalStep.mk 463626 168515 0) $
    .split (unitState 5 128 463626 187735 0 .cone false (0)) (InternalStep.mk 444800 187631 0) $
    .split (unitState 5 127 444800 206457 0 .cone false (0)) (InternalStep.mk 426466 206096 0) $
    .split (unitState 5 126 426466 224430 0 .cone false (0)) (InternalStep.mk 408492 224310 0) $
    .split (unitState 5 125 408492 242284 0 .cone false (0)) (InternalStep.mk 391025 241796 0) $
    .split (unitState 5 124 391025 259263 0 .cone false (0)) (InternalStep.mk 373860 259195 0) $
    .split (unitState 5 123 373860 276360 0 .cone false (0)) (InternalStep.mk 357192 275913 0) $
    .split (unitState 5 122 357192 292581 0 .cone false (0)) (InternalStep.mk 340807 292579 0) $
    .split (unitState 5 121 340807 308964 0 .cone false (0)) (InternalStep.mk 324885 308668 0) $
    .split (unitState 5 120 324885 324590 0 .cone false (0)) (InternalStep.mk 309294 324499 0) $
    .split (unitState 5 119 309294 340090 0 .cone false (0)) (InternalStep.mk 294168 339648 0) $
    .split (unitState 5 118 294168 354774 0 .cone false (0)) (InternalStep.mk 279306 354754 0) $
    .split (unitState 5 117 279306 369616 0 .cone false (0)) (InternalStep.mk 264888 369280 0) $
    .split (unitState 5 116 264888 383698 0 .cone false (0)) (InternalStep.mk 250763 383621 0) $
    .split (unitState 5 115 250763 397746 0 .cone false (0)) (InternalStep.mk 237038 397480 0) $
    .split (unitState 5 114 237038 411205 0 .cone false (0)) (InternalStep.mk 223611 411131 0) $
    .split (unitState 5 113 223611 424558 0 .cone false (0)) (InternalStep.mk 210519 424506 0) $
    .split (unitState 5 112 210519 437598 0 .cone false (0)) (InternalStep.mk 197764 437537 0) $
    .split (unitState 5 111 197764 450292 0 .cone false (0)) (InternalStep.mk 185370 450104 0) $
    .split (unitState 5 110 185370 462498 0 .cone false (0)) (InternalStep.mk 173272 462418 0) $
    .split (unitState 5 109 173272 474516 0 .cone false (0)) (InternalStep.mk 161538 474252 0) $
    .split (unitState 5 108 161538 485986 0 .cone false (0)) (InternalStep.mk 150066 485920 0) $
    .split (unitState 5 107 150066 497392 0 .cone false (0)) (InternalStep.mk 138886 497383 0) $
    .split (unitState 5 106 138886 508563 0 .cone false (0)) (InternalStep.mk 128048 508391 0) $
    .split (unitState 5 105 128048 519229 0 .cone false (0)) (InternalStep.mk 117516 519015 0) $
    .split (unitState 5 104 117516 529547 0 .cone false (0)) (InternalStep.mk 107224 529531 0) $
    .split (unitState 5 103 107224 539823 0 .cone false (0)) (InternalStep.mk 97232 539746 0) $
    .split (unitState 5 102 97232 549738 0 .cone false (0)) (InternalStep.mk 87516 549674 0) $
    .split (unitState 5 101 87516 559390 0 .cone false (0)) (InternalStep.mk 78073 559330 0) $
    .split (unitState 5 100 78073 568773 0 .cone false (0)) (InternalStep.mk 68895 568728 0) $
    .split (unitState 5 99 68895 577906 0 .cone false (0)) (InternalStep.mk 59994 577808 0) $
    .split (unitState 5 98 59994 586709 0 .cone false (0)) (InternalStep.mk 51352 586609 0) $
    .split (unitState 5 97 51352 595251 0 .cone false (0)) (InternalStep.mk 42971 595121 0) $
    .split (unitState 5 96 42971 603502 0 .cone false (0)) (InternalStep.mk 34824 603429 0) $
    .split (unitState 5 95 34824 611576 0 .cone false (0)) (InternalStep.mk 26904 611568 0) $
    .split (unitState 5 94 26904 619488 0 .cone false (0)) (InternalStep.mk 19223 619478 0) $
    .split (unitState 5 93 19223 627159 0 .cone false (0)) (InternalStep.mk 11811 627009 0) $
    .split (unitState 5 92 11811 634421 0 .cone false (0)) (InternalStep.mk 4600 634381 0) $
    .terminal (unitState 5 91 4600 641592 0 .cone false (0)) (.paired 632109 0 9483)
  right :=
    .split (unitState 137 4 22726 630167 91 .tangent true (0)) (InternalStep.mk 0 88896 0) $
    .split (unitState 137 3 0 111622 91 .cone true (0)) (InternalStep.mk 0 3197 0) $
    .terminal (unitState 137 2 0 3197 0 .cone true (0)) .square

def root_137_653167 : RootRecord where
  key := ⟨5, 137, 653167⟩
  split := ⟨false, 630168, 22999, unitBlocks 96, (224), 0⟩
  left :=
    .split (unitState 5 136 630168 22711 96 .enhanced false (224)) (InternalStep.mk 607682 22612 0) $
    .split (unitState 5 135 607682 45098 96 .cone false (0)) (InternalStep.mk 585792 44832 0) $
    .split (unitState 5 134 585792 66722 0 .cone false (0)) (InternalStep.mk 564274 66574 0) $
    .split (unitState 5 133 564274 88092 0 .cone false (0)) (InternalStep.mk 543305 87620 0) $
    .split (unitState 5 132 543305 108589 0 .cone false (0)) (InternalStep.mk 522687 108552 0) $
    .split (unitState 5 131 522687 129170 0 .cone false (0)) (InternalStep.mk 502516 129160 0) $
    .split (unitState 5 130 502516 149331 0 .cone false (0)) (InternalStep.mk 482846 149107 0) $
    .split (unitState 5 129 482846 168777 0 .cone false (0)) (InternalStep.mk 463626 168515 0) $
    .split (unitState 5 128 463626 187735 0 .cone false (0)) (InternalStep.mk 444800 187631 0) $
    .split (unitState 5 127 444800 206457 0 .cone false (0)) (InternalStep.mk 426466 206096 0) $
    .split (unitState 5 126 426466 224430 0 .cone false (0)) (InternalStep.mk 408492 224310 0) $
    .split (unitState 5 125 408492 242284 0 .cone false (0)) (InternalStep.mk 391025 241796 0) $
    .split (unitState 5 124 391025 259263 0 .cone false (0)) (InternalStep.mk 373860 259195 0) $
    .split (unitState 5 123 373860 276360 0 .cone false (0)) (InternalStep.mk 357192 275913 0) $
    .split (unitState 5 122 357192 292581 0 .cone false (0)) (InternalStep.mk 340807 292579 0) $
    .split (unitState 5 121 340807 308964 0 .cone false (0)) (InternalStep.mk 324885 308668 0) $
    .split (unitState 5 120 324885 324590 0 .cone false (0)) (InternalStep.mk 309294 324499 0) $
    .split (unitState 5 119 309294 340090 0 .cone false (0)) (InternalStep.mk 294168 339648 0) $
    .split (unitState 5 118 294168 354774 0 .cone false (0)) (InternalStep.mk 279306 354754 0) $
    .split (unitState 5 117 279306 369616 0 .cone false (0)) (InternalStep.mk 264888 369280 0) $
    .split (unitState 5 116 264888 383698 0 .cone false (0)) (InternalStep.mk 250763 383621 0) $
    .split (unitState 5 115 250763 397746 0 .cone false (0)) (InternalStep.mk 237038 397480 0) $
    .split (unitState 5 114 237038 411205 0 .cone false (0)) (InternalStep.mk 223611 411131 0) $
    .split (unitState 5 113 223611 424558 0 .cone false (0)) (InternalStep.mk 210519 424506 0) $
    .split (unitState 5 112 210519 437598 0 .cone false (0)) (InternalStep.mk 197764 437537 0) $
    .split (unitState 5 111 197764 450292 0 .cone false (0)) (InternalStep.mk 185370 450104 0) $
    .split (unitState 5 110 185370 462498 0 .cone false (0)) (InternalStep.mk 173272 462418 0) $
    .split (unitState 5 109 173272 474516 0 .cone false (0)) (InternalStep.mk 161538 474252 0) $
    .split (unitState 5 108 161538 485986 0 .cone false (0)) (InternalStep.mk 150066 485920 0) $
    .split (unitState 5 107 150066 497392 0 .cone false (0)) (InternalStep.mk 138886 497383 0) $
    .split (unitState 5 106 138886 508563 0 .cone false (0)) (InternalStep.mk 128048 508391 0) $
    .split (unitState 5 105 128048 519229 0 .cone false (0)) (InternalStep.mk 117516 519015 0) $
    .split (unitState 5 104 117516 529547 0 .cone false (0)) (InternalStep.mk 107224 529531 0) $
    .split (unitState 5 103 107224 539823 0 .cone false (0)) (InternalStep.mk 97232 539746 0) $
    .split (unitState 5 102 97232 549738 0 .cone false (0)) (InternalStep.mk 87516 549674 0) $
    .split (unitState 5 101 87516 559390 0 .cone false (0)) (InternalStep.mk 78073 559330 0) $
    .split (unitState 5 100 78073 568773 0 .cone false (0)) (InternalStep.mk 68895 568728 0) $
    .split (unitState 5 99 68895 577906 0 .cone false (0)) (InternalStep.mk 59994 577808 0) $
    .split (unitState 5 98 59994 586709 0 .cone false (0)) (InternalStep.mk 51352 586609 0) $
    .split (unitState 5 97 51352 595251 0 .cone false (0)) (InternalStep.mk 42971 595121 0) $
    .split (unitState 5 96 42971 603502 0 .cone false (0)) (InternalStep.mk 34824 603429 0) $
    .split (unitState 5 95 34824 611576 0 .cone false (0)) (InternalStep.mk 26904 611568 0) $
    .split (unitState 5 94 26904 619488 0 .cone false (0)) (InternalStep.mk 19223 619478 0) $
    .split (unitState 5 93 19223 627159 0 .cone false (0)) (InternalStep.mk 11811 627009 0) $
    .split (unitState 5 92 11811 634421 0 .cone false (0)) (InternalStep.mk 4600 634381 0) $
    .terminal (unitState 5 91 4600 641592 0 .cone false (0)) (.paired 632109 0 9483)
  right :=
    .split (unitState 137 4 22711 630168 96 .tangent true (0)) (InternalStep.mk 0 88896 0) $
    .split (unitState 137 3 0 111607 96 .cone true (0)) (InternalStep.mk 0 3197 0) $
    .terminal (unitState 137 2 0 3197 0 .cone true (0)) .square

def root_138_671934 : RootRecord where
  key := ⟨5, 138, 671934⟩
  split := ⟨false, 648439, 23495, unitBlocks 425, (-449), 0⟩
  left :=
    .split (unitState 5 137 648439 22220 425 .enhanced false (-449)) (InternalStep.mk 625542 21821 0) $
    .split (unitState 5 136 625542 44718 425 .cone false (0)) (InternalStep.mk 603364 44671 0) $
    .split (unitState 5 135 603364 66849 0 .cone false (0)) (InternalStep.mk 581337 66838 0) $
    .split (unitState 5 134 581337 88865 0 .cone false (0)) (InternalStep.mk 559785 88851 0) $
    .split (unitState 5 133 559785 110403 0 .cone false (0)) (InternalStep.mk 538783 110061 0) $
    .split (unitState 5 132 538783 131063 0 .cone false (0)) (InternalStep.mk 518166 131021 0) $
    .split (unitState 5 131 518166 151638 0 .cone false (0)) (InternalStep.mk 498062 151361 0) $
    .split (unitState 5 130 498062 171465 0 .cone false (0)) (InternalStep.mk 478361 171363 0) $
    .split (unitState 5 129 478361 191064 0 .cone false (0)) (InternalStep.mk 459111 190920 0) $
    .split (unitState 5 128 459111 210170 0 .cone false (0)) (InternalStep.mk 440288 210053 0) $
    .split (unitState 5 127 440288 228876 0 .cone false (0)) (InternalStep.mk 421894 228752 0) $
    .split (unitState 5 126 421894 247146 0 .cone false (0)) (InternalStep.mk 403893 247132 0) $
    .split (unitState 5 125 403893 265133 0 .cone false (0)) (InternalStep.mk 386400 264747 0) $
    .split (unitState 5 124 386400 282240 0 .cone false (0)) (InternalStep.mk 369241 282147 0) $
    .split (unitState 5 123 369241 299306 0 .cone false (0)) (InternalStep.mk 352518 299076 0) $
    .split (unitState 5 122 352518 315799 0 .cone false (0)) (InternalStep.mk 336171 315645 0) $
    .split (unitState 5 121 336171 331992 0 .cone false (0)) (InternalStep.mk 320287 331544 0) $
    .split (unitState 5 120 320287 347428 0 .cone false (0)) (InternalStep.mk 304674 347423 0) $
    .split (unitState 5 119 304674 363036 0 .cone false (0)) (InternalStep.mk 289527 362676 0) $
    .split (unitState 5 118 289527 377823 0 .cone false (0)) (InternalStep.mk 274704 377647 0) $
    .split (unitState 5 117 274704 392470 0 .cone false (0)) (InternalStep.mk 260208 392442 0) $
    .split (unitState 5 116 260208 406938 0 .cone false (0)) (InternalStep.mk 246065 406931 0) $
    .split (unitState 5 115 246065 421074 0 .cone false (0)) (InternalStep.mk 232323 420874 0) $
    .split (unitState 5 114 232323 434616 0 .cone false (0)) (InternalStep.mk 218880 434604 0) $
    .split (unitState 5 113 218880 448047 0 .cone false (0)) (InternalStep.mk 205886 447605 0) $
    .split (unitState 5 112 205886 460599 0 .cone false (0)) (InternalStep.mk 193116 460596 0) $
    .split (unitState 5 111 193116 473366 0 .cone false (0)) (InternalStep.mk 180708 473232 0) $
    .split (unitState 5 110 180708 485640 0 .cone false (0)) (InternalStep.mk 168597 485610 0) $
    .split (unitState 5 109 168597 497721 0 .cone false (0)) (InternalStep.mk 156851 497503 0) $
    .split (unitState 5 108 156851 509249 0 .cone false (0)) (InternalStep.mk 145368 509225 0) $
    .split (unitState 5 107 145368 520708 0 .cone false (0)) (InternalStep.mk 134285 520313 0) $
    .split (unitState 5 106 134285 531396 0 .cone false (0)) (InternalStep.mk 123437 531262 0) $
    .split (unitState 5 105 123437 542110 0 .cone false (0)) (InternalStep.mk 112896 541930 0) $
    .split (unitState 5 104 112896 552471 0 .cone false (0)) (InternalStep.mk 102622 552382 0) $
    .split (unitState 5 103 102622 562656 0 .cone false (0)) (InternalStep.mk 92700 562300 0) $
    .split (unitState 5 102 92700 572222 0 .cone false (0)) (InternalStep.mk 82977 572184 0) $
    .split (unitState 5 101 82977 581907 0 .cone false (0)) (InternalStep.mk 73528 581869 0) $
    .split (unitState 5 100 73528 591318 0 .cone false (0)) (InternalStep.mk 64345 591291 0) $
    .split (unitState 5 99 64345 600474 0 .cone false (0)) (InternalStep.mk 55440 600390 0) $
    .split (unitState 5 98 55440 609295 0 .cone false (0)) (InternalStep.mk 46795 609205 0) $
    .split (unitState 5 97 46795 617850 0 .cone false (0)) (InternalStep.mk 38412 617726 0) $
    .split (unitState 5 96 38412 626109 0 .cone false (0)) (InternalStep.mk 30264 626038 0) $
    .split (unitState 5 95 30264 634186 0 .cone false (0)) (InternalStep.mk 22344 634176 0) $
    .split (unitState 5 94 22344 642096 0 .cone false (0)) (InternalStep.mk 14664 642080 0) $
    .split (unitState 5 93 14664 649760 0 .cone false (0)) (InternalStep.mk 7254 649600 0) $
    .split (unitState 5 92 7254 657010 0 .cone false (0)) (InternalStep.mk 46 656956 0) $
    .terminal (unitState 5 91 46 664164 0 .cone false (0)) (.paired 636663 0 27501)
  right :=
    .split (unitState 138 4 22220 648439 425 .tangent true (0)) (InternalStep.mk 2 90627 0) $
    .split (unitState 138 3 2 112845 425 .cone true (0)) (InternalStep.mk 1 3150 0) $
    .terminal (unitState 138 2 1 3151 0 .cone true (0)) .square

def root_138_671935 : RootRecord where
  key := ⟨5, 138, 671935⟩
  split := ⟨false, 648440, 23495, unitBlocks 430, (242), 0⟩
  left :=
    .split (unitState 5 137 648440 22205 430 .enhanced false (242)) (InternalStep.mk 625542 21805 0) $
    .split (unitState 5 136 625542 44703 430 .cone false (0)) (InternalStep.mk 603364 44671 0) $
    .split (unitState 5 135 603364 66849 0 .cone false (0)) (InternalStep.mk 581337 66838 0) $
    .split (unitState 5 134 581337 88865 0 .cone false (0)) (InternalStep.mk 559785 88851 0) $
    .split (unitState 5 133 559785 110403 0 .cone false (0)) (InternalStep.mk 538783 110061 0) $
    .split (unitState 5 132 538783 131063 0 .cone false (0)) (InternalStep.mk 518166 131021 0) $
    .split (unitState 5 131 518166 151638 0 .cone false (0)) (InternalStep.mk 498062 151361 0) $
    .split (unitState 5 130 498062 171465 0 .cone false (0)) (InternalStep.mk 478361 171363 0) $
    .split (unitState 5 129 478361 191064 0 .cone false (0)) (InternalStep.mk 459111 190920 0) $
    .split (unitState 5 128 459111 210170 0 .cone false (0)) (InternalStep.mk 440288 210053 0) $
    .split (unitState 5 127 440288 228876 0 .cone false (0)) (InternalStep.mk 421894 228752 0) $
    .split (unitState 5 126 421894 247146 0 .cone false (0)) (InternalStep.mk 403893 247132 0) $
    .split (unitState 5 125 403893 265133 0 .cone false (0)) (InternalStep.mk 386400 264747 0) $
    .split (unitState 5 124 386400 282240 0 .cone false (0)) (InternalStep.mk 369241 282147 0) $
    .split (unitState 5 123 369241 299306 0 .cone false (0)) (InternalStep.mk 352518 299076 0) $
    .split (unitState 5 122 352518 315799 0 .cone false (0)) (InternalStep.mk 336171 315645 0) $
    .split (unitState 5 121 336171 331992 0 .cone false (0)) (InternalStep.mk 320287 331544 0) $
    .split (unitState 5 120 320287 347428 0 .cone false (0)) (InternalStep.mk 304674 347423 0) $
    .split (unitState 5 119 304674 363036 0 .cone false (0)) (InternalStep.mk 289527 362676 0) $
    .split (unitState 5 118 289527 377823 0 .cone false (0)) (InternalStep.mk 274704 377647 0) $
    .split (unitState 5 117 274704 392470 0 .cone false (0)) (InternalStep.mk 260208 392442 0) $
    .split (unitState 5 116 260208 406938 0 .cone false (0)) (InternalStep.mk 246065 406931 0) $
    .split (unitState 5 115 246065 421074 0 .cone false (0)) (InternalStep.mk 232323 420874 0) $
    .split (unitState 5 114 232323 434616 0 .cone false (0)) (InternalStep.mk 218880 434604 0) $
    .split (unitState 5 113 218880 448047 0 .cone false (0)) (InternalStep.mk 205886 447605 0) $
    .split (unitState 5 112 205886 460599 0 .cone false (0)) (InternalStep.mk 193116 460596 0) $
    .split (unitState 5 111 193116 473366 0 .cone false (0)) (InternalStep.mk 180708 473232 0) $
    .split (unitState 5 110 180708 485640 0 .cone false (0)) (InternalStep.mk 168597 485610 0) $
    .split (unitState 5 109 168597 497721 0 .cone false (0)) (InternalStep.mk 156851 497503 0) $
    .split (unitState 5 108 156851 509249 0 .cone false (0)) (InternalStep.mk 145368 509225 0) $
    .split (unitState 5 107 145368 520708 0 .cone false (0)) (InternalStep.mk 134285 520313 0) $
    .split (unitState 5 106 134285 531396 0 .cone false (0)) (InternalStep.mk 123437 531262 0) $
    .split (unitState 5 105 123437 542110 0 .cone false (0)) (InternalStep.mk 112896 541930 0) $
    .split (unitState 5 104 112896 552471 0 .cone false (0)) (InternalStep.mk 102622 552382 0) $
    .split (unitState 5 103 102622 562656 0 .cone false (0)) (InternalStep.mk 92700 562300 0) $
    .split (unitState 5 102 92700 572222 0 .cone false (0)) (InternalStep.mk 82977 572184 0) $
    .split (unitState 5 101 82977 581907 0 .cone false (0)) (InternalStep.mk 73528 581869 0) $
    .split (unitState 5 100 73528 591318 0 .cone false (0)) (InternalStep.mk 64345 591291 0) $
    .split (unitState 5 99 64345 600474 0 .cone false (0)) (InternalStep.mk 55440 600390 0) $
    .split (unitState 5 98 55440 609295 0 .cone false (0)) (InternalStep.mk 46795 609205 0) $
    .split (unitState 5 97 46795 617850 0 .cone false (0)) (InternalStep.mk 38412 617726 0) $
    .split (unitState 5 96 38412 626109 0 .cone false (0)) (InternalStep.mk 30264 626038 0) $
    .split (unitState 5 95 30264 634186 0 .cone false (0)) (InternalStep.mk 22344 634176 0) $
    .split (unitState 5 94 22344 642096 0 .cone false (0)) (InternalStep.mk 14664 642080 0) $
    .split (unitState 5 93 14664 649760 0 .cone false (0)) (InternalStep.mk 7254 649600 0) $
    .split (unitState 5 92 7254 657010 0 .cone false (0)) (InternalStep.mk 46 656956 0) $
    .terminal (unitState 5 91 46 664164 0 .cone false (0)) (.paired 636663 0 27501)
  right :=
    .split (unitState 138 4 22205 648440 430 .tangent true (0)) (InternalStep.mk 2 90627 0) $
    .split (unitState 138 3 2 112830 430 .cone true (0)) (InternalStep.mk 1 3150 0) $
    .terminal (unitState 138 2 1 3151 0 .cone true (0)) .square

def root_139_691104 : RootRecord where
  key := ⟨5, 139, 691104⟩
  split := ⟨false, 667107, 23997, unitBlocks 179, (-144), 0⟩
  left :=
    .split (unitState 5 138 667107 23460 179 .enhanced false (-144)) (InternalStep.mk 643632 23385 0) $
    .split (unitState 5 137 643632 46860 179 .cone false (0)) (InternalStep.mk 620884 46399 0) $
    .split (unitState 5 136 620884 69147 0 .cone false (0)) (InternalStep.mk 598400 69039 0) $
    .split (unitState 5 135 598400 91523 0 .cone false (0)) (InternalStep.mk 576477 91098 0) $
    .split (unitState 5 134 576477 113021 0 .cone false (0)) (InternalStep.mk 554961 112863 0) $
    .split (unitState 5 133 554961 134379 0 .cone false (0)) (InternalStep.mk 533995 133893 0) $
    .split (unitState 5 132 533995 154859 0 .cone false (0)) (InternalStep.mk 513381 154804 0) $
    .split (unitState 5 131 513381 175418 0 .cone false (0)) (InternalStep.mk 493215 175386 0) $
    .split (unitState 5 130 493215 195552 0 .cone false (0)) (InternalStep.mk 473551 195302 0) $
    .split (unitState 5 129 473551 214966 0 .cone false (0)) (InternalStep.mk 454338 214674 0) $
    .split (unitState 5 128 454338 233887 0 .cone false (0)) (InternalStep.mk 435488 233876 0) $
    .split (unitState 5 127 435488 252726 0 .cone false (0)) (InternalStep.mk 417068 252704 0) $
    .split (unitState 5 126 417068 271124 0 .cone false (0)) (InternalStep.mk 399105 270958 0) $
    .split (unitState 5 125 399105 288921 0 .cone false (0)) (InternalStep.mk 381525 288879 0) $
    .split (unitState 5 124 381525 306459 0 .cone false (0)) (InternalStep.mk 364343 306456 0) $
    .split (unitState 5 123 364343 323638 0 .cone false (0)) (InternalStep.mk 347598 323494 0) $
    .split (unitState 5 122 347598 340239 0 .cone false (0)) (InternalStep.mk 331230 340167 0) $
    .split (unitState 5 121 331230 356535 0 .cone false (0)) (InternalStep.mk 315326 356165 0) $
    .split (unitState 5 120 315326 372069 0 .cone false (0)) (InternalStep.mk 299724 372019 0) $
    .split (unitState 5 119 299724 387621 0 .cone false (0)) (InternalStep.mk 284529 387450 0) $
    .split (unitState 5 118 284529 402645 0 .cone false (0)) (InternalStep.mk 269689 402535 0) $
    .split (unitState 5 117 269689 417375 0 .cone false (0)) (InternalStep.mk 255294 416945 0) $
    .split (unitState 5 116 255294 431340 0 .cone false (0)) (InternalStep.mk 241164 431280 0) $
    .split (unitState 5 115 241164 445410 0 .cone false (0)) (InternalStep.mk 227378 445383 0) $
    .split (unitState 5 114 227378 459169 0 .cone false (0)) (InternalStep.mk 213978 458985 0) $
    .split (unitState 5 113 213978 472385 0 .cone false (0)) (InternalStep.mk 200914 472219 0) $
    .split (unitState 5 112 200914 485283 0 .cone false (0)) (InternalStep.mk 188160 485215 0) $
    .split (unitState 5 111 188160 497969 0 .cone false (0)) (InternalStep.mk 175824 497548 0) $
    .split (unitState 5 110 175824 509884 0 .cone false (0)) (InternalStep.mk 163757 509678 0) $
    .split (unitState 5 109 163757 521745 0 .cone false (0)) (InternalStep.mk 152055 521351 0) $
    .split (unitState 5 108 152055 533053 0 .cone false (0)) (InternalStep.mk 140589 532960 0) $
    .split (unitState 5 107 140589 544426 0 .cone false (0)) (InternalStep.mk 129470 544172 0) $
    .split (unitState 5 106 129470 555291 0 .cone false (0)) (InternalStep.mk 118614 555187 0) $
    .split (unitState 5 105 118614 566043 0 .cone false (0)) (InternalStep.mk 108066 565889 0) $
    .split (unitState 5 104 108066 576437 0 .cone false (0)) (InternalStep.mk 97786 576370 0) $
    .split (unitState 5 103 97786 586650 0 .cone false (0)) (InternalStep.mk 87859 586312 0) $
    .split (unitState 5 102 87859 596239 0 .cone false (0)) (InternalStep.mk 78132 596215 0) $
    .split (unitState 5 101 78132 605942 0 .cone false (0)) (InternalStep.mk 68680 605914 0) $
    .split (unitState 5 100 68680 615366 0 .cone false (0)) (InternalStep.mk 59495 615345 0) $
    .split (unitState 5 99 59495 624530 0 .cone false (0)) (InternalStep.mk 50589 624448 0) $
    .split (unitState 5 98 50589 633354 0 .cone false (0)) (InternalStep.mk 41944 633262 0) $
    .split (unitState 5 97 41944 641907 0 .cone false (0)) (InternalStep.mk 33562 641777 0) $
    .split (unitState 5 96 33562 650159 0 .cone false (0)) (InternalStep.mk 25416 650078 0) $
    .split (unitState 5 95 25416 658224 0 .cone false (0)) (InternalStep.mk 17499 658200 0) $
    .split (unitState 5 94 17499 666117 0 .cone false (0)) (InternalStep.mk 9823 666083 0) $
    .split (unitState 5 93 9823 673759 0 .cone false (0)) (InternalStep.mk 2418 673577 0) $
    .terminal (unitState 5 92 2418 680982 0 .cone false (0)) (.paired 661974 0 19008)
  right :=
    .split (unitState 139 4 23460 667107 179 .tangent true (0)) (InternalStep.mk 0 92798 0) $
    .split (unitState 139 3 0 116258 179 .cone true (0)) (InternalStep.mk 0 3290 0) $
    .terminal (unitState 139 2 0 3290 0 .cone true (0)) .square

def records15 : List RootRecord := [root_135_616813, root_136_634794, root_136_634795, root_137_653166, root_137_653167, root_138_671934, root_138_671935, root_139_691104]

set_option maxHeartbeats 6000000 in
private theorem records15_checked_impl : records15.all RootRecord.degreeFiveChecked = true := by decide +kernel

theorem records15_checked : records15.all RootRecord.degreeFiveChecked = true := records15_checked_impl

end
end BDD.GeneralDegree.DegreeFive.Bridge
