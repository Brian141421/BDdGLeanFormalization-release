module

public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Support

import all Mathlib.Data.List.Sort

namespace BDD.GeneralDegree.DegreeFive.Bridge

@[expose] public section
open UnitTransfer

set_option maxRecDepth 8192

def root_127_486352 : RootRecord where
  key := ⟨5, 127, 486352⟩
  split := ⟨false, 467929, 18423, unitBlocks 312, (576), 0⟩
  left :=
    .split (unitState 5 126 467929 17487 312 .enhanced false (576)) (InternalStep.mk 449946 17411 0) $
    .split (unitState 5 125 449946 35394 312 .cone false (0)) (InternalStep.mk 432650 35174 0) $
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
    .split (unitState 127 4 17487 467929 312 .tangent true (0)) (InternalStep.mk 0 71017 0) $
    .split (unitState 127 3 0 88504 312 .cone true (0)) (InternalStep.mk 0 2752 0) $
    .terminal (unitState 127 2 0 2752 0 .cone true (0)) .square

def root_128_501407 : RootRecord where
  key := ⟨5, 128, 501407⟩
  split := ⟨false, 482557, 18850, unitBlocks 50, (-194), 0⟩
  left :=
    .split (unitState 5 127 482557 18700 50 .enhanced false (-194)) (InternalStep.mk 464185 18501 0) $
    .split (unitState 5 126 464185 36873 50 .cone false (0)) (InternalStep.mk 446229 36841 0) $
    .split (unitState 5 125 446229 54797 0 .cone false (0)) (InternalStep.mk 428650 54763 0) $
    .split (unitState 5 124 428650 72342 0 .cone false (0)) (InternalStep.mk 411494 72248 0) $
    .split (unitState 5 123 411494 89404 0 .cone false (0)) (InternalStep.mk 394830 88951 0) $
    .split (unitState 5 122 394830 105615 0 .cone false (0)) (InternalStep.mk 378505 105385 0) $
    .split (unitState 5 121 378505 121710 0 .cone false (0)) (InternalStep.mk 362516 121690 0) $
    .split (unitState 5 120 362516 137679 0 .cone false (0)) (InternalStep.mk 346914 137642 0) $
    .split (unitState 5 119 346914 153244 0 .cone false (0)) (InternalStep.mk 331772 152876 0) $
    .split (unitState 5 118 331772 168018 0 .cone false (0)) (InternalStep.mk 316948 167858 0) $
    .split (unitState 5 117 316948 182682 0 .cone false (0)) (InternalStep.mk 302562 182230 0) $
    .split (unitState 5 116 302562 196616 0 .cone false (0)) (InternalStep.mk 288434 196562 0) $
    .split (unitState 5 115 288434 210690 0 .cone false (0)) (InternalStep.mk 274758 210241 0) $
    .split (unitState 5 114 274758 223917 0 .cone false (0)) (InternalStep.mk 261345 223799 0) $
    .split (unitState 5 113 261345 237212 0 .cone false (0)) (InternalStep.mk 248261 237140 0) $
    .split (unitState 5 112 248261 250224 0 .cone false (0)) (InternalStep.mk 235508 250167 0) $
    .split (unitState 5 111 235508 262920 0 .cone false (0)) (InternalStep.mk 223110 262760 0) $
    .split (unitState 5 110 223110 275158 0 .cone false (0)) (InternalStep.mk 211002 275130 0) $
    .split (unitState 5 109 211002 287238 0 .cone false (0)) (InternalStep.mk 199252 287050 0) $
    .split (unitState 5 108 199252 298800 0 .cone false (0)) (InternalStep.mk 187785 298727 0) $
    .split (unitState 5 107 187785 310194 0 .cone false (0)) (InternalStep.mk 176657 309992 0) $
    .split (unitState 5 106 176657 321120 0 .cone false (0)) (InternalStep.mk 165784 321100 0) $
    .split (unitState 5 105 165784 331973 0 .cone false (0)) (InternalStep.mk 155211 331935 0) $
    .split (unitState 5 104 155211 342508 0 .cone false (0)) (InternalStep.mk 144924 342486 0) $
    .split (unitState 5 103 144924 352773 0 .cone false (0)) (InternalStep.mk 134930 352718 0) $
    .split (unitState 5 102 134930 362712 0 .cone false (0)) (InternalStep.mk 125205 362698 0) $
    .split (unitState 5 101 125205 372423 0 .cone false (0)) (InternalStep.mk 115847 372041 0) $
    .split (unitState 5 100 115847 381399 0 .cone false (0)) (InternalStep.mk 106670 381365 0) $
    .split (unitState 5 99 106670 390542 0 .cone false (0)) (InternalStep.mk 97812 390289 0) $
    .split (unitState 5 98 97812 399147 0 .cone false (0)) (InternalStep.mk 89180 399023 0) $
    .split (unitState 5 97 89180 407655 0 .cone false (0)) (InternalStep.mk 80801 407533 0) $
    .split (unitState 5 96 80801 415912 0 .cone false (0)) (InternalStep.mk 72648 415879 0) $
    .split (unitState 5 95 72648 424032 0 .cone false (0)) (InternalStep.mk 64809 423720 0) $
    .split (unitState 5 94 64809 431559 0 .cone false (0)) (InternalStep.mk 57152 431471 0) $
    .split (unitState 5 93 57152 439128 0 .cone false (0)) (InternalStep.mk 49755 438936 0) $
    .split (unitState 5 92 49755 446333 0 .cone false (0)) (InternalStep.mk 42550 446287 0) $
    .split (unitState 5 91 42550 453492 0 .cone false (0)) (InternalStep.mk 35581 453399 0) $
    .split (unitState 5 90 35581 460368 0 .cone false (0)) (InternalStep.mk 28818 460328 0) $
    .split (unitState 5 89 28818 467091 0 .cone false (0)) (InternalStep.mk 22339 466777 0) $
    .split (unitState 5 88 22339 473256 0 .cone false (0)) (InternalStep.mk 15994 473243 0) $
    .split (unitState 5 87 15994 479588 0 .cone false (0)) (InternalStep.mk 9918 479324 0) $
    .split (unitState 5 86 9918 485400 0 .cone false (0)) (InternalStep.mk 3999 485310 0) $
    .terminal (unitState 5 85 3999 491229 0 .cone false (0)) (.paired 484326 17 6869)
  right :=
    .split (unitState 128 4 18700 482557 50 .tangent true (0)) (InternalStep.mk 1 72591 0) $
    .split (unitState 128 3 1 91290 50 .cone true (0)) (InternalStep.mk 0 2794 0) $
    .terminal (unitState 128 2 0 2795 0 .cone true (0)) .square

def root_128_501408 : RootRecord where
  key := ⟨5, 128, 501408⟩
  split := ⟨false, 482558, 18850, unitBlocks 55, (447), 0⟩
  left :=
    .split (unitState 5 127 482558 18685 55 .enhanced false (447)) (InternalStep.mk 464185 18485 0) $
    .split (unitState 5 126 464185 36858 55 .cone false (0)) (InternalStep.mk 446229 36841 0) $
    .split (unitState 5 125 446229 54797 0 .cone false (0)) (InternalStep.mk 428650 54763 0) $
    .split (unitState 5 124 428650 72342 0 .cone false (0)) (InternalStep.mk 411494 72248 0) $
    .split (unitState 5 123 411494 89404 0 .cone false (0)) (InternalStep.mk 394830 88951 0) $
    .split (unitState 5 122 394830 105615 0 .cone false (0)) (InternalStep.mk 378505 105385 0) $
    .split (unitState 5 121 378505 121710 0 .cone false (0)) (InternalStep.mk 362516 121690 0) $
    .split (unitState 5 120 362516 137679 0 .cone false (0)) (InternalStep.mk 346914 137642 0) $
    .split (unitState 5 119 346914 153244 0 .cone false (0)) (InternalStep.mk 331772 152876 0) $
    .split (unitState 5 118 331772 168018 0 .cone false (0)) (InternalStep.mk 316948 167858 0) $
    .split (unitState 5 117 316948 182682 0 .cone false (0)) (InternalStep.mk 302562 182230 0) $
    .split (unitState 5 116 302562 196616 0 .cone false (0)) (InternalStep.mk 288434 196562 0) $
    .split (unitState 5 115 288434 210690 0 .cone false (0)) (InternalStep.mk 274758 210241 0) $
    .split (unitState 5 114 274758 223917 0 .cone false (0)) (InternalStep.mk 261345 223799 0) $
    .split (unitState 5 113 261345 237212 0 .cone false (0)) (InternalStep.mk 248261 237140 0) $
    .split (unitState 5 112 248261 250224 0 .cone false (0)) (InternalStep.mk 235508 250167 0) $
    .split (unitState 5 111 235508 262920 0 .cone false (0)) (InternalStep.mk 223110 262760 0) $
    .split (unitState 5 110 223110 275158 0 .cone false (0)) (InternalStep.mk 211002 275130 0) $
    .split (unitState 5 109 211002 287238 0 .cone false (0)) (InternalStep.mk 199252 287050 0) $
    .split (unitState 5 108 199252 298800 0 .cone false (0)) (InternalStep.mk 187785 298727 0) $
    .split (unitState 5 107 187785 310194 0 .cone false (0)) (InternalStep.mk 176657 309992 0) $
    .split (unitState 5 106 176657 321120 0 .cone false (0)) (InternalStep.mk 165784 321100 0) $
    .split (unitState 5 105 165784 331973 0 .cone false (0)) (InternalStep.mk 155211 331935 0) $
    .split (unitState 5 104 155211 342508 0 .cone false (0)) (InternalStep.mk 144924 342486 0) $
    .split (unitState 5 103 144924 352773 0 .cone false (0)) (InternalStep.mk 134930 352718 0) $
    .split (unitState 5 102 134930 362712 0 .cone false (0)) (InternalStep.mk 125205 362698 0) $
    .split (unitState 5 101 125205 372423 0 .cone false (0)) (InternalStep.mk 115847 372041 0) $
    .split (unitState 5 100 115847 381399 0 .cone false (0)) (InternalStep.mk 106670 381365 0) $
    .split (unitState 5 99 106670 390542 0 .cone false (0)) (InternalStep.mk 97812 390289 0) $
    .split (unitState 5 98 97812 399147 0 .cone false (0)) (InternalStep.mk 89180 399023 0) $
    .split (unitState 5 97 89180 407655 0 .cone false (0)) (InternalStep.mk 80801 407533 0) $
    .split (unitState 5 96 80801 415912 0 .cone false (0)) (InternalStep.mk 72648 415879 0) $
    .split (unitState 5 95 72648 424032 0 .cone false (0)) (InternalStep.mk 64809 423720 0) $
    .split (unitState 5 94 64809 431559 0 .cone false (0)) (InternalStep.mk 57152 431471 0) $
    .split (unitState 5 93 57152 439128 0 .cone false (0)) (InternalStep.mk 49755 438936 0) $
    .split (unitState 5 92 49755 446333 0 .cone false (0)) (InternalStep.mk 42550 446287 0) $
    .split (unitState 5 91 42550 453492 0 .cone false (0)) (InternalStep.mk 35581 453399 0) $
    .split (unitState 5 90 35581 460368 0 .cone false (0)) (InternalStep.mk 28818 460328 0) $
    .split (unitState 5 89 28818 467091 0 .cone false (0)) (InternalStep.mk 22339 466777 0) $
    .split (unitState 5 88 22339 473256 0 .cone false (0)) (InternalStep.mk 15994 473243 0) $
    .split (unitState 5 87 15994 479588 0 .cone false (0)) (InternalStep.mk 9918 479324 0) $
    .split (unitState 5 86 9918 485400 0 .cone false (0)) (InternalStep.mk 3999 485310 0) $
    .terminal (unitState 5 85 3999 491229 0 .cone false (0)) (.paired 484326 17 6869)
  right :=
    .split (unitState 128 4 18685 482558 55 .tangent true (0)) (InternalStep.mk 1 72591 0) $
    .split (unitState 128 3 1 91275 55 .cone true (0)) (InternalStep.mk 0 2794 0) $
    .terminal (unitState 128 2 0 2795 0 .cone true (0)) .square

def root_129_516810 : RootRecord where
  key := ⟨5, 129, 516810⟩
  split := ⟨false, 497526, 19284, unitBlocks 13, (-266), 0⟩
  left :=
    .split (unitState 5 128 497526 19245 13 .enhanced false (-266)) (InternalStep.mk 478688 19199 0) $
    .split (unitState 5 127 478688 38037 13 .cone false (0)) (InternalStep.mk 460375 37640 0) $
    .split (unitState 5 126 460375 55953 0 .cone false (0)) (InternalStep.mk 442386 55901 0) $
    .split (unitState 5 125 442386 73890 0 .cone false (0)) (InternalStep.mk 424900 73486 0) $
    .split (unitState 5 124 424900 90972 0 .cone false (0)) (InternalStep.mk 407743 90881 0) $
    .split (unitState 5 123 407743 108038 0 .cone false (0)) (InternalStep.mk 391017 107830 0) $
    .split (unitState 5 122 391017 124556 0 .cone false (0)) (InternalStep.mk 374662 124444 0) $
    .split (unitState 5 121 374662 140799 0 .cone false (0)) (InternalStep.mk 358765 140413 0) $
    .split (unitState 5 120 358765 156310 0 .cone false (0)) (InternalStep.mk 343164 156268 0) $
    .split (unitState 5 119 343164 171869 0 .cone false (0)) (InternalStep.mk 327964 171730 0) $
    .split (unitState 5 118 327964 186930 0 .cone false (0)) (InternalStep.mk 313113 186876 0) $
    .split (unitState 5 117 313113 201727 0 .cone false (0)) (InternalStep.mk 298701 201377 0) $
    .split (unitState 5 116 298701 215789 0 .cone false (0)) (InternalStep.mk 284577 215718 0) $
    .split (unitState 5 115 284577 229842 0 .cone false (0)) (InternalStep.mk 270848 229602 0) $
    .split (unitState 5 114 270848 243331 0 .cone false (0)) (InternalStep.mk 257412 243303 0) $
    .split (unitState 5 113 257412 256739 0 .cone false (0)) (InternalStep.mk 244419 256305 0) $
    .split (unitState 5 112 244419 269298 0 .cone false (0)) (InternalStep.mk 231672 269216 0) $
    .split (unitState 5 111 231672 281963 0 .cone false (0)) (InternalStep.mk 219336 281556 0) $
    .split (unitState 5 110 219336 293892 0 .cone false (0)) (InternalStep.mk 207262 293728 0) $
    .split (unitState 5 109 207262 305802 0 .cone false (0)) (InternalStep.mk 195546 305478 0) $
    .split (unitState 5 108 195546 317194 0 .cone false (0)) (InternalStep.mk 184086 317092 0) $
    .split (unitState 5 107 184086 328552 0 .cone false (0)) (InternalStep.mk 172912 328531 0) $
    .split (unitState 5 106 172912 339705 0 .cone false (0)) (InternalStep.mk 162074 339545 0) $
    .split (unitState 5 105 162074 350383 0 .cone false (0)) (InternalStep.mk 151536 350205 0) $
    .split (unitState 5 104 151536 360743 0 .cone false (0)) (InternalStep.mk 141258 360684 0) $
    .split (unitState 5 103 141258 370962 0 .cone false (0)) (InternalStep.mk 131325 370664 0) $
    .split (unitState 5 102 131325 380597 0 .cone false (0)) (InternalStep.mk 121635 380443 0) $
    .split (unitState 5 101 121635 390133 0 .cone false (0)) (InternalStep.mk 112211 390011 0) $
    .split (unitState 5 100 112211 399435 0 .cone false (0)) (InternalStep.mk 103045 399356 0) $
    .split (unitState 5 99 103045 408522 0 .cone false (0)) (InternalStep.mk 94149 408418 0) $
    .split (unitState 5 98 94149 417314 0 .cone false (0)) (InternalStep.mk 85505 417236 0) $
    .split (unitState 5 97 85505 425880 0 .cone false (0)) (InternalStep.mk 77115 425800 0) $
    .split (unitState 5 96 77115 434190 0 .cone false (0)) (InternalStep.mk 68976 434100 0) $
    .split (unitState 5 95 68976 442239 0 .cone false (0)) (InternalStep.mk 61104 442056 0) $
    .split (unitState 5 94 61104 449928 0 .cone false (0)) (InternalStep.mk 53439 449870 0) $
    .split (unitState 5 93 53439 457535 0 .cone false (0)) (InternalStep.mk 46035 457369 0) $
    .split (unitState 5 92 46035 464773 0 .cone false (0)) (InternalStep.mk 38824 464749 0) $
    .split (unitState 5 91 38824 471960 0 .cone false (0)) (InternalStep.mk 31850 471885 0) $
    .split (unitState 5 90 31850 478859 0 .cone false (0)) (InternalStep.mk 25083 478833 0) $
    .split (unitState 5 89 25083 485600 0 .cone false (0)) (InternalStep.mk 18601 485296 0) $
    .split (unitState 5 88 18601 491778 0 .cone false (0)) (InternalStep.mk 12254 491771 0) $
    .split (unitState 5 87 12254 498118 0 .cone false (0)) (InternalStep.mk 6177 497856 0) $
    .split (unitState 5 86 6177 503933 0 .cone false (0)) (InternalStep.mk 258 503841 0) $
    .terminal (unitState 5 85 258 509760 0 .cone false (0)) (.paired 488067 17 21659)
  right :=
    .split (unitState 129 4 19245 497526 13 .tangent true (0)) (InternalStep.mk 1 74285 0) $
    .split (unitState 129 3 1 93529 13 .cone true (0)) (InternalStep.mk 1 2752 0) $
    .terminal (unitState 129 2 1 2752 0 .cone true (0)) .square

def root_129_516811 : RootRecord where
  key := ⟨5, 129, 516811⟩
  split := ⟨false, 497527, 19284, unitBlocks 18, (380), 0⟩
  left :=
    .split (unitState 5 128 497527 19230 18 .enhanced false (380)) (InternalStep.mk 478688 19183 0) $
    .split (unitState 5 127 478688 38022 18 .cone false (0)) (InternalStep.mk 460375 37640 0) $
    .split (unitState 5 126 460375 55953 0 .cone false (0)) (InternalStep.mk 442386 55901 0) $
    .split (unitState 5 125 442386 73890 0 .cone false (0)) (InternalStep.mk 424900 73486 0) $
    .split (unitState 5 124 424900 90972 0 .cone false (0)) (InternalStep.mk 407743 90881 0) $
    .split (unitState 5 123 407743 108038 0 .cone false (0)) (InternalStep.mk 391017 107830 0) $
    .split (unitState 5 122 391017 124556 0 .cone false (0)) (InternalStep.mk 374662 124444 0) $
    .split (unitState 5 121 374662 140799 0 .cone false (0)) (InternalStep.mk 358765 140413 0) $
    .split (unitState 5 120 358765 156310 0 .cone false (0)) (InternalStep.mk 343164 156268 0) $
    .split (unitState 5 119 343164 171869 0 .cone false (0)) (InternalStep.mk 327964 171730 0) $
    .split (unitState 5 118 327964 186930 0 .cone false (0)) (InternalStep.mk 313113 186876 0) $
    .split (unitState 5 117 313113 201727 0 .cone false (0)) (InternalStep.mk 298701 201377 0) $
    .split (unitState 5 116 298701 215789 0 .cone false (0)) (InternalStep.mk 284577 215718 0) $
    .split (unitState 5 115 284577 229842 0 .cone false (0)) (InternalStep.mk 270848 229602 0) $
    .split (unitState 5 114 270848 243331 0 .cone false (0)) (InternalStep.mk 257412 243303 0) $
    .split (unitState 5 113 257412 256739 0 .cone false (0)) (InternalStep.mk 244419 256305 0) $
    .split (unitState 5 112 244419 269298 0 .cone false (0)) (InternalStep.mk 231672 269216 0) $
    .split (unitState 5 111 231672 281963 0 .cone false (0)) (InternalStep.mk 219336 281556 0) $
    .split (unitState 5 110 219336 293892 0 .cone false (0)) (InternalStep.mk 207262 293728 0) $
    .split (unitState 5 109 207262 305802 0 .cone false (0)) (InternalStep.mk 195546 305478 0) $
    .split (unitState 5 108 195546 317194 0 .cone false (0)) (InternalStep.mk 184086 317092 0) $
    .split (unitState 5 107 184086 328552 0 .cone false (0)) (InternalStep.mk 172912 328531 0) $
    .split (unitState 5 106 172912 339705 0 .cone false (0)) (InternalStep.mk 162074 339545 0) $
    .split (unitState 5 105 162074 350383 0 .cone false (0)) (InternalStep.mk 151536 350205 0) $
    .split (unitState 5 104 151536 360743 0 .cone false (0)) (InternalStep.mk 141258 360684 0) $
    .split (unitState 5 103 141258 370962 0 .cone false (0)) (InternalStep.mk 131325 370664 0) $
    .split (unitState 5 102 131325 380597 0 .cone false (0)) (InternalStep.mk 121635 380443 0) $
    .split (unitState 5 101 121635 390133 0 .cone false (0)) (InternalStep.mk 112211 390011 0) $
    .split (unitState 5 100 112211 399435 0 .cone false (0)) (InternalStep.mk 103045 399356 0) $
    .split (unitState 5 99 103045 408522 0 .cone false (0)) (InternalStep.mk 94149 408418 0) $
    .split (unitState 5 98 94149 417314 0 .cone false (0)) (InternalStep.mk 85505 417236 0) $
    .split (unitState 5 97 85505 425880 0 .cone false (0)) (InternalStep.mk 77115 425800 0) $
    .split (unitState 5 96 77115 434190 0 .cone false (0)) (InternalStep.mk 68976 434100 0) $
    .split (unitState 5 95 68976 442239 0 .cone false (0)) (InternalStep.mk 61104 442056 0) $
    .split (unitState 5 94 61104 449928 0 .cone false (0)) (InternalStep.mk 53439 449870 0) $
    .split (unitState 5 93 53439 457535 0 .cone false (0)) (InternalStep.mk 46035 457369 0) $
    .split (unitState 5 92 46035 464773 0 .cone false (0)) (InternalStep.mk 38824 464749 0) $
    .split (unitState 5 91 38824 471960 0 .cone false (0)) (InternalStep.mk 31850 471885 0) $
    .split (unitState 5 90 31850 478859 0 .cone false (0)) (InternalStep.mk 25083 478833 0) $
    .split (unitState 5 89 25083 485600 0 .cone false (0)) (InternalStep.mk 18601 485296 0) $
    .split (unitState 5 88 18601 491778 0 .cone false (0)) (InternalStep.mk 12254 491771 0) $
    .split (unitState 5 87 12254 498118 0 .cone false (0)) (InternalStep.mk 6177 497856 0) $
    .split (unitState 5 86 6177 503933 0 .cone false (0)) (InternalStep.mk 258 503841 0) $
    .terminal (unitState 5 85 258 509760 0 .cone false (0)) (.paired 488067 17 21659)
  right :=
    .split (unitState 129 4 19230 497527 18 .tangent true (0)) (InternalStep.mk 1 74285 0) $
    .split (unitState 129 3 1 93514 18 .cone true (0)) (InternalStep.mk 1 2752 0) $
    .terminal (unitState 129 2 1 2752 0 .cone true (0)) .square

def root_130_532565 : RootRecord where
  key := ⟨5, 130, 532565⟩
  split := ⟨false, 512840, 19725, unitBlocks 174, (-462), 0⟩
  left :=
    .split (unitState 5 129 512840 19203 174 .enhanced false (-462)) (InternalStep.mk 493683 18703 0) $
    .split (unitState 5 128 493683 37860 174 .cone false (0)) (InternalStep.mk 474976 37813 0) $
    .split (unitState 5 127 474976 56520 0 .cone false (0)) (InternalStep.mk 456565 56472 0) $
    .split (unitState 5 126 456565 74883 0 .cone false (0)) (InternalStep.mk 438606 74711 0) $
    .split (unitState 5 125 438606 92670 0 .cone false (0)) (InternalStep.mk 421025 92642 0) $
    .split (unitState 5 124 421025 110223 0 .cone false (0)) (InternalStep.mk 403868 110131 0) $
    .split (unitState 5 123 403868 127288 0 .cone false (0)) (InternalStep.mk 387204 126833 0) $
    .split (unitState 5 122 387204 143497 0 .cone false (0)) (InternalStep.mk 370880 143261 0) $
    .split (unitState 5 121 370880 159585 0 .cone false (0)) (InternalStep.mk 354893 159555 0) $
    .split (unitState 5 120 354893 175542 0 .cone false (0)) (InternalStep.mk 339294 175491 0) $
    .split (unitState 5 119 339294 191090 0 .cone false (0)) (InternalStep.mk 324156 190704 0) $
    .split (unitState 5 118 324156 205842 0 .cone false (0)) (InternalStep.mk 309337 205660 0) $
    .split (unitState 5 117 309337 220479 0 .cone false (0)) (InternalStep.mk 294840 220465 0) $
    .split (unitState 5 116 294840 234962 0 .cone false (0)) (InternalStep.mk 280720 234874 0) $
    .split (unitState 5 115 280720 248994 0 .cone false (0)) (InternalStep.mk 266938 248963 0) $
    .split (unitState 5 114 266938 262745 0 .cone false (0)) (InternalStep.mk 253536 262581 0) $
    .split (unitState 5 113 253536 275983 0 .cone false (0)) (InternalStep.mk 240464 275861 0) $
    .split (unitState 5 112 240464 288933 0 .cone false (0)) (InternalStep.mk 227696 288933 0) $
    .split (unitState 5 111 227696 301701 0 .cone false (0)) (InternalStep.mk 215340 301372 0) $
    .split (unitState 5 110 215340 313728 0 .cone false (0)) (InternalStep.mk 203247 313638 0) $
    .split (unitState 5 109 203247 325731 0 .cone false (0)) (InternalStep.mk 191513 325477 0) $
    .split (unitState 5 108 191513 337211 0 .cone false (0)) (InternalStep.mk 180036 337175 0) $
    .split (unitState 5 107 180036 348652 0 .cone false (0)) (InternalStep.mk 168953 348269 0) $
    .split (unitState 5 106 168953 359352 0 .cone false (0)) (InternalStep.mk 158099 359254 0) $
    .split (unitState 5 105 158099 370108 0 .cone false (0)) (InternalStep.mk 147546 369988 0) $
    .split (unitState 5 104 147546 380541 0 .cone false (0)) (InternalStep.mk 137254 380536 0) $
    .split (unitState 5 103 137254 390828 0 .cone false (0)) (InternalStep.mk 127308 390580 0) $
    .split (unitState 5 102 127308 400526 0 .cone false (0)) (InternalStep.mk 117606 400418 0) $
    .split (unitState 5 101 117606 410120 0 .cone false (0)) (InternalStep.mk 108171 410040 0) $
    .split (unitState 5 100 108171 419475 0 .cone false (0)) (InternalStep.mk 98995 419434 0) $
    .split (unitState 5 99 98995 428610 0 .cone false (0)) (InternalStep.mk 90090 428540 0) $
    .split (unitState 5 98 90090 437445 0 .cone false (0)) (InternalStep.mk 81438 437397 0) $
    .split (unitState 5 97 81438 446049 0 .cone false (0)) (InternalStep.mk 73041 445995 0) $
    .split (unitState 5 96 73041 454392 0 .cone false (0)) (InternalStep.mk 64896 454324 0) $
    .split (unitState 5 95 64896 462469 0 .cone false (0)) (InternalStep.mk 57019 462304 0) $
    .split (unitState 5 94 57019 470181 0 .cone false (0)) (InternalStep.mk 49350 470137 0) $
    .split (unitState 5 93 49350 477806 0 .cone false (0)) (InternalStep.mk 41943 477650 0) $
    .split (unitState 5 92 41943 485057 0 .cone false (0)) (InternalStep.mk 34730 485039 0) $
    .split (unitState 5 91 34730 492252 0 .cone false (0)) (InternalStep.mk 27755 492179 0) $
    .split (unitState 5 90 27755 499154 0 .cone false (0)) (InternalStep.mk 20988 499126 0) $
    .split (unitState 5 89 20988 505893 0 .cone false (0)) (InternalStep.mk 14507 505583 0) $
    .split (unitState 5 88 14507 512064 0 .cone false (0)) (InternalStep.mk 8162 512047 0) $
    .split (unitState 5 87 8162 518392 0 .cone false (0)) (InternalStep.mk 2088 518116 0) $
    .terminal (unitState 5 86 2088 524190 0 .cone false (0)) (.paired 508950 0 15240)
  right :=
    .split (unitState 130 4 19203 512840 174 .tangent true (0)) (InternalStep.mk 2 75908 0) $
    .split (unitState 130 3 2 95109 174 .cone true (0)) (InternalStep.mk 0 2880 0) $
    .terminal (unitState 130 2 0 2882 0 .cone true (0)) .square

def root_130_532566 : RootRecord where
  key := ⟨5, 130, 532566⟩
  split := ⟨false, 512841, 19725, unitBlocks 179, (189), 0⟩
  left :=
    .split (unitState 5 129 512841 19188 179 .enhanced false (189)) (InternalStep.mk 493683 18687 0) $
    .split (unitState 5 128 493683 37845 179 .cone false (0)) (InternalStep.mk 474976 37813 0) $
    .split (unitState 5 127 474976 56520 0 .cone false (0)) (InternalStep.mk 456565 56472 0) $
    .split (unitState 5 126 456565 74883 0 .cone false (0)) (InternalStep.mk 438606 74711 0) $
    .split (unitState 5 125 438606 92670 0 .cone false (0)) (InternalStep.mk 421025 92642 0) $
    .split (unitState 5 124 421025 110223 0 .cone false (0)) (InternalStep.mk 403868 110131 0) $
    .split (unitState 5 123 403868 127288 0 .cone false (0)) (InternalStep.mk 387204 126833 0) $
    .split (unitState 5 122 387204 143497 0 .cone false (0)) (InternalStep.mk 370880 143261 0) $
    .split (unitState 5 121 370880 159585 0 .cone false (0)) (InternalStep.mk 354893 159555 0) $
    .split (unitState 5 120 354893 175542 0 .cone false (0)) (InternalStep.mk 339294 175491 0) $
    .split (unitState 5 119 339294 191090 0 .cone false (0)) (InternalStep.mk 324156 190704 0) $
    .split (unitState 5 118 324156 205842 0 .cone false (0)) (InternalStep.mk 309337 205660 0) $
    .split (unitState 5 117 309337 220479 0 .cone false (0)) (InternalStep.mk 294840 220465 0) $
    .split (unitState 5 116 294840 234962 0 .cone false (0)) (InternalStep.mk 280720 234874 0) $
    .split (unitState 5 115 280720 248994 0 .cone false (0)) (InternalStep.mk 266938 248963 0) $
    .split (unitState 5 114 266938 262745 0 .cone false (0)) (InternalStep.mk 253536 262581 0) $
    .split (unitState 5 113 253536 275983 0 .cone false (0)) (InternalStep.mk 240464 275861 0) $
    .split (unitState 5 112 240464 288933 0 .cone false (0)) (InternalStep.mk 227696 288933 0) $
    .split (unitState 5 111 227696 301701 0 .cone false (0)) (InternalStep.mk 215340 301372 0) $
    .split (unitState 5 110 215340 313728 0 .cone false (0)) (InternalStep.mk 203247 313638 0) $
    .split (unitState 5 109 203247 325731 0 .cone false (0)) (InternalStep.mk 191513 325477 0) $
    .split (unitState 5 108 191513 337211 0 .cone false (0)) (InternalStep.mk 180036 337175 0) $
    .split (unitState 5 107 180036 348652 0 .cone false (0)) (InternalStep.mk 168953 348269 0) $
    .split (unitState 5 106 168953 359352 0 .cone false (0)) (InternalStep.mk 158099 359254 0) $
    .split (unitState 5 105 158099 370108 0 .cone false (0)) (InternalStep.mk 147546 369988 0) $
    .split (unitState 5 104 147546 380541 0 .cone false (0)) (InternalStep.mk 137254 380536 0) $
    .split (unitState 5 103 137254 390828 0 .cone false (0)) (InternalStep.mk 127308 390580 0) $
    .split (unitState 5 102 127308 400526 0 .cone false (0)) (InternalStep.mk 117606 400418 0) $
    .split (unitState 5 101 117606 410120 0 .cone false (0)) (InternalStep.mk 108171 410040 0) $
    .split (unitState 5 100 108171 419475 0 .cone false (0)) (InternalStep.mk 98995 419434 0) $
    .split (unitState 5 99 98995 428610 0 .cone false (0)) (InternalStep.mk 90090 428540 0) $
    .split (unitState 5 98 90090 437445 0 .cone false (0)) (InternalStep.mk 81438 437397 0) $
    .split (unitState 5 97 81438 446049 0 .cone false (0)) (InternalStep.mk 73041 445995 0) $
    .split (unitState 5 96 73041 454392 0 .cone false (0)) (InternalStep.mk 64896 454324 0) $
    .split (unitState 5 95 64896 462469 0 .cone false (0)) (InternalStep.mk 57019 462304 0) $
    .split (unitState 5 94 57019 470181 0 .cone false (0)) (InternalStep.mk 49350 470137 0) $
    .split (unitState 5 93 49350 477806 0 .cone false (0)) (InternalStep.mk 41943 477650 0) $
    .split (unitState 5 92 41943 485057 0 .cone false (0)) (InternalStep.mk 34730 485039 0) $
    .split (unitState 5 91 34730 492252 0 .cone false (0)) (InternalStep.mk 27755 492179 0) $
    .split (unitState 5 90 27755 499154 0 .cone false (0)) (InternalStep.mk 20988 499126 0) $
    .split (unitState 5 89 20988 505893 0 .cone false (0)) (InternalStep.mk 14507 505583 0) $
    .split (unitState 5 88 14507 512064 0 .cone false (0)) (InternalStep.mk 8162 512047 0) $
    .split (unitState 5 87 8162 518392 0 .cone false (0)) (InternalStep.mk 2088 518116 0) $
    .terminal (unitState 5 86 2088 524190 0 .cone false (0)) (.paired 508950 0 15240)
  right :=
    .split (unitState 130 4 19188 512841 179 .tangent true (0)) (InternalStep.mk 2 75908 0) $
    .split (unitState 130 3 2 95094 179 .cone true (0)) (InternalStep.mk 0 2880 0) $
    .terminal (unitState 130 2 0 2882 0 .cone true (0)) .square

def root_131_548678 : RootRecord where
  key := ⟨5, 131, 548678⟩
  split := ⟨false, 528505, 20173, unitBlocks 515, (-344), 0⟩
  left :=
    .split (unitState 5 130 528505 18628 515 .enhanced false (-344)) (InternalStep.mk 508846 18373 0) $
    .split (unitState 5 129 508846 38032 515 .cone false (0)) (InternalStep.mk 490071 37555 0) $
    .split (unitState 5 128 490071 56330 0 .cone false (0)) (InternalStep.mk 471232 56284 0) $
    .split (unitState 5 127 471232 75123 0 .cone false (0)) (InternalStep.mk 452882 74832 0) $
    .split (unitState 5 126 452882 93182 0 .cone false (0)) (InternalStep.mk 434889 93144 0) $
    .split (unitState 5 125 434889 111137 0 .cone false (0)) (InternalStep.mk 417400 110743 0) $
    .split (unitState 5 124 417400 128232 0 .cone false (0)) (InternalStep.mk 400241 128147 0) $
    .split (unitState 5 123 400241 145306 0 .cone false (0)) (InternalStep.mk 383514 145100 0) $
    .split (unitState 5 122 383514 161827 0 .cone false (0)) (InternalStep.mk 367159 161713 0) $
    .split (unitState 5 121 367159 178068 0 .cone false (0)) (InternalStep.mk 351263 177676 0) $
    .split (unitState 5 120 351263 193572 0 .cone false (0)) (InternalStep.mk 335664 193520 0) $
    .split (unitState 5 119 335664 209119 0 .cone false (0)) (InternalStep.mk 320467 208966 0) $
    .split (unitState 5 118 320467 224163 0 .cone false (0)) (InternalStep.mk 305620 224091 0) $
    .split (unitState 5 117 305620 238938 0 .cone false (0)) (InternalStep.mk 291213 238566 0) $
    .split (unitState 5 116 291213 252973 0 .cone false (0)) (InternalStep.mk 277095 252876 0) $
    .split (unitState 5 115 277095 266994 0 .cone false (0)) (InternalStep.mk 263373 266724 0) $
    .split (unitState 5 114 263373 280446 0 .cone false (0)) (InternalStep.mk 249945 280384 0) $
    .split (unitState 5 113 249945 293812 0 .cone false (0)) (InternalStep.mk 236848 293788 0) $
    .split (unitState 5 112 236848 306885 0 .cone false (0)) (InternalStep.mk 224084 306868 0) $
    .split (unitState 5 111 224084 319632 0 .cone false (0)) (InternalStep.mk 211677 319504 0) $
    .split (unitState 5 110 211677 331911 0 .cone false (0)) (InternalStep.mk 199562 331907 0) $
    .split (unitState 5 109 199562 344022 0 .cone false (0)) (InternalStep.mk 187807 343850 0) $
    .split (unitState 5 108 187807 355605 0 .cone false (0)) (InternalStep.mk 176337 355540 0) $
    .split (unitState 5 107 176337 367010 0 .cone false (0)) (InternalStep.mk 165208 366808 0) $
    .split (unitState 5 106 165208 377937 0 .cone false (0)) (InternalStep.mk 154336 377909 0) $
    .split (unitState 5 105 154336 388781 0 .cone false (0)) (InternalStep.mk 143766 388727 0) $
    .split (unitState 5 104 143766 399297 0 .cone false (0)) (InternalStep.mk 133484 399251 0) $
    .split (unitState 5 103 133484 409533 0 .cone false (0)) (InternalStep.mk 123497 409446 0) $
    .split (unitState 5 102 123497 419433 0 .cone false (0)) (InternalStep.mk 113781 419379 0) $
    .split (unitState 5 101 113781 429095 0 .cone false (0)) (InternalStep.mk 104333 429065 0) $
    .split (unitState 5 100 104333 438513 0 .cone false (0)) (InternalStep.mk 95170 438419 0) $
    .split (unitState 5 99 95170 447582 0 .cone false (0)) (InternalStep.mk 86328 447261 0) $
    .split (unitState 5 98 86328 456103 0 .cone false (0)) (InternalStep.mk 77665 456097 0) $
    .split (unitState 5 97 77665 464760 0 .cone false (0)) (InternalStep.mk 69258 464744 0) $
    .split (unitState 5 96 69258 473151 0 .cone false (0)) (InternalStep.mk 61104 473117 0) $
    .split (unitState 5 95 61104 481271 0 .cone false (0)) (InternalStep.mk 53219 481136 0) $
    .split (unitState 5 94 53219 489021 0 .cone false (0)) (InternalStep.mk 45543 489003 0) $
    .split (unitState 5 93 45543 496679 0 .cone false (0)) (InternalStep.mk 38130 496545 0) $
    .split (unitState 5 92 38130 503958 0 .cone false (0)) (InternalStep.mk 30912 503958 0) $
    .split (unitState 5 91 30912 511176 0 .cone false (0)) (InternalStep.mk 23933 511117 0) $
    .split (unitState 5 90 23933 518096 0 .cone false (0)) (InternalStep.mk 17163 518078 0) $
    .split (unitState 5 89 17163 524848 0 .cone false (0)) (InternalStep.mk 10680 524544 0) $
    .split (unitState 5 88 10680 531027 0 .cone false (0)) (InternalStep.mk 4334 531012 0) $
    .terminal (unitState 5 87 4334 537358 0 .cone false (0)) (.paired 530200 0 7158)
  right :=
    .split (unitState 131 4 18628 528505 515 .tangent true (0)) (InternalStep.mk 0 77848 0) $
    .split (unitState 131 3 0 96476 515 .cone true (0)) (InternalStep.mk 0 2926 0) $
    .terminal (unitState 131 2 0 2926 0 .cone true (0)) .square

def records13 : List RootRecord := [root_127_486352, root_128_501407, root_128_501408, root_129_516810, root_129_516811, root_130_532565, root_130_532566, root_131_548678]

set_option maxHeartbeats 6000000 in
private theorem records13_checked_impl : records13.all RootRecord.degreeFiveChecked = true := by decide +kernel

theorem records13_checked : records13.all RootRecord.degreeFiveChecked = true := records13_checked_impl

end
end BDD.GeneralDegree.DegreeFive.Bridge
