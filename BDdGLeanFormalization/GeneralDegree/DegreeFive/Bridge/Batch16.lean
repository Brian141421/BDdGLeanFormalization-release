module

public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Support

import all Mathlib.Data.List.Sort

namespace BDD.GeneralDegree.DegreeFive.Bridge

@[expose] public section
open UnitTransfer

set_option maxRecDepth 8192

def root_139_691105 : RootRecord where
  key := ⟨5, 139, 691105⟩
  split := ⟨false, 667108, 23997, unitBlocks 184, (552), 0⟩
  left :=
    .split (unitState 5 138 667108 23445 184 .enhanced false (552)) (InternalStep.mk 643632 23369 0) $
    .split (unitState 5 137 643632 46845 184 .cone false (0)) (InternalStep.mk 620884 46399 0) $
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
    .split (unitState 139 4 23445 667108 184 .tangent true (0)) (InternalStep.mk 0 92798 0) $
    .split (unitState 139 3 0 116243 184 .cone true (0)) (InternalStep.mk 0 3290 0) $
    .terminal (unitState 139 2 0 3290 0 .cone true (0)) .square

def root_140_710681 : RootRecord where
  key := ⟨5, 140, 710681⟩
  split := ⟨false, 686174, 24507, unitBlocks 421, (-23), 0⟩
  left :=
    .split (unitState 5 139 686174 23244 421 .enhanced false (-23)) (InternalStep.mk 662196 23172 0) $
    .split (unitState 5 138 662196 47150 421 .cone false (0)) (InternalStep.mk 639078 46917 0) $
    .split (unitState 5 137 639078 70035 0 .cone false (0)) (InternalStep.mk 616089 69993 0) $
    .split (unitState 5 136 616089 92982 0 .cone false (0)) (InternalStep.mk 593606 92869 0) $
    .split (unitState 5 135 593606 115352 0 .cone false (0)) (InternalStep.mk 571617 115188 0) $
    .split (unitState 5 134 571617 137177 0 .cone false (0)) (InternalStep.mk 550070 137141 0) $
    .split (unitState 5 133 550070 158688 0 .cone false (0)) (InternalStep.mk 529074 158320 0) $
    .split (unitState 5 132 529074 179316 0 .cone false (0)) (InternalStep.mk 508464 179244 0) $
    .split (unitState 5 131 508464 199854 0 .cone false (0)) (InternalStep.mk 488368 199543 0) $
    .split (unitState 5 130 488368 219639 0 .cone false (0)) (InternalStep.mk 468676 219499 0) $
    .split (unitState 5 129 468676 239191 0 .cone false (0)) (InternalStep.mk 449436 239005 0) $
    .split (unitState 5 128 449436 258245 0 .cone false (0)) (InternalStep.mk 430592 258209 0) $
    .split (unitState 5 127 430592 277053 0 .cone false (0)) (InternalStep.mk 412242 276752 0) $
    .split (unitState 5 126 412242 295102 0 .cone false (0)) (InternalStep.mk 394254 295034 0) $
    .split (unitState 5 125 394254 313022 0 .cone false (0)) (InternalStep.mk 376775 312578 0) $
    .split (unitState 5 124 376775 330057 0 .cone false (0)) (InternalStep.mk 359600 330025 0) $
    .split (unitState 5 123 359600 347200 0 .cone false (0)) (InternalStep.mk 342924 346781 0) $
    .split (unitState 5 122 342924 363457 0 .cone false (0)) (InternalStep.mk 326594 363233 0) $
    .split (unitState 5 121 326594 379563 0 .cone false (0)) (InternalStep.mk 310607 379521 0) $
    .split (unitState 5 120 310607 395508 0 .cone false (0)) (InternalStep.mk 295014 395421 0) $
    .split (unitState 5 119 295014 411014 0 .cone false (0)) (InternalStep.mk 279888 410568 0) $
    .split (unitState 5 118 279888 425694 0 .cone false (0)) (InternalStep.mk 265028 425662 0) $
    .split (unitState 5 117 265028 440522 0 .cone false (0)) (InternalStep.mk 250614 440166 0) $
    .split (unitState 5 116 250614 454580 0 .cone false (0)) (InternalStep.mk 236495 454475 0) $
    .split (unitState 5 115 236495 468594 0 .cone false (0)) (InternalStep.mk 222778 468292 0) $
    .split (unitState 5 114 222778 482009 0 .cone false (0)) (InternalStep.mk 209361 481891 0) $
    .split (unitState 5 113 209361 495308 0 .cone false (0)) (InternalStep.mk 196281 495204 0) $
    .split (unitState 5 112 196281 508284 0 .cone false (0)) (InternalStep.mk 183512 508274 0) $
    .split (unitState 5 111 183512 521043 0 .cone false (0)) (InternalStep.mk 171162 520676 0) $
    .split (unitState 5 110 171162 533026 0 .cone false (0)) (InternalStep.mk 159082 532870 0) $
    .split (unitState 5 109 159082 544950 0 .cone false (0)) (InternalStep.mk 147368 544602 0) $
    .split (unitState 5 108 147368 556316 0 .cone false (0)) (InternalStep.mk 135891 556265 0) $
    .split (unitState 5 107 135891 567742 0 .cone false (0)) (InternalStep.mk 124762 567526 0) $
    .split (unitState 5 106 124762 578655 0 .cone false (0)) (InternalStep.mk 113897 578585 0) $
    .split (unitState 5 105 113897 589450 0 .cone false (0)) (InternalStep.mk 103341 589326 0) $
    .split (unitState 5 104 103341 599882 0 .cone false (0)) (InternalStep.mk 93054 599841 0) $
    .split (unitState 5 103 93054 610128 0 .cone false (0)) (InternalStep.mk 83121 609812 0) $
    .split (unitState 5 102 83121 619745 0 .cone false (0)) (InternalStep.mk 73389 619739 0) $
    .split (unitState 5 101 73389 629471 0 .cone false (0)) (InternalStep.mk 63933 629457 0) $
    .split (unitState 5 100 63933 638913 0 .cone false (0)) (InternalStep.mk 54745 638902 0) $
    .split (unitState 5 99 54745 648090 0 .cone false (0)) (InternalStep.mk 45837 648014 0) $
    .split (unitState 5 98 45837 656922 0 .cone false (0)) (InternalStep.mk 37191 656832 0) $
    .split (unitState 5 97 37191 665478 0 .cone false (0)) (InternalStep.mk 28809 665346 0) $
    .split (unitState 5 96 28809 673728 0 .cone false (0)) (InternalStep.mk 20664 673641 0) $
    .split (unitState 5 95 20664 681786 0 .cone false (0)) (InternalStep.mk 12749 681752 0) $
    .split (unitState 5 94 12749 689667 0 .cone false (0)) (InternalStep.mk 5076 689619 0) $
    .terminal (unitState 5 93 5076 697292 0 .cone false (0)) (.paired 687892 0 9400)
  right :=
    .split (unitState 140 4 23244 686174 421 .tangent true (0)) (InternalStep.mk 3 94478 0) $
    .split (unitState 140 3 3 117719 421 .cone true (0)) (InternalStep.mk 0 3334 0) $
    .terminal (unitState 140 2 0 3337 0 .cone true (0)) .square

def root_140_710682 : RootRecord where
  key := ⟨5, 140, 710682⟩
  split := ⟨false, 686175, 24507, unitBlocks 426, (678), 0⟩
  left :=
    .split (unitState 5 139 686175 23229 426 .enhanced false (678)) (InternalStep.mk 662196 23156 0) $
    .split (unitState 5 138 662196 47135 426 .cone false (0)) (InternalStep.mk 639078 46917 0) $
    .split (unitState 5 137 639078 70035 0 .cone false (0)) (InternalStep.mk 616089 69993 0) $
    .split (unitState 5 136 616089 92982 0 .cone false (0)) (InternalStep.mk 593606 92869 0) $
    .split (unitState 5 135 593606 115352 0 .cone false (0)) (InternalStep.mk 571617 115188 0) $
    .split (unitState 5 134 571617 137177 0 .cone false (0)) (InternalStep.mk 550070 137141 0) $
    .split (unitState 5 133 550070 158688 0 .cone false (0)) (InternalStep.mk 529074 158320 0) $
    .split (unitState 5 132 529074 179316 0 .cone false (0)) (InternalStep.mk 508464 179244 0) $
    .split (unitState 5 131 508464 199854 0 .cone false (0)) (InternalStep.mk 488368 199543 0) $
    .split (unitState 5 130 488368 219639 0 .cone false (0)) (InternalStep.mk 468676 219499 0) $
    .split (unitState 5 129 468676 239191 0 .cone false (0)) (InternalStep.mk 449436 239005 0) $
    .split (unitState 5 128 449436 258245 0 .cone false (0)) (InternalStep.mk 430592 258209 0) $
    .split (unitState 5 127 430592 277053 0 .cone false (0)) (InternalStep.mk 412242 276752 0) $
    .split (unitState 5 126 412242 295102 0 .cone false (0)) (InternalStep.mk 394254 295034 0) $
    .split (unitState 5 125 394254 313022 0 .cone false (0)) (InternalStep.mk 376775 312578 0) $
    .split (unitState 5 124 376775 330057 0 .cone false (0)) (InternalStep.mk 359600 330025 0) $
    .split (unitState 5 123 359600 347200 0 .cone false (0)) (InternalStep.mk 342924 346781 0) $
    .split (unitState 5 122 342924 363457 0 .cone false (0)) (InternalStep.mk 326594 363233 0) $
    .split (unitState 5 121 326594 379563 0 .cone false (0)) (InternalStep.mk 310607 379521 0) $
    .split (unitState 5 120 310607 395508 0 .cone false (0)) (InternalStep.mk 295014 395421 0) $
    .split (unitState 5 119 295014 411014 0 .cone false (0)) (InternalStep.mk 279888 410568 0) $
    .split (unitState 5 118 279888 425694 0 .cone false (0)) (InternalStep.mk 265028 425662 0) $
    .split (unitState 5 117 265028 440522 0 .cone false (0)) (InternalStep.mk 250614 440166 0) $
    .split (unitState 5 116 250614 454580 0 .cone false (0)) (InternalStep.mk 236495 454475 0) $
    .split (unitState 5 115 236495 468594 0 .cone false (0)) (InternalStep.mk 222778 468292 0) $
    .split (unitState 5 114 222778 482009 0 .cone false (0)) (InternalStep.mk 209361 481891 0) $
    .split (unitState 5 113 209361 495308 0 .cone false (0)) (InternalStep.mk 196281 495204 0) $
    .split (unitState 5 112 196281 508284 0 .cone false (0)) (InternalStep.mk 183512 508274 0) $
    .split (unitState 5 111 183512 521043 0 .cone false (0)) (InternalStep.mk 171162 520676 0) $
    .split (unitState 5 110 171162 533026 0 .cone false (0)) (InternalStep.mk 159082 532870 0) $
    .split (unitState 5 109 159082 544950 0 .cone false (0)) (InternalStep.mk 147368 544602 0) $
    .split (unitState 5 108 147368 556316 0 .cone false (0)) (InternalStep.mk 135891 556265 0) $
    .split (unitState 5 107 135891 567742 0 .cone false (0)) (InternalStep.mk 124762 567526 0) $
    .split (unitState 5 106 124762 578655 0 .cone false (0)) (InternalStep.mk 113897 578585 0) $
    .split (unitState 5 105 113897 589450 0 .cone false (0)) (InternalStep.mk 103341 589326 0) $
    .split (unitState 5 104 103341 599882 0 .cone false (0)) (InternalStep.mk 93054 599841 0) $
    .split (unitState 5 103 93054 610128 0 .cone false (0)) (InternalStep.mk 83121 609812 0) $
    .split (unitState 5 102 83121 619745 0 .cone false (0)) (InternalStep.mk 73389 619739 0) $
    .split (unitState 5 101 73389 629471 0 .cone false (0)) (InternalStep.mk 63933 629457 0) $
    .split (unitState 5 100 63933 638913 0 .cone false (0)) (InternalStep.mk 54745 638902 0) $
    .split (unitState 5 99 54745 648090 0 .cone false (0)) (InternalStep.mk 45837 648014 0) $
    .split (unitState 5 98 45837 656922 0 .cone false (0)) (InternalStep.mk 37191 656832 0) $
    .split (unitState 5 97 37191 665478 0 .cone false (0)) (InternalStep.mk 28809 665346 0) $
    .split (unitState 5 96 28809 673728 0 .cone false (0)) (InternalStep.mk 20664 673641 0) $
    .split (unitState 5 95 20664 681786 0 .cone false (0)) (InternalStep.mk 12749 681752 0) $
    .split (unitState 5 94 12749 689667 0 .cone false (0)) (InternalStep.mk 5076 689619 0) $
    .terminal (unitState 5 93 5076 697292 0 .cone false (0)) (.paired 687892 0 9400)
  right :=
    .split (unitState 140 4 23229 686175 426 .tangent true (0)) (InternalStep.mk 3 94478 0) $
    .split (unitState 140 3 3 117704 426 .cone true (0)) (InternalStep.mk 0 3334 0) $
    .terminal (unitState 140 2 0 3337 0 .cone true (0)) .square

def root_141_730670 : RootRecord where
  key := ⟨5, 141, 730670⟩
  split := ⟨false, 705647, 25023, unitBlocks 10, (-604), 0⟩
  left :=
    .split (unitState 5 140 705647 24993 10 .enhanced false (-604)) (InternalStep.mk 681163 24908 0) $
    .split (unitState 5 139 681163 49392 10 .cone false (0)) (InternalStep.mk 657192 49318 0) $
    .split (unitState 5 138 657192 73289 0 .cone false (0)) (InternalStep.mk 633765 73019 0) $
    .split (unitState 5 137 633765 96446 0 .cone false (0)) (InternalStep.mk 610883 95978 0) $
    .split (unitState 5 136 610883 118860 0 .cone false (0)) (InternalStep.mk 588404 118730 0) $
    .split (unitState 5 135 588404 141209 0 .cone false (0)) (InternalStep.mk 566487 140758 0) $
    .split (unitState 5 134 566487 162675 0 .cone false (0)) (InternalStep.mk 544978 162487 0) $
    .split (unitState 5 133 544978 183996 0 .cone false (0)) (InternalStep.mk 524020 183476 0) $
    .split (unitState 5 132 524020 204434 0 .cone false (0)) (InternalStep.mk 503415 204341 0) $
    .split (unitState 5 131 503415 224946 0 .cone false (0)) (InternalStep.mk 483259 224872 0) $
    .split (unitState 5 130 483259 245028 0 .cone false (0)) (InternalStep.mk 463541 244990 0) $
    .split (unitState 5 129 463541 264708 0 .cone false (0)) (InternalStep.mk 444276 264620 0) $
    .split (unitState 5 128 444276 283885 0 .cone false (0)) (InternalStep.mk 425440 283816 0) $
    .split (unitState 5 127 425440 302652 0 .cone false (0)) (InternalStep.mk 407035 302568 0) $
    .split (unitState 5 126 407035 320973 0 .cone false (0)) (InternalStep.mk 389088 320741 0) $
    .split (unitState 5 125 389088 338688 0 .cone false (0)) (InternalStep.mk 371525 338576 0) $
    .split (unitState 5 124 371525 356139 0 .cone false (0)) (InternalStep.mk 354361 356062 0) $
    .split (unitState 5 123 354361 373226 0 .cone false (0)) (InternalStep.mk 337635 373004 0) $
    .split (unitState 5 122 337635 389730 0 .cone false (0)) (InternalStep.mk 321287 389576 0) $
    .split (unitState 5 121 321287 405924 0 .cone false (0)) (InternalStep.mk 305404 405468 0) $
    .split (unitState 5 120 305404 421351 0 .cone false (0)) (InternalStep.mk 289794 421330 0) $
    .split (unitState 5 119 289794 436940 0 .cone false (0)) (InternalStep.mk 274652 436556 0) $
    .split (unitState 5 118 274652 451698 0 .cone false (0)) (InternalStep.mk 259836 451490 0) $
    .split (unitState 5 117 259836 466306 0 .cone false (0)) (InternalStep.mk 245349 466238 0) $
    .split (unitState 5 116 245349 480725 0 .cone false (0)) (InternalStep.mk 231217 480670 0) $
    .split (unitState 5 115 231217 494802 0 .cone false (0)) (InternalStep.mk 217488 494546 0) $
    .split (unitState 5 114 217488 508275 0 .cone false (0)) (InternalStep.mk 204060 508199 0) $
    .split (unitState 5 113 204060 521627 0 .cone false (0)) (InternalStep.mk 190970 521561 0) $
    .split (unitState 5 112 190970 534651 0 .cone false (0)) (InternalStep.mk 178220 534564 0) $
    .split (unitState 5 111 178220 547314 0 .cone false (0)) (InternalStep.mk 165834 547088 0) $
    .split (unitState 5 110 165834 559474 0 .cone false (0)) (InternalStep.mk 153747 559344 0) $
    .split (unitState 5 109 153747 571431 0 .cone false (0)) (InternalStep.mk 142027 571105 0) $
    .split (unitState 5 108 142027 582825 0 .cone false (0)) (InternalStep.mk 130545 582792 0) $
    .split (unitState 5 107 130545 594274 0 .cone false (0)) (InternalStep.mk 119412 594072 0) $
    .split (unitState 5 106 119412 605205 0 .cone false (0)) (InternalStep.mk 108544 605145 0) $
    .split (unitState 5 105 108544 616013 0 .cone false (0)) (InternalStep.mk 97986 615895 0) $
    .split (unitState 5 104 97986 626453 0 .cone false (0)) (InternalStep.mk 87698 626414 0) $
    .split (unitState 5 103 87698 636702 0 .cone false (0)) (InternalStep.mk 77765 636384 0) $
    .split (unitState 5 102 77765 646317 0 .cone false (0)) (InternalStep.mk 68034 646305 0) $
    .split (unitState 5 101 68034 656036 0 .cone false (0)) (InternalStep.mk 58580 656012 0) $
    .split (unitState 5 100 58580 665466 0 .cone false (0)) (InternalStep.mk 49395 665441 0) $
    .split (unitState 5 99 49395 674626 0 .cone false (0)) (InternalStep.mk 40491 674532 0) $
    .split (unitState 5 98 40491 683436 0 .cone false (0)) (InternalStep.mk 31850 683324 0) $
    .split (unitState 5 97 31850 691965 0 .cone false (0)) (InternalStep.mk 23474 691807 0) $
    .split (unitState 5 96 23474 700183 0 .cone false (0)) (InternalStep.mk 15312 700161 0) $
    .split (unitState 5 95 15312 708323 0 .cone false (0)) (InternalStep.mk 7429 708160 0) $
    .terminal (unitState 5 94 7429 716043 0 .cone false (0)) (.paired 715027 0 1016)
  right :=
    .split (unitState 141 4 24993 705647 10 .tangent true (0)) (InternalStep.mk 1 96708 0) $
    .split (unitState 141 3 1 121700 10 .cone true (0)) (InternalStep.mk 1 3290 0) $
    .terminal (unitState 141 2 1 3290 0 .cone true (0)) .square

def root_141_730671 : RootRecord where
  key := ⟨5, 141, 730671⟩
  split := ⟨false, 705648, 25023, unitBlocks 15, (102), 0⟩
  left :=
    .split (unitState 5 140 705648 24978 15 .enhanced false (102)) (InternalStep.mk 681163 24892 0) $
    .split (unitState 5 139 681163 49377 15 .cone false (0)) (InternalStep.mk 657192 49318 0) $
    .split (unitState 5 138 657192 73289 0 .cone false (0)) (InternalStep.mk 633765 73019 0) $
    .split (unitState 5 137 633765 96446 0 .cone false (0)) (InternalStep.mk 610883 95978 0) $
    .split (unitState 5 136 610883 118860 0 .cone false (0)) (InternalStep.mk 588404 118730 0) $
    .split (unitState 5 135 588404 141209 0 .cone false (0)) (InternalStep.mk 566487 140758 0) $
    .split (unitState 5 134 566487 162675 0 .cone false (0)) (InternalStep.mk 544978 162487 0) $
    .split (unitState 5 133 544978 183996 0 .cone false (0)) (InternalStep.mk 524020 183476 0) $
    .split (unitState 5 132 524020 204434 0 .cone false (0)) (InternalStep.mk 503415 204341 0) $
    .split (unitState 5 131 503415 224946 0 .cone false (0)) (InternalStep.mk 483259 224872 0) $
    .split (unitState 5 130 483259 245028 0 .cone false (0)) (InternalStep.mk 463541 244990 0) $
    .split (unitState 5 129 463541 264708 0 .cone false (0)) (InternalStep.mk 444276 264620 0) $
    .split (unitState 5 128 444276 283885 0 .cone false (0)) (InternalStep.mk 425440 283816 0) $
    .split (unitState 5 127 425440 302652 0 .cone false (0)) (InternalStep.mk 407035 302568 0) $
    .split (unitState 5 126 407035 320973 0 .cone false (0)) (InternalStep.mk 389088 320741 0) $
    .split (unitState 5 125 389088 338688 0 .cone false (0)) (InternalStep.mk 371525 338576 0) $
    .split (unitState 5 124 371525 356139 0 .cone false (0)) (InternalStep.mk 354361 356062 0) $
    .split (unitState 5 123 354361 373226 0 .cone false (0)) (InternalStep.mk 337635 373004 0) $
    .split (unitState 5 122 337635 389730 0 .cone false (0)) (InternalStep.mk 321287 389576 0) $
    .split (unitState 5 121 321287 405924 0 .cone false (0)) (InternalStep.mk 305404 405468 0) $
    .split (unitState 5 120 305404 421351 0 .cone false (0)) (InternalStep.mk 289794 421330 0) $
    .split (unitState 5 119 289794 436940 0 .cone false (0)) (InternalStep.mk 274652 436556 0) $
    .split (unitState 5 118 274652 451698 0 .cone false (0)) (InternalStep.mk 259836 451490 0) $
    .split (unitState 5 117 259836 466306 0 .cone false (0)) (InternalStep.mk 245349 466238 0) $
    .split (unitState 5 116 245349 480725 0 .cone false (0)) (InternalStep.mk 231217 480670 0) $
    .split (unitState 5 115 231217 494802 0 .cone false (0)) (InternalStep.mk 217488 494546 0) $
    .split (unitState 5 114 217488 508275 0 .cone false (0)) (InternalStep.mk 204060 508199 0) $
    .split (unitState 5 113 204060 521627 0 .cone false (0)) (InternalStep.mk 190970 521561 0) $
    .split (unitState 5 112 190970 534651 0 .cone false (0)) (InternalStep.mk 178220 534564 0) $
    .split (unitState 5 111 178220 547314 0 .cone false (0)) (InternalStep.mk 165834 547088 0) $
    .split (unitState 5 110 165834 559474 0 .cone false (0)) (InternalStep.mk 153747 559344 0) $
    .split (unitState 5 109 153747 571431 0 .cone false (0)) (InternalStep.mk 142027 571105 0) $
    .split (unitState 5 108 142027 582825 0 .cone false (0)) (InternalStep.mk 130545 582792 0) $
    .split (unitState 5 107 130545 594274 0 .cone false (0)) (InternalStep.mk 119412 594072 0) $
    .split (unitState 5 106 119412 605205 0 .cone false (0)) (InternalStep.mk 108544 605145 0) $
    .split (unitState 5 105 108544 616013 0 .cone false (0)) (InternalStep.mk 97986 615895 0) $
    .split (unitState 5 104 97986 626453 0 .cone false (0)) (InternalStep.mk 87698 626414 0) $
    .split (unitState 5 103 87698 636702 0 .cone false (0)) (InternalStep.mk 77765 636384 0) $
    .split (unitState 5 102 77765 646317 0 .cone false (0)) (InternalStep.mk 68034 646305 0) $
    .split (unitState 5 101 68034 656036 0 .cone false (0)) (InternalStep.mk 58580 656012 0) $
    .split (unitState 5 100 58580 665466 0 .cone false (0)) (InternalStep.mk 49395 665441 0) $
    .split (unitState 5 99 49395 674626 0 .cone false (0)) (InternalStep.mk 40491 674532 0) $
    .split (unitState 5 98 40491 683436 0 .cone false (0)) (InternalStep.mk 31850 683324 0) $
    .split (unitState 5 97 31850 691965 0 .cone false (0)) (InternalStep.mk 23474 691807 0) $
    .split (unitState 5 96 23474 700183 0 .cone false (0)) (InternalStep.mk 15312 700161 0) $
    .split (unitState 5 95 15312 708323 0 .cone false (0)) (InternalStep.mk 7429 708160 0) $
    .terminal (unitState 5 94 7429 716043 0 .cone false (0)) (.paired 715027 0 1016)
  right :=
    .split (unitState 141 4 24978 705648 15 .tangent true (0)) (InternalStep.mk 1 96708 0) $
    .split (unitState 141 3 1 121685 15 .cone true (0)) (InternalStep.mk 1 3290 0) $
    .terminal (unitState 141 2 1 3290 0 .cone true (0)) .square

def root_142_751079 : RootRecord where
  key := ⟨5, 142, 751079⟩
  split := ⟨false, 725532, 25547, unitBlocks 43, (-315), 0⟩
  left :=
    .split (unitState 5 141 725532 25418 43 .enhanced false (-315)) (InternalStep.mk 700629 24943 0) $
    .split (unitState 5 140 700629 49846 43 .cone false (0)) (InternalStep.mk 676158 49833 0) $
    .split (unitState 5 139 676158 74304 0 .cone false (0)) (InternalStep.mk 652188 74195 0) $
    .split (unitState 5 138 652188 98165 0 .cone false (0)) (InternalStep.mk 628728 98025 0) $
    .split (unitState 5 137 628728 121485 0 .cone false (0)) (InternalStep.mk 605814 121143 0) $
    .split (unitState 5 136 605814 144057 0 .cone false (0)) (InternalStep.mk 583304 144049 0) $
    .split (unitState 5 135 583304 166559 0 .cone false (0)) (InternalStep.mk 561357 166226 0) $
    .split (unitState 5 134 561357 188173 0 .cone false (0)) (InternalStep.mk 539819 188099 0) $
    .split (unitState 5 133 539819 209637 0 .cone false (0)) (InternalStep.mk 518833 209227 0) $
    .split (unitState 5 132 518833 230213 0 .cone false (0)) (InternalStep.mk 498234 230095 0) $
    .split (unitState 5 131 498234 250694 0 .cone false (0)) (InternalStep.mk 478150 250333 0) $
    .split (unitState 5 130 478150 270417 0 .cone false (0)) (InternalStep.mk 458471 270223 0) $
    .split (unitState 5 129 458471 289902 0 .cone false (0)) (InternalStep.mk 439245 289658 0) $
    .split (unitState 5 128 439245 308884 0 .cone false (0)) (InternalStep.mk 420416 308786 0) $
    .split (unitState 5 127 420416 327615 0 .cone false (0)) (InternalStep.mk 402082 327248 0) $
    .split (unitState 5 126 402082 345582 0 .cone false (0)) (InternalStep.mk 384111 345444 0) $
    .split (unitState 5 125 384111 363415 0 .cone false (0)) (InternalStep.mk 366525 363393 0) $
    .split (unitState 5 124 366525 380979 0 .cone false (0)) (InternalStep.mk 349370 380865 0) $
    .split (unitState 5 123 349370 398020 0 .cone false (0)) (InternalStep.mk 332592 398003 0) $
    .split (unitState 5 122 332592 414781 0 .cone false (0)) (InternalStep.mk 316224 414705 0) $
    .split (unitState 5 121 316224 431073 0 .cone false (0)) (InternalStep.mk 300322 430691 0) $
    .split (unitState 5 120 300322 446593 0 .cone false (0)) (InternalStep.mk 284724 446523 0) $
    .split (unitState 5 119 284724 462121 0 .cone false (0)) (InternalStep.mk 269535 461922 0) $
    .split (unitState 5 118 269535 477111 0 .cone false (0)) (InternalStep.mk 254703 476965 0) $
    .split (unitState 5 117 254703 491797 0 .cone false (0)) (InternalStep.mk 240201 491787 0) $
    .split (unitState 5 116 240201 506289 0 .cone false (0)) (InternalStep.mk 226055 506288 0) $
    .split (unitState 5 115 226055 520434 0 .cone false (0)) (InternalStep.mk 212313 520228 0) $
    .split (unitState 5 114 212313 533970 0 .cone false (0)) (InternalStep.mk 198873 533940 0) $
    .split (unitState 5 113 198873 547380 0 .cone false (0)) (InternalStep.mk 185772 547356 0) $
    .split (unitState 5 112 185772 560457 0 .cone false (0)) (InternalStep.mk 173012 560408 0) $
    .split (unitState 5 111 173012 573168 0 .cone false (0)) (InternalStep.mk 160617 572976 0) $
    .split (unitState 5 110 160617 585371 0 .cone false (0)) (InternalStep.mk 148522 585271 0) $
    .split (unitState 5 109 148522 597366 0 .cone false (0)) (InternalStep.mk 136795 597066 0) $
    .split (unitState 5 108 136795 608793 0 .cone false (0)) (InternalStep.mk 125307 608782 0) $
    .split (unitState 5 107 125307 620270 0 .cone false (0)) (InternalStep.mk 114169 620086 0) $
    .split (unitState 5 106 114169 631224 0 .cone false (0)) (InternalStep.mk 103297 631178 0) $
    .split (unitState 5 105 103297 642050 0 .cone false (0)) (InternalStep.mk 92736 641942 0) $
    .split (unitState 5 104 92736 652503 0 .cone false (0)) (InternalStep.mk 82446 652470 0) $
    .split (unitState 5 103 82446 662760 0 .cone false (0)) (InternalStep.mk 72512 662444 0) $
    .split (unitState 5 102 72512 672378 0 .cone false (0)) (InternalStep.mk 62781 672364 0) $
    .split (unitState 5 101 62781 682095 0 .cone false (0)) (InternalStep.mk 53328 682065 0) $
    .split (unitState 5 100 53328 691518 0 .cone false (0)) (InternalStep.mk 44145 691483 0) $
    .split (unitState 5 99 44145 700666 0 .cone false (0)) (InternalStep.mk 35244 700558 0) $
    .split (unitState 5 98 35244 709459 0 .cone false (0)) (InternalStep.mk 26607 709329 0) $
    .split (unitState 5 97 26607 717966 0 .cone false (0)) (InternalStep.mk 18236 717786 0) $
    .split (unitState 5 96 18236 726157 0 .cone false (0)) (InternalStep.mk 10080 726109 0) $
    .split (unitState 5 95 10080 734265 0 .cone false (0)) (InternalStep.mk 2204 734072 0) $
    .terminal (unitState 5 94 2204 741948 0 .cone false (0)) (.paired 720252 0 21696)
  right :=
    .split (unitState 142 4 25418 725532 43 .tangent true (0)) (InternalStep.mk 0 98863 0) $
    .split (unitState 142 3 0 124281 43 .cone true (0)) (InternalStep.mk 0 3432 0) $
    .terminal (unitState 142 2 0 3432 0 .cone true (0)) .square

def root_142_751080 : RootRecord where
  key := ⟨5, 142, 751080⟩
  split := ⟨false, 725533, 25547, unitBlocks 48, (396), 0⟩
  left :=
    .split (unitState 5 141 725533 25403 48 .enhanced false (396)) (InternalStep.mk 700629 24927 0) $
    .split (unitState 5 140 700629 49831 48 .cone false (0)) (InternalStep.mk 676193 49694 0) $
    .split (unitState 5 139 676193 74130 0 .cone false (0)) (InternalStep.mk 652327 73608 0) $
    .split (unitState 5 138 652327 97474 0 .cone false (0)) (InternalStep.mk 628866 97338 0) $
    .split (unitState 5 137 628866 120799 0 .cone false (0)) (InternalStep.mk 605951 120461 0) $
    .split (unitState 5 136 605951 143376 0 .cone false (0)) (InternalStep.mk 583440 143372 0) $
    .split (unitState 5 135 583440 165883 0 .cone false (0)) (InternalStep.mk 561492 165554 0) $
    .split (unitState 5 134 561492 187502 0 .cone false (0)) (InternalStep.mk 539953 187432 0) $
    .split (unitState 5 133 539953 208971 0 .cone false (0)) (InternalStep.mk 518966 208565 0) $
    .split (unitState 5 132 518966 229552 0 .cone false (0)) (InternalStep.mk 498366 229438 0) $
    .split (unitState 5 131 498366 250038 0 .cone false (0)) (InternalStep.mk 478281 249681 0) $
    .split (unitState 5 130 478281 269766 0 .cone false (0)) (InternalStep.mk 458601 269576 0) $
    .split (unitState 5 129 458601 289256 0 .cone false (0)) (InternalStep.mk 439374 289016 0) $
    .split (unitState 5 128 439374 308243 0 .cone false (0)) (InternalStep.mk 420544 308149 0) $
    .split (unitState 5 127 420544 326979 0 .cone false (0)) (InternalStep.mk 402209 326616 0) $
    .split (unitState 5 126 402209 344951 0 .cone false (0)) (InternalStep.mk 384237 344817 0) $
    .split (unitState 5 125 384237 362789 0 .cone false (0)) (InternalStep.mk 366650 362771 0) $
    .split (unitState 5 124 366650 380358 0 .cone false (0)) (InternalStep.mk 349494 380248 0) $
    .split (unitState 5 123 349494 397404 0 .cone false (0)) (InternalStep.mk 332715 397391 0) $
    .split (unitState 5 122 332715 414170 0 .cone false (0)) (InternalStep.mk 316346 414098 0) $
    .split (unitState 5 121 316346 430467 0 .cone false (0)) (InternalStep.mk 300443 430089 0) $
    .split (unitState 5 120 300443 445992 0 .cone false (0)) (InternalStep.mk 284844 445926 0) $
    .split (unitState 5 119 284844 461525 0 .cone false (0)) (InternalStep.mk 269654 461330 0) $
    .split (unitState 5 118 269654 476520 0 .cone false (0)) (InternalStep.mk 254821 476378 0) $
    .split (unitState 5 117 254821 491211 0 .cone false (0)) (InternalStep.mk 240318 491205 0) $
    .split (unitState 5 116 240318 505708 0 .cone false (0)) (InternalStep.mk 226200 505596 0) $
    .split (unitState 5 115 226200 519714 0 .cone false (0)) (InternalStep.mk 212428 519627 0) $
    .split (unitState 5 114 212428 533399 0 .cone false (0)) (InternalStep.mk 198987 533373 0) $
    .split (unitState 5 113 198987 546814 0 .cone false (0)) (InternalStep.mk 185885 546794 0) $
    .split (unitState 5 112 185885 559896 0 .cone false (0)) (InternalStep.mk 173124 559851 0) $
    .split (unitState 5 111 173124 572612 0 .cone false (0)) (InternalStep.mk 160728 572424 0) $
    .split (unitState 5 110 160728 584820 0 .cone false (0)) (InternalStep.mk 148632 584724 0) $
    .split (unitState 5 109 148632 596820 0 .cone false (0)) (InternalStep.mk 136904 596524 0) $
    .split (unitState 5 108 136904 608252 0 .cone false (0)) (InternalStep.mk 125415 608245 0) $
    .split (unitState 5 107 125415 619734 0 .cone false (0)) (InternalStep.mk 114276 619554 0) $
    .split (unitState 5 106 114276 630693 0 .cone false (0)) (InternalStep.mk 103403 630651 0) $
    .split (unitState 5 105 103403 641524 0 .cone false (0)) (InternalStep.mk 92841 641420 0) $
    .split (unitState 5 104 92841 651982 0 .cone false (0)) (InternalStep.mk 82550 651953 0) $
    .split (unitState 5 103 82550 662244 0 .cone false (0)) (InternalStep.mk 72615 661932 0) $
    .split (unitState 5 102 72615 671867 0 .cone false (0)) (InternalStep.mk 62883 671857 0) $
    .split (unitState 5 101 62883 681589 0 .cone false (0)) (InternalStep.mk 53429 681563 0) $
    .split (unitState 5 100 53429 691017 0 .cone false (0)) (InternalStep.mk 44245 690986 0) $
    .split (unitState 5 99 44245 700170 0 .cone false (0)) (InternalStep.mk 35343 700066 0) $
    .split (unitState 5 98 35343 708968 0 .cone false (0)) (InternalStep.mk 26705 708842 0) $
    .split (unitState 5 97 26705 717480 0 .cone false (0)) (InternalStep.mk 18333 717304 0) $
    .split (unitState 5 96 18333 725676 0 .cone false (0)) (InternalStep.mk 10176 725632 0) $
    .split (unitState 5 95 10176 733789 0 .cone false (0)) (InternalStep.mk 2299 733600 0) $
    .terminal (unitState 5 94 2299 741477 0 .cone false (0)) (.paired 720157 0 21320)
  right :=
    .split (unitState 142 4 25403 725533 48 .tangent true (0)) (InternalStep.mk 0 98863 0) $
    .split (unitState 142 3 0 124266 48 .cone true (0)) (InternalStep.mk 0 3432 0) $
    .terminal (unitState 142 2 0 3432 0 .cone true (0)) .square

def root_143_771912 : RootRecord where
  key := ⟨5, 143, 771912⟩
  split := ⟨false, 745833, 26079, unitBlocks 492, (-432), 0⟩
  left :=
    .split (unitState 5 142 745833 24603 492 .enhanced false (-432)) (InternalStep.mk 720295 24573 0) $
    .split (unitState 5 141 720295 50111 492 .cone false (0)) (InternalStep.mk 695694 49909 0) $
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
    .split (unitState 143 4 24603 745833 492 .tangent true (0)) (InternalStep.mk 0 100941 0) $
    .split (unitState 143 3 0 125544 492 .cone true (0)) (InternalStep.mk 0 3480 0) $
    .terminal (unitState 143 2 0 3480 0 .cone true (0)) .square

def records16 : List RootRecord := [root_139_691105, root_140_710681, root_140_710682, root_141_730670, root_141_730671, root_142_751079, root_142_751080, root_143_771912]

set_option maxHeartbeats 6000000 in
private theorem records16_checked_impl : records16.all RootRecord.degreeFiveChecked = true := by decide +kernel

theorem records16_checked : records16.all RootRecord.degreeFiveChecked = true := records16_checked_impl

end
end BDD.GeneralDegree.DegreeFive.Bridge
