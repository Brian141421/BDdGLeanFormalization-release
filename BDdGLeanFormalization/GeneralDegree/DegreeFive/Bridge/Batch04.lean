module

public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Support

import all Mathlib.Data.List.Sort

namespace BDD.GeneralDegree.DegreeFive.Bridge

@[expose] public section
open UnitTransfer

set_option maxRecDepth 8192

def root_91_134044 : RootRecord where
  key := ⟨5, 91, 134044⟩
  split := ⟨false, 127062, 6982, unitBlocks 195, (0), 0⟩
  left :=
    .split (unitState 5 90 127062 6397 195 .enhanced false (0)) (InternalStep.mk 120303 6388 0) $
    .split (unitState 5 89 120303 13147 195 .cone false (0)) (InternalStep.mk 113920 13084 0) $
    .split (unitState 5 88 113920 19467 0 .cone false (0)) (InternalStep.mk 107602 19394 0) $
    .split (unitState 5 87 107602 25712 0 .cone false (0)) (InternalStep.mk 101529 25484 0) $
    .split (unitState 5 86 101529 31557 0 .cone false (0)) (InternalStep.mk 95632 31429 0) $
    .split (unitState 5 85 95632 37326 0 .cone false (0)) (InternalStep.mk 89947 37138 0) $
    .split (unitState 5 84 89947 42823 0 .cone false (0)) (InternalStep.mk 84420 42771 0) $
    .split (unitState 5 83 84420 48298 0 .cone false (0)) (InternalStep.mk 79099 48175 0) $
    .split (unitState 5 82 79099 53496 0 .cone false (0)) (InternalStep.mk 73964 53364 0) $
    .split (unitState 5 81 73964 58499 0 .cone false (0)) (InternalStep.mk 69012 58353 0) $
    .split (unitState 5 80 69012 63305 0 .cone false (0)) (InternalStep.mk 64216 63235 0) $
    .split (unitState 5 79 64216 68031 0 .cone false (0)) (InternalStep.mk 59645 67748 0) $
    .split (unitState 5 78 59645 72319 0 .cone false (0)) (InternalStep.mk 55185 72257 0) $
    .split (unitState 5 77 55185 76717 0 .cone false (0)) (InternalStep.mk 50897 76619 0) $
    .split (unitState 5 76 50897 80907 0 .cone false (0)) (InternalStep.mk 46759 80844 0) $
    .split (unitState 5 75 46759 84982 0 .cone false (0)) (InternalStep.mk 42765 84962 0) $
    .split (unitState 5 74 42765 88956 0 .cone false (0)) (InternalStep.mk 38924 88928 0) $
    .split (unitState 5 73 38924 92769 0 .cone false (0)) (InternalStep.mk 35259 92627 0) $
    .split (unitState 5 72 35259 96292 0 .cone false (0)) (InternalStep.mk 31716 96234 0) $
    .split (unitState 5 71 31716 99777 0 .cone false (0)) (InternalStep.mk 28329 99654 0) $
    .split (unitState 5 70 28329 103041 0 .cone false (0)) (InternalStep.mk 25074 102933 0) $
    .split (unitState 5 69 25074 106188 0 .cone false (0)) (InternalStep.mk 21942 106116 0) $
    .split (unitState 5 68 21942 109248 0 .cone false (0)) (InternalStep.mk 18921 109245 0) $
    .split (unitState 5 67 18921 112266 0 .cone false (0)) (InternalStep.mk 16080 112046 0) $
    .split (unitState 5 66 16080 114887 0 .cone false (0)) (InternalStep.mk 13332 114779 0) $
    .split (unitState 5 65 13332 117527 0 .cone false (0)) (InternalStep.mk 10738 117277 0) $
    .split (unitState 5 64 10738 119871 0 .cone false (0)) (InternalStep.mk 8208 119820 0) $
    .split (unitState 5 63 8208 122350 0 .cone false (0)) (InternalStep.mk 5796 122272 0) $
    .split (unitState 5 62 5796 124684 0 .cone false (0)) (InternalStep.mk 3472 124684 0) $
    .split (unitState 5 61 3472 127008 0 .cone false (0)) (InternalStep.mk 1281 126896 0) $
    .terminal (unitState 5 60 1281 129087 0 .cone false (0)) (.paired 125794 12 3269)
  right :=
    .split (unitState 91 4 6397 127062 195 .tangent true (0)) (InternalStep.mk 0 26529 0) $
    .split (unitState 91 3 0 32926 195 .cone true (0)) (InternalStep.mk 0 1426 0) $
    .terminal (unitState 91 2 0 1426 0 .cone true (0)) .square

def root_92_139796 : RootRecord where
  key := ⟨5, 92, 139796⟩
  split := ⟨false, 132590, 7206, unitBlocks 4, (-68), 0⟩
  left :=
    .split (unitState 5 91 132590 7194 4 .enhanced false (-68)) (InternalStep.mk 125671 6947 0) $
    .split (unitState 5 90 125671 13866 4 .cone false (0)) (InternalStep.mk 118953 13704 0) $
    .split (unitState 5 89 118953 20422 0 .cone false (0)) (InternalStep.mk 112407 20418 0) $
    .split (unitState 5 88 112407 26964 0 .cone false (0)) (InternalStep.mk 106084 26910 0) $
    .split (unitState 5 87 106084 33233 0 .cone false (0)) (InternalStep.mk 99963 33194 0) $
    .split (unitState 5 86 99963 39315 0 .cone false (0)) (InternalStep.mk 94041 39285 0) $
    .split (unitState 5 85 94041 45207 0 .cone false (0)) (InternalStep.mk 88332 45113 0) $
    .split (unitState 5 84 88332 50822 0 .cone false (0)) (InternalStep.mk 82803 50777 0) $
    .split (unitState 5 83 82803 56306 0 .cone false (0)) (InternalStep.mk 77522 56024 0) $
    .split (unitState 5 82 77522 61305 0 .cone false (0)) (InternalStep.mk 72365 61259 0) $
    .split (unitState 5 81 72365 66416 0 .cone false (0)) (InternalStep.mk 67392 66352 0) $
    .split (unitState 5 80 67392 71325 0 .cone false (0)) (InternalStep.mk 62596 71254 0) $
    .split (unitState 5 79 62596 76050 0 .cone false (0)) (InternalStep.mk 57986 75920 0) $
    .split (unitState 5 78 57986 80530 0 .cone false (0)) (InternalStep.mk 53547 80384 0) $
    .split (unitState 5 77 53547 84823 0 .cone false (0)) (InternalStep.mk 49280 84641 0) $
    .split (unitState 5 76 49280 88908 0 .cone false (0)) (InternalStep.mk 45144 88836 0) $
    .split (unitState 5 75 45144 92972 0 .cone false (0)) (InternalStep.mk 41190 92793 0) $
    .split (unitState 5 74 41190 96747 0 .cone false (0)) (InternalStep.mk 37370 96635 0) $
    .split (unitState 5 73 37370 100455 0 .cone false (0)) (InternalStep.mk 33726 100229 0) $
    .split (unitState 5 72 33726 103873 0 .cone false (0)) (InternalStep.mk 30168 103873 0) $
    .split (unitState 5 71 30168 107431 0 .cone false (0)) (InternalStep.mk 26767 107362 0) $
    .split (unitState 5 70 26767 110763 0 .cone false (0)) (InternalStep.mk 23499 110705 0) $
    .split (unitState 5 69 23499 113973 0 .cone false (0)) (InternalStep.mk 20355 113947 0) $
    .split (unitState 5 68 20355 117091 0 .cone false (0)) (InternalStep.mk 17340 117063 0) $
    .split (unitState 5 67 17340 120078 0 .cone false (0)) (InternalStep.mk 14472 119963 0) $
    .split (unitState 5 66 14472 122831 0 .cone false (0)) (InternalStep.mk 11715 122757 0) $
    .split (unitState 5 65 11715 125514 0 .cone false (0)) (InternalStep.mk 9113 125294 0) $
    .split (unitState 5 64 9113 127896 0 .cone false (0)) (InternalStep.mk 6576 127871 0) $
    .split (unitState 5 63 6576 130408 0 .cone false (0)) (InternalStep.mk 4158 130352 0) $
    .split (unitState 5 62 4158 132770 0 .cone false (0)) (InternalStep.mk 1860 132666 0) $
    .terminal (unitState 5 61 1860 134964 0 .cone false (0)) (.paired 133548 0 1416)
  right :=
    .split (unitState 92 4 7194 132590 4 .tangent true (0)) (InternalStep.mk 3 27193 0) $
    .split (unitState 92 3 3 34384 4 .cone true (0)) (InternalStep.mk 0 1454 0) $
    .terminal (unitState 92 2 0 1457 0 .cone true (0)) .square

def root_92_139797 : RootRecord where
  key := ⟨5, 92, 139797⟩
  split := ⟨false, 132591, 7206, unitBlocks 9, (393), 0⟩
  left :=
    .split (unitState 5 91 132591 7179 9 .enhanced false (393)) (InternalStep.mk 125671 6931 0) $
    .split (unitState 5 90 125671 13851 9 .cone false (0)) (InternalStep.mk 118953 13704 0) $
    .split (unitState 5 89 118953 20422 0 .cone false (0)) (InternalStep.mk 112407 20418 0) $
    .split (unitState 5 88 112407 26964 0 .cone false (0)) (InternalStep.mk 106084 26910 0) $
    .split (unitState 5 87 106084 33233 0 .cone false (0)) (InternalStep.mk 99963 33194 0) $
    .split (unitState 5 86 99963 39315 0 .cone false (0)) (InternalStep.mk 94041 39285 0) $
    .split (unitState 5 85 94041 45207 0 .cone false (0)) (InternalStep.mk 88332 45113 0) $
    .split (unitState 5 84 88332 50822 0 .cone false (0)) (InternalStep.mk 82803 50777 0) $
    .split (unitState 5 83 82803 56306 0 .cone false (0)) (InternalStep.mk 77522 56024 0) $
    .split (unitState 5 82 77522 61305 0 .cone false (0)) (InternalStep.mk 72365 61259 0) $
    .split (unitState 5 81 72365 66416 0 .cone false (0)) (InternalStep.mk 67392 66352 0) $
    .split (unitState 5 80 67392 71325 0 .cone false (0)) (InternalStep.mk 62596 71254 0) $
    .split (unitState 5 79 62596 76050 0 .cone false (0)) (InternalStep.mk 57986 75920 0) $
    .split (unitState 5 78 57986 80530 0 .cone false (0)) (InternalStep.mk 53547 80384 0) $
    .split (unitState 5 77 53547 84823 0 .cone false (0)) (InternalStep.mk 49280 84641 0) $
    .split (unitState 5 76 49280 88908 0 .cone false (0)) (InternalStep.mk 45144 88836 0) $
    .split (unitState 5 75 45144 92972 0 .cone false (0)) (InternalStep.mk 41190 92793 0) $
    .split (unitState 5 74 41190 96747 0 .cone false (0)) (InternalStep.mk 37370 96635 0) $
    .split (unitState 5 73 37370 100455 0 .cone false (0)) (InternalStep.mk 33726 100229 0) $
    .split (unitState 5 72 33726 103873 0 .cone false (0)) (InternalStep.mk 30168 103873 0) $
    .split (unitState 5 71 30168 107431 0 .cone false (0)) (InternalStep.mk 26767 107362 0) $
    .split (unitState 5 70 26767 110763 0 .cone false (0)) (InternalStep.mk 23499 110705 0) $
    .split (unitState 5 69 23499 113973 0 .cone false (0)) (InternalStep.mk 20355 113947 0) $
    .split (unitState 5 68 20355 117091 0 .cone false (0)) (InternalStep.mk 17340 117063 0) $
    .split (unitState 5 67 17340 120078 0 .cone false (0)) (InternalStep.mk 14472 119963 0) $
    .split (unitState 5 66 14472 122831 0 .cone false (0)) (InternalStep.mk 11715 122757 0) $
    .split (unitState 5 65 11715 125514 0 .cone false (0)) (InternalStep.mk 9113 125294 0) $
    .split (unitState 5 64 9113 127896 0 .cone false (0)) (InternalStep.mk 6576 127871 0) $
    .split (unitState 5 63 6576 130408 0 .cone false (0)) (InternalStep.mk 4158 130352 0) $
    .split (unitState 5 62 4158 132770 0 .cone false (0)) (InternalStep.mk 1860 132666 0) $
    .terminal (unitState 5 61 1860 134964 0 .cone false (0)) (.paired 133548 0 1416)
  right :=
    .split (unitState 92 4 7179 132591 9 .tangent true (0)) (InternalStep.mk 3 27193 0) $
    .split (unitState 92 3 3 34369 9 .cone true (0)) (InternalStep.mk 0 1454 0) $
    .terminal (unitState 92 2 0 1457 0 .cone true (0)) .square

def root_93_145731 : RootRecord where
  key := ⟨5, 93, 145731⟩
  split := ⟨false, 138295, 7436, unitBlocks 263, (-218), 0⟩
  left :=
    .split (unitState 5 92 138295 6647 263 .enhanced false (-218)) (InternalStep.mk 131100 6608 0) $
    .split (unitState 5 91 131100 13803 263 .cone false (0)) (InternalStep.mk 124397 13489 0) $
    .split (unitState 5 90 124397 20192 0 .cone false (0)) (InternalStep.mk 117648 20140 0) $
    .split (unitState 5 89 117648 26889 0 .cone false (0)) (InternalStep.mk 111161 26651 0) $
    .split (unitState 5 88 111161 33138 0 .cone false (0)) (InternalStep.mk 104830 33115 0) $
    .split (unitState 5 87 104830 39446 0 .cone false (0)) (InternalStep.mk 98745 39264 0) $
    .split (unitState 5 86 98745 45349 0 .cone false (0)) (InternalStep.mk 92837 45263 0) $
    .split (unitState 5 85 92837 51171 0 .cone false (0)) (InternalStep.mk 87142 51021 0) $
    .split (unitState 5 84 87142 56716 0 .cone false (0)) (InternalStep.mk 81606 56698 0) $
    .split (unitState 5 83 81606 62234 0 .cone false (0)) (InternalStep.mk 76277 62141 0) $
    .split (unitState 5 82 76277 67470 0 .cone false (0)) (InternalStep.mk 71135 67364 0) $
    .split (unitState 5 81 71135 72506 0 .cone false (0)) (InternalStep.mk 66177 72382 0) $
    .split (unitState 5 80 66177 77340 0 .cone false (0)) (InternalStep.mk 61376 77288 0) $
    .split (unitState 5 79 61376 82089 0 .cone false (0)) (InternalStep.mk 56801 81820 0) $
    .split (unitState 5 78 56801 86395 0 .cone false (0)) (InternalStep.mk 52338 86343 0) $
    .split (unitState 5 77 52338 90806 0 .cone false (0)) (InternalStep.mk 48048 90714 0) $
    .split (unitState 5 76 48048 95004 0 .cone false (0)) (InternalStep.mk 43909 94943 0) $
    .split (unitState 5 75 43909 99082 0 .cone false (0)) (InternalStep.mk 39915 99060 0) $
    .split (unitState 5 74 39915 103054 0 .cone false (0)) (InternalStep.mk 36075 103020 0) $
    .split (unitState 5 73 36075 106860 0 .cone false (0)) (InternalStep.mk 32412 106708 0) $
    .split (unitState 5 72 32412 110371 0 .cone false (0)) (InternalStep.mk 28854 110370 0) $
    .split (unitState 5 71 28854 113928 0 .cone false (0)) (InternalStep.mk 25489 113716 0) $
    .split (unitState 5 70 25489 117081 0 .cone false (0)) (InternalStep.mk 22239 116951 0) $
    .split (unitState 5 69 22239 120201 0 .cone false (0)) (InternalStep.mk 19113 120103 0) $
    .split (unitState 5 68 19113 123229 0 .cone false (0)) (InternalStep.mk 16099 123196 0) $
    .split (unitState 5 67 16099 126210 0 .cone false (0)) (InternalStep.mk 13266 125956 0) $
    .split (unitState 5 66 13266 128789 0 .cone false (0)) (InternalStep.mk 10494 128773 0) $
    .split (unitState 5 65 10494 131545 0 .cone false (0)) (InternalStep.mk 7878 131379 0) $
    .split (unitState 5 64 7878 133995 0 .cone false (0)) (InternalStep.mk 5344 133957 0) $
    .split (unitState 5 63 5344 136491 0 .cone false (0)) (InternalStep.mk 2961 136296 0) $
    .split (unitState 5 62 2961 138679 0 .cone false (0)) (InternalStep.mk 651 138621 0) $
    .terminal (unitState 5 61 651 140931 0 .cone false (0)) (.paired 134757 0 6174)
  right :=
    .split (unitState 93 4 6647 138295 263 .tangent true (0)) (InternalStep.mk 1 28215 0) $
    .split (unitState 93 3 1 34861 263 .cone true (0)) (InternalStep.mk 1 1426 0) $
    .terminal (unitState 93 2 1 1426 0 .cone true (0)) .square

def root_93_145732 : RootRecord where
  key := ⟨5, 93, 145732⟩
  split := ⟨false, 138296, 7436, unitBlocks 268, (248), 0⟩
  left :=
    .split (unitState 5 92 138296 6632 268 .enhanced false (248)) (InternalStep.mk 131100 6592 0) $
    .split (unitState 5 91 131100 13788 268 .cone false (0)) (InternalStep.mk 124397 13489 0) $
    .split (unitState 5 90 124397 20192 0 .cone false (0)) (InternalStep.mk 117648 20140 0) $
    .split (unitState 5 89 117648 26889 0 .cone false (0)) (InternalStep.mk 111161 26651 0) $
    .split (unitState 5 88 111161 33138 0 .cone false (0)) (InternalStep.mk 104830 33115 0) $
    .split (unitState 5 87 104830 39446 0 .cone false (0)) (InternalStep.mk 98745 39264 0) $
    .split (unitState 5 86 98745 45349 0 .cone false (0)) (InternalStep.mk 92837 45263 0) $
    .split (unitState 5 85 92837 51171 0 .cone false (0)) (InternalStep.mk 87142 51021 0) $
    .split (unitState 5 84 87142 56716 0 .cone false (0)) (InternalStep.mk 81606 56698 0) $
    .split (unitState 5 83 81606 62234 0 .cone false (0)) (InternalStep.mk 76277 62141 0) $
    .split (unitState 5 82 76277 67470 0 .cone false (0)) (InternalStep.mk 71135 67364 0) $
    .split (unitState 5 81 71135 72506 0 .cone false (0)) (InternalStep.mk 66177 72382 0) $
    .split (unitState 5 80 66177 77340 0 .cone false (0)) (InternalStep.mk 61376 77288 0) $
    .split (unitState 5 79 61376 82089 0 .cone false (0)) (InternalStep.mk 56801 81820 0) $
    .split (unitState 5 78 56801 86395 0 .cone false (0)) (InternalStep.mk 52338 86343 0) $
    .split (unitState 5 77 52338 90806 0 .cone false (0)) (InternalStep.mk 48048 90714 0) $
    .split (unitState 5 76 48048 95004 0 .cone false (0)) (InternalStep.mk 43909 94943 0) $
    .split (unitState 5 75 43909 99082 0 .cone false (0)) (InternalStep.mk 39915 99060 0) $
    .split (unitState 5 74 39915 103054 0 .cone false (0)) (InternalStep.mk 36075 103020 0) $
    .split (unitState 5 73 36075 106860 0 .cone false (0)) (InternalStep.mk 32412 106708 0) $
    .split (unitState 5 72 32412 110371 0 .cone false (0)) (InternalStep.mk 28854 110370 0) $
    .split (unitState 5 71 28854 113928 0 .cone false (0)) (InternalStep.mk 25489 113716 0) $
    .split (unitState 5 70 25489 117081 0 .cone false (0)) (InternalStep.mk 22239 116951 0) $
    .split (unitState 5 69 22239 120201 0 .cone false (0)) (InternalStep.mk 19113 120103 0) $
    .split (unitState 5 68 19113 123229 0 .cone false (0)) (InternalStep.mk 16099 123196 0) $
    .split (unitState 5 67 16099 126210 0 .cone false (0)) (InternalStep.mk 13266 125956 0) $
    .split (unitState 5 66 13266 128789 0 .cone false (0)) (InternalStep.mk 10494 128773 0) $
    .split (unitState 5 65 10494 131545 0 .cone false (0)) (InternalStep.mk 7878 131379 0) $
    .split (unitState 5 64 7878 133995 0 .cone false (0)) (InternalStep.mk 5344 133957 0) $
    .split (unitState 5 63 5344 136491 0 .cone false (0)) (InternalStep.mk 2961 136296 0) $
    .split (unitState 5 62 2961 138679 0 .cone false (0)) (InternalStep.mk 651 138621 0) $
    .terminal (unitState 5 61 651 140931 0 .cone false (0)) (.paired 134757 0 6174)
  right :=
    .split (unitState 93 4 6632 138296 268 .tangent true (0)) (InternalStep.mk 1 28215 0) $
    .split (unitState 93 3 1 34846 268 .cone true (0)) (InternalStep.mk 1 1426 0) $
    .terminal (unitState 93 2 1 1426 0 .cone true (0)) .square

def root_94_151853 : RootRecord where
  key := ⟨5, 94, 151853⟩
  split := ⟨false, 144183, 7670, unitBlocks 225, (-381), 0⟩
  left :=
    .split (unitState 5 93 144183 6995 225 .enhanced false (-381)) (InternalStep.mk 136803 6782 0) $
    .split (unitState 5 92 136803 14162 225 .cone false (0)) (InternalStep.mk 129789 14076 0) $
    .split (unitState 5 91 129789 21090 0 .cone false (0)) (InternalStep.mk 122850 20920 0) $
    .split (unitState 5 90 122850 27859 0 .cone false (0)) (InternalStep.mk 116118 27739 0) $
    .split (unitState 5 89 116118 34471 0 .cone false (0)) (InternalStep.mk 109648 34165 0) $
    .split (unitState 5 88 109648 40635 0 .cone false (0)) (InternalStep.mk 103312 40631 0) $
    .split (unitState 5 87 103312 46967 0 .cone false (0)) (InternalStep.mk 97266 46630 0) $
    .split (unitState 5 86 97266 52676 0 .cone false (0)) (InternalStep.mk 91375 52522 0) $
    .split (unitState 5 85 91375 58413 0 .cone false (0)) (InternalStep.mk 85697 58195 0) $
    .split (unitState 5 84 85697 63873 0 .cone false (0)) (InternalStep.mk 80157 63870 0) $
    .split (unitState 5 83 80157 69410 0 .cone false (0)) (InternalStep.mk 74866 69166 0) $
    .split (unitState 5 82 74866 74457 0 .cone false (0)) (InternalStep.mk 69700 74445 0) $
    .split (unitState 5 81 69700 79611 0 .cone false (0)) (InternalStep.mk 64719 79577 0) $
    .split (unitState 5 80 64719 84558 0 .cone false (0)) (InternalStep.mk 59916 84513 0) $
    .split (unitState 5 79 59916 89316 0 .cone false (0)) (InternalStep.mk 55300 89208 0) $
    .split (unitState 5 78 55300 93824 0 .cone false (0)) (InternalStep.mk 50856 93696 0) $
    .split (unitState 5 77 50856 98140 0 .cone false (0)) (InternalStep.mk 46585 97972 0) $
    .split (unitState 5 76 46585 102243 0 .cone false (0)) (InternalStep.mk 42446 102181 0) $
    .split (unitState 5 75 42446 106320 0 .cone false (0)) (InternalStep.mk 38490 106147 0) $
    .split (unitState 5 74 38490 110103 0 .cone false (0)) (InternalStep.mk 34669 109993 0) $
    .split (unitState 5 73 34669 113814 0 .cone false (0)) (InternalStep.mk 31025 113586 0) $
    .split (unitState 5 72 31025 117230 0 .cone false (0)) (InternalStep.mk 27468 117224 0) $
    .split (unitState 5 71 27468 120781 0 .cone false (0)) (InternalStep.mk 24069 120702 0) $
    .split (unitState 5 70 24069 124101 0 .cone false (0)) (InternalStep.mk 20804 124029 0) $
    .split (unitState 5 69 20804 127294 0 .cone false (0)) (InternalStep.mk 17664 127250 0) $
    .split (unitState 5 68 17664 130390 0 .cone false (0)) (InternalStep.mk 14654 130340 0) $
    .split (unitState 5 67 14654 133350 0 .cone false (0)) (InternalStep.mk 11792 133209 0) $
    .split (unitState 5 66 11792 136071 0 .cone false (0)) (InternalStep.mk 9042 135967 0) $
    .split (unitState 5 65 9042 138717 0 .cone false (0)) (InternalStep.mk 6448 138463 0) $
    .split (unitState 5 64 6448 141057 0 .cone false (0)) (InternalStep.mk 3904 141057 0) $
    .split (unitState 5 63 3904 143601 0 .cone false (0)) (InternalStep.mk 1512 143440 0) $
    .terminal (unitState 5 62 1512 145832 0 .cone false (0)) (.paired 142632 0 3200)
  right :=
    .split (unitState 94 4 6995 144183 225 .tangent true (0)) (InternalStep.mk 0 29190 0) $
    .split (unitState 94 3 0 36185 225 .cone true (0)) (InternalStep.mk 0 1520 0) $
    .terminal (unitState 94 2 0 1520 0 .cone true (0)) .square

def root_94_151854 : RootRecord where
  key := ⟨5, 94, 151854⟩
  split := ⟨false, 144184, 7670, unitBlocks 230, (90), 0⟩
  left :=
    .split (unitState 5 93 144184 6980 230 .enhanced false (90)) (InternalStep.mk 136803 6766 0) $
    .split (unitState 5 92 136803 14147 230 .cone false (0)) (InternalStep.mk 129789 14076 0) $
    .split (unitState 5 91 129789 21090 0 .cone false (0)) (InternalStep.mk 122850 20920 0) $
    .split (unitState 5 90 122850 27859 0 .cone false (0)) (InternalStep.mk 116118 27739 0) $
    .split (unitState 5 89 116118 34471 0 .cone false (0)) (InternalStep.mk 109648 34165 0) $
    .split (unitState 5 88 109648 40635 0 .cone false (0)) (InternalStep.mk 103312 40631 0) $
    .split (unitState 5 87 103312 46967 0 .cone false (0)) (InternalStep.mk 97266 46630 0) $
    .split (unitState 5 86 97266 52676 0 .cone false (0)) (InternalStep.mk 91375 52522 0) $
    .split (unitState 5 85 91375 58413 0 .cone false (0)) (InternalStep.mk 85697 58195 0) $
    .split (unitState 5 84 85697 63873 0 .cone false (0)) (InternalStep.mk 80157 63870 0) $
    .split (unitState 5 83 80157 69410 0 .cone false (0)) (InternalStep.mk 74866 69166 0) $
    .split (unitState 5 82 74866 74457 0 .cone false (0)) (InternalStep.mk 69700 74445 0) $
    .split (unitState 5 81 69700 79611 0 .cone false (0)) (InternalStep.mk 64719 79577 0) $
    .split (unitState 5 80 64719 84558 0 .cone false (0)) (InternalStep.mk 59916 84513 0) $
    .split (unitState 5 79 59916 89316 0 .cone false (0)) (InternalStep.mk 55300 89208 0) $
    .split (unitState 5 78 55300 93824 0 .cone false (0)) (InternalStep.mk 50856 93696 0) $
    .split (unitState 5 77 50856 98140 0 .cone false (0)) (InternalStep.mk 46585 97972 0) $
    .split (unitState 5 76 46585 102243 0 .cone false (0)) (InternalStep.mk 42446 102181 0) $
    .split (unitState 5 75 42446 106320 0 .cone false (0)) (InternalStep.mk 38490 106147 0) $
    .split (unitState 5 74 38490 110103 0 .cone false (0)) (InternalStep.mk 34669 109993 0) $
    .split (unitState 5 73 34669 113814 0 .cone false (0)) (InternalStep.mk 31025 113586 0) $
    .split (unitState 5 72 31025 117230 0 .cone false (0)) (InternalStep.mk 27468 117224 0) $
    .split (unitState 5 71 27468 120781 0 .cone false (0)) (InternalStep.mk 24069 120702 0) $
    .split (unitState 5 70 24069 124101 0 .cone false (0)) (InternalStep.mk 20804 124029 0) $
    .split (unitState 5 69 20804 127294 0 .cone false (0)) (InternalStep.mk 17664 127250 0) $
    .split (unitState 5 68 17664 130390 0 .cone false (0)) (InternalStep.mk 14654 130340 0) $
    .split (unitState 5 67 14654 133350 0 .cone false (0)) (InternalStep.mk 11792 133209 0) $
    .split (unitState 5 66 11792 136071 0 .cone false (0)) (InternalStep.mk 9042 135967 0) $
    .split (unitState 5 65 9042 138717 0 .cone false (0)) (InternalStep.mk 6448 138463 0) $
    .split (unitState 5 64 6448 141057 0 .cone false (0)) (InternalStep.mk 3904 141057 0) $
    .split (unitState 5 63 3904 143601 0 .cone false (0)) (InternalStep.mk 1512 143440 0) $
    .terminal (unitState 5 62 1512 145832 0 .cone false (0)) (.paired 142632 0 3200)
  right :=
    .split (unitState 94 4 6980 144184 230 .tangent true (0)) (InternalStep.mk 0 29190 0) $
    .split (unitState 94 3 0 36170 230 .cone true (0)) (InternalStep.mk 0 1520 0) $
    .terminal (unitState 94 2 0 1520 0 .cone true (0)) .square

def root_95_158167 : RootRecord where
  key := ⟨5, 95, 158167⟩
  split := ⟨false, 150258, 7909, unitBlocks 243, (-28), 0⟩
  left :=
    .split (unitState 5 94 150258 7180 243 .enhanced false (-28)) (InternalStep.mk 142598 7145 0) $
    .split (unitState 5 93 142598 14805 243 .cone false (0)) (InternalStep.mk 135408 14562 0) $
    .split (unitState 5 92 135408 21752 0 .cone false (0)) (InternalStep.mk 128202 21750 0) $
    .split (unitState 5 91 128202 28956 0 .cone false (0)) (InternalStep.mk 121303 28627 0) $
    .split (unitState 5 90 121303 35526 0 .cone false (0)) (InternalStep.mk 114543 35516 0) $
    .split (unitState 5 89 114543 42276 0 .cone false (0)) (InternalStep.mk 108046 42076 0) $
    .split (unitState 5 88 108046 48573 0 .cone false (0)) (InternalStep.mk 101728 48497 0) $
    .split (unitState 5 87 101728 54815 0 .cone false (0)) (InternalStep.mk 95613 54750 0) $
    .split (unitState 5 86 95613 60865 0 .cone false (0)) (InternalStep.mk 89698 60805 0) $
    .split (unitState 5 85 89698 66720 0 .cone false (0)) (InternalStep.mk 83997 66592 0) $
    .split (unitState 5 84 83997 72293 0 .cone false (0)) (InternalStep.mk 78456 72293 0) $
    .split (unitState 5 83 78456 77834 0 .cone false (0)) (InternalStep.mk 73123 77755 0) $
    .split (unitState 5 82 73123 83088 0 .cone false (0)) (InternalStep.mk 67978 82992 0) $
    .split (unitState 5 81 67978 88137 0 .cone false (0)) (InternalStep.mk 63018 88019 0) $
    .split (unitState 5 80 63018 92979 0 .cone false (0)) (InternalStep.mk 58216 92929 0) $
    .split (unitState 5 79 58216 97731 0 .cone false (0)) (InternalStep.mk 53641 97460 0) $
    .split (unitState 5 78 53641 102035 0 .cone false (0)) (InternalStep.mk 49179 101977 0) $
    .split (unitState 5 77 49179 106439 0 .cone false (0)) (InternalStep.mk 44891 106337 0) $
    .split (unitState 5 76 44891 110625 0 .cone false (0)) (InternalStep.mk 40736 110625 0) $
    .split (unitState 5 75 40736 114780 0 .cone false (0)) (InternalStep.mk 36765 114665 0) $
    .split (unitState 5 74 36765 118636 0 .cone false (0)) (InternalStep.mk 32930 118580 0) $
    .split (unitState 5 73 32930 122415 0 .cone false (0)) (InternalStep.mk 29273 122237 0) $
    .split (unitState 5 72 29273 125894 0 .cone false (0)) (InternalStep.mk 25722 125863 0) $
    .split (unitState 5 71 25722 129414 0 .cone false (0)) (InternalStep.mk 22365 129168 0) $
    .split (unitState 5 70 22365 132525 0 .cone false (0)) (InternalStep.mk 19089 132495 0) $
    .split (unitState 5 69 19089 135771 0 .cone false (0)) (InternalStep.mk 15939 135765 0) $
    .split (unitState 5 68 15939 138915 0 .cone false (0)) (InternalStep.mk 12920 138899 0) $
    .split (unitState 5 67 12920 141918 0 .cone false (0)) (InternalStep.mk 10050 141807 0) $
    .split (unitState 5 66 10050 144677 0 .cone false (0)) (InternalStep.mk 7293 144599 0) $
    .split (unitState 5 65 7293 147356 0 .cone false (0)) (InternalStep.mk 4693 147124 0) $
    .split (unitState 5 64 4693 149724 0 .cone false (0)) (InternalStep.mk 2160 149679 0) $
    .terminal (unitState 5 63 2160 152212 0 .cone false (0)) (.paired 151136 0 1076)
  right :=
    .split (unitState 95 4 7180 150258 243 .tangent true (0)) (InternalStep.mk 0 30115 0) $
    .split (unitState 95 3 0 37295 243 .cone true (0)) (InternalStep.mk 0 1552 0) $
    .terminal (unitState 95 2 0 1552 0 .cone true (0)) .square

def records04 : List RootRecord := [root_91_134044, root_92_139796, root_92_139797, root_93_145731, root_93_145732, root_94_151853, root_94_151854, root_95_158167]

set_option maxHeartbeats 6000000 in
private theorem records04_checked_impl : records04.all RootRecord.degreeFiveChecked = true := by decide +kernel

theorem records04_checked : records04.all RootRecord.degreeFiveChecked = true := records04_checked_impl

end
end BDD.GeneralDegree.DegreeFive.Bridge
