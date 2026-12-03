module

public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Support

import all Mathlib.Data.List.Sort

namespace BDD.GeneralDegree.DegreeFive.Bridge

@[expose] public section
open UnitTransfer

set_option maxRecDepth 8192

def root_167_1415084 : RootRecord where
  key := ⟨5, 167, 1415084⟩
  split := ⟨false, 1373947, 41137, unitBlocks 578, (760), 0⟩
  left :=
    .split (unitState 5 166 1373947 39403 578 .enhanced false (760)) (InternalStep.mk 1333561 39283 0) $
    .split (unitState 5 165 1333561 79669 578 .cone false (0)) (InternalStep.mk 1294293 79669 0) $
    .split (unitState 5 164 1294293 118937 0 .cone false (0)) (InternalStep.mk 1255297 118918 0) $
    .split (unitState 5 163 1255297 157914 0 .cone false (0)) (InternalStep.mk 1217121 157398 0) $
    .split (unitState 5 162 1217121 195574 0 .cone false (0)) (InternalStep.mk 1179522 195494 0) $
    .split (unitState 5 161 1179522 233093 0 .cone false (0)) (InternalStep.mk 1142617 232951 0) $
    .split (unitState 5 160 1142617 269856 0 .cone false (0)) (InternalStep.mk 1106352 269834 0) $
    .split (unitState 5 159 1106352 306099 0 .cone false (0)) (InternalStep.mk 1070865 305616 0) $
    .split (unitState 5 158 1070865 341103 0 .cone false (0)) (InternalStep.mk 1035927 341037 0) $
    .split (unitState 5 157 1035927 375975 0 .cone false (0)) (InternalStep.mk 1001660 375809 0) $
    .split (unitState 5 156 1001660 410076 0 .cone false (0)) (InternalStep.mk 968019 409957 0) $
    .split (unitState 5 155 968019 443598 0 .cone false (0)) (InternalStep.mk 934991 443546 0) $
    .split (unitState 5 154 934991 476574 0 .cone false (0)) (InternalStep.mk 902594 476486 0) $
    .split (unitState 5 153 902594 508883 0 .cone false (0)) (InternalStep.mk 870876 508537 0) $
    .split (unitState 5 152 870876 540255 0 .cone false (0)) (InternalStep.mk 839686 540220 0) $
    .split (unitState 5 151 839686 571410 0 .cone false (0)) (InternalStep.mk 809209 570920 0) $
    .split (unitState 5 150 809209 601397 0 .cone false (0)) (InternalStep.mk 779205 601375 0) $
    .split (unitState 5 149 779205 631379 0 .cone false (0)) (InternalStep.mk 749917 630829 0) $
    .split (unitState 5 148 749917 660117 0 .cone false (0)) (InternalStep.mk 721093 660010 0) $
    .split (unitState 5 147 721093 688834 0 .cone false (0)) (InternalStep.mk 692811 688830 0) $
    .split (unitState 5 146 692811 717112 0 .cone false (0)) (InternalStep.mk 665103 717054 0) $
    .split (unitState 5 145 665103 744762 0 .cone false (0)) (InternalStep.mk 638029 744382 0) $
    .split (unitState 5 144 638029 771456 0 .cone false (0)) (InternalStep.mk 611424 771380 0) $
    .split (unitState 5 143 611424 797985 0 .cone false (0)) (InternalStep.mk 585442 797572 0) $
    .split (unitState 5 142 585442 823554 0 .cone false (0)) (InternalStep.mk 559906 823478 0) $
    .split (unitState 5 141 559906 849014 0 .cone false (0)) (InternalStep.mk 534954 848698 0) $
    .split (unitState 5 140 534954 873650 0 .cone false (0)) (InternalStep.mk 510468 873534 0) $
    .split (unitState 5 139 510468 898020 0 .cone false (0)) (InternalStep.mk 486500 897869 0) $
    .split (unitState 5 138 486500 921837 0 .cone false (0)) (InternalStep.mk 463059 921587 0) $
    .split (unitState 5 137 463059 945028 0 .cone false (0)) (InternalStep.mk 440181 944508 0) $
    .split (unitState 5 136 440181 967386 0 .cone false (0)) (InternalStep.mk 417690 967267 0) $
    .split (unitState 5 135 417690 989758 0 .cone false (0)) (InternalStep.mk 395712 989512 0) $
    .split (unitState 5 134 395712 1011490 0 .cone false (0)) (InternalStep.mk 374195 1011296 0) $
    .split (unitState 5 133 374195 1032813 0 .cone false (0)) (InternalStep.mk 353115 1032739 0) $
    .split (unitState 5 132 353115 1053819 0 .cone false (0)) (InternalStep.mk 332508 1053695 0) $
    .split (unitState 5 131 332508 1074302 0 .cone false (0)) (InternalStep.mk 312435 1073859 0) $
    .split (unitState 5 130 312435 1093932 0 .cone false (0)) (InternalStep.mk 292721 1093838 0) $
    .split (unitState 5 129 292721 1113552 0 .cone false (0)) (InternalStep.mk 273480 1113328 0) $
    .split (unitState 5 128 273480 1132569 0 .cone false (0)) (InternalStep.mk 254624 1132538 0) $
    .split (unitState 5 127 254624 1151394 0 .cone false (0)) (InternalStep.mk 236220 1151264 0) $
    .split (unitState 5 126 236220 1169668 0 .cone false (0)) (InternalStep.mk 218232 1169556 0) $
    .split (unitState 5 125 218232 1187544 0 .cone false (0)) (InternalStep.mk 200650 1187464 0) $
    .split (unitState 5 124 200650 1205046 0 .cone false (0)) (InternalStep.mk 183458 1205036 0) $
    .split (unitState 5 123 183458 1222228 0 .cone false (0)) (InternalStep.mk 166665 1222227 0) $
    .split (unitState 5 122 166665 1239020 0 .cone false (0)) (InternalStep.mk 150304 1238872 0) $
    .split (unitState 5 121 150304 1255233 0 .cone false (0)) (InternalStep.mk 134310 1255171 0) $
    .split (unitState 5 120 134310 1271165 0 .cone false (0)) (InternalStep.mk 118704 1271081 0) $
    .split (unitState 5 119 118704 1286687 0 .cone false (0)) (InternalStep.mk 103530 1286382 0) $
    .split (unitState 5 118 103530 1301556 0 .cone false (0)) (InternalStep.mk 88677 1301446 0) $
    .split (unitState 5 117 88677 1316299 0 .cone false (0)) (InternalStep.mk 74178 1316229 0) $
    .split (unitState 5 116 74178 1330728 0 .cone false (0)) (InternalStep.mk 60030 1330686 0) $
    .split (unitState 5 115 60030 1344834 0 .cone false (0)) (InternalStep.mk 46253 1344717 0) $
    .split (unitState 5 114 46253 1358494 0 .cone false (0)) (InternalStep.mk 32832 1358338 0) $
    .split (unitState 5 113 32832 1371759 0 .cone false (0)) (InternalStep.mk 19775 1371509 0) $
    .split (unitState 5 112 19775 1384566 0 .cone false (0)) (InternalStep.mk 7000 1384524 0) $
    .terminal (unitState 5 111 7000 1397299 0 .cone false (0)) (.paired 1375668 0 21631)
  right :=
    .split (unitState 167 4 39403 1373947 578 .tangent true (0)) (InternalStep.mk 0 159973 0) $
    .split (unitState 167 3 0 199376 578 .cone true (0)) (InternalStep.mk 0 4732 0) $
    .terminal (unitState 167 2 0 4732 0 .cone true (0)) .square

def root_168_1448535 : RootRecord where
  key := ⟨5, 168, 1448535⟩
  split := ⟨false, 1406669, 41866, unitBlocks 548, (-144), 0⟩
  left :=
    .split (unitState 5 167 1406669 40222 548 .enhanced false (-144)) (InternalStep.mk 1365559 40121 0) $
    .split (unitState 5 166 1365559 81231 548 .cone false (0)) (InternalStep.mk 1325593 81085 0) $
    .split (unitState 5 165 1325593 121051 0 .cone false (0)) (InternalStep.mk 1286043 120437 0) $
    .split (unitState 5 164 1286043 159987 0 .cone false (0)) (InternalStep.mk 1247056 159931 0) $
    .split (unitState 5 163 1247056 198918 0 .cone false (0)) (InternalStep.mk 1208808 198687 0) $
    .split (unitState 5 162 1208808 236935 0 .cone false (0)) (InternalStep.mk 1171260 236651 0) $
    .split (unitState 5 161 1171260 274199 0 .cone false (0)) (InternalStep.mk 1134406 273853 0) $
    .split (unitState 5 160 1134406 310707 0 .cone false (0)) (InternalStep.mk 1098152 310640 0) $
    .split (unitState 5 159 1098152 346894 0 .cone false (0)) (InternalStep.mk 1062597 346680 0) $
    .split (unitState 5 158 1062597 382235 0 .cone false (0)) (InternalStep.mk 1027711 381961 0) $
    .split (unitState 5 157 1027711 416847 0 .cone false (0)) (InternalStep.mk 993496 416473 0) $
    .split (unitState 5 156 993496 450688 0 .cone false (0)) (InternalStep.mk 959829 450671 0) $
    .split (unitState 5 155 959829 484338 0 .cone false (0)) (InternalStep.mk 926931 483768 0) $
    .split (unitState 5 154 926931 516666 0 .cone false (0)) (InternalStep.mk 894586 516370 0) $
    .split (unitState 5 153 894586 548715 0 .cone false (0)) (InternalStep.mk 862920 548161 0) $
    .split (unitState 5 152 862920 579827 0 .cone false (0)) (InternalStep.mk 831744 579735 0) $
    .split (unitState 5 151 831744 610911 0 .cone false (0)) (InternalStep.mk 801206 610662 0) $
    .split (unitState 5 150 801206 641200 0 .cone false (0)) (InternalStep.mk 771255 640966 0) $
    .split (unitState 5 149 771255 670917 0 .cone false (0)) (InternalStep.mk 741871 670747 0) $
    .split (unitState 5 148 741871 700131 0 .cone false (0)) (InternalStep.mk 713027 700102 0) $
    .split (unitState 5 147 713027 728946 0 .cone false (0)) (InternalStep.mk 684873 728432 0) $
    .split (unitState 5 146 684873 756586 0 .cone false (0)) (InternalStep.mk 657219 756312 0) $
    .split (unitState 5 145 657219 783966 0 .cone false (0)) (InternalStep.mk 630054 783946 0) $
    .split (unitState 5 144 630054 811111 0 .cone false (0)) (InternalStep.mk 603432 811101 0) $
    .split (unitState 5 143 603432 837723 0 .cone false (0)) (InternalStep.mk 577434 837372 0) $
    .split (unitState 5 142 577434 863370 0 .cone false (0)) (InternalStep.mk 551883 863352 0) $
    .split (unitState 5 141 551883 888903 0 .cone false (0)) (InternalStep.mk 526917 888641 0) $
    .split (unitState 5 140 526917 913607 0 .cone false (0)) (InternalStep.mk 502418 913541 0) $
    .split (unitState 5 139 502418 938040 0 .cone false (0)) (InternalStep.mk 478438 937935 0) $
    .split (unitState 5 138 478438 961915 0 .cone false (0)) (InternalStep.mk 454986 961707 0) $
    .split (unitState 5 137 454986 985159 0 .cone false (0)) (InternalStep.mk 432098 984677 0) $
    .split (unitState 5 136 432098 1007565 0 .cone false (0)) (InternalStep.mk 409598 1007480 0) $
    .split (unitState 5 135 409598 1029980 0 .cone false (0)) (InternalStep.mk 387612 1029764 0) $
    .split (unitState 5 134 387612 1051750 0 .cone false (0)) (InternalStep.mk 366088 1051582 0) $
    .split (unitState 5 133 366088 1073106 0 .cone false (0)) (InternalStep.mk 345002 1073054 0) $
    .split (unitState 5 132 345002 1094140 0 .cone false (0)) (InternalStep.mk 324390 1094034 0) $
    .split (unitState 5 131 324390 1114646 0 .cone false (0)) (InternalStep.mk 304313 1114217 0) $
    .split (unitState 5 130 304313 1134294 0 .cone false (0)) (InternalStep.mk 284596 1134210 0) $
    .split (unitState 5 129 284596 1153927 0 .cone false (0)) (InternalStep.mk 265353 1153709 0) $
    .split (unitState 5 128 265353 1172952 0 .cone false (0)) (InternalStep.mk 246496 1172923 0) $
    .split (unitState 5 127 246496 1191780 0 .cone false (0)) (InternalStep.mk 228092 1191648 0) $
    .split (unitState 5 126 228092 1210052 0 .cone false (0)) (InternalStep.mk 210105 1209934 0) $
    .split (unitState 5 125 210105 1227921 0 .cone false (0)) (InternalStep.mk 192525 1227831 0) $
    .split (unitState 5 124 192525 1245411 0 .cone false (0)) (InternalStep.mk 175336 1245387 0) $
    .split (unitState 5 123 175336 1262576 0 .cone false (0)) (InternalStep.mk 158547 1262557 0) $
    .split (unitState 5 122 158547 1279346 0 .cone false (0)) (InternalStep.mk 142191 1279176 0) $
    .split (unitState 5 121 142191 1295532 0 .cone false (0)) (InternalStep.mk 126203 1295444 0) $
    .split (unitState 5 120 126203 1311432 0 .cone false (0)) (InternalStep.mk 110604 1311318 0) $
    .split (unitState 5 119 110604 1326917 0 .cone false (0)) (InternalStep.mk 95438 1326578 0) $
    .split (unitState 5 118 95438 1341744 0 .cone false (0)) (InternalStep.mk 80594 1341596 0) $
    .split (unitState 5 117 80594 1356440 0 .cone false (0)) (InternalStep.mk 66105 1356328 0) $
    .split (unitState 5 116 66105 1370817 0 .cone false (0)) (InternalStep.mk 51968 1370729 0) $
    .split (unitState 5 115 51968 1384866 0 .cone false (0)) (InternalStep.mk 38203 1384699 0) $
    .split (unitState 5 114 38203 1398464 0 .cone false (0)) (InternalStep.mk 24795 1398254 0) $
    .split (unitState 5 113 24795 1411662 0 .cone false (0)) (InternalStep.mk 11752 1411354 0) $
    .terminal (unitState 5 112 11752 1424397 0 .cone false (0)) (.paired 1420297 0 4100)
  right :=
    .split (unitState 168 4 40222 1406669 548 .tangent true (0)) (InternalStep.mk 1 162710 0) $
    .split (unitState 168 3 1 202931 548 .cone true (0)) (InternalStep.mk 1 4676 0) $
    .terminal (unitState 168 2 1 4676 0 .cone true (0)) .square

def root_168_1448536 : RootRecord where
  key := ⟨5, 168, 1448536⟩
  split := ⟨false, 1406670, 41866, unitBlocks 553, (697), 0⟩
  left :=
    .split (unitState 5 167 1406670 40207 553 .enhanced false (697)) (InternalStep.mk 1365559 40105 0) $
    .split (unitState 5 166 1365559 81216 553 .cone false (0)) (InternalStep.mk 1325593 81085 0) $
    .split (unitState 5 165 1325593 121051 0 .cone false (0)) (InternalStep.mk 1286043 120437 0) $
    .split (unitState 5 164 1286043 159987 0 .cone false (0)) (InternalStep.mk 1247056 159931 0) $
    .split (unitState 5 163 1247056 198918 0 .cone false (0)) (InternalStep.mk 1208808 198687 0) $
    .split (unitState 5 162 1208808 236935 0 .cone false (0)) (InternalStep.mk 1171260 236651 0) $
    .split (unitState 5 161 1171260 274199 0 .cone false (0)) (InternalStep.mk 1134406 273853 0) $
    .split (unitState 5 160 1134406 310707 0 .cone false (0)) (InternalStep.mk 1098152 310640 0) $
    .split (unitState 5 159 1098152 346894 0 .cone false (0)) (InternalStep.mk 1062597 346680 0) $
    .split (unitState 5 158 1062597 382235 0 .cone false (0)) (InternalStep.mk 1027711 381961 0) $
    .split (unitState 5 157 1027711 416847 0 .cone false (0)) (InternalStep.mk 993496 416473 0) $
    .split (unitState 5 156 993496 450688 0 .cone false (0)) (InternalStep.mk 959829 450671 0) $
    .split (unitState 5 155 959829 484338 0 .cone false (0)) (InternalStep.mk 926931 483768 0) $
    .split (unitState 5 154 926931 516666 0 .cone false (0)) (InternalStep.mk 894586 516370 0) $
    .split (unitState 5 153 894586 548715 0 .cone false (0)) (InternalStep.mk 862920 548161 0) $
    .split (unitState 5 152 862920 579827 0 .cone false (0)) (InternalStep.mk 831744 579735 0) $
    .split (unitState 5 151 831744 610911 0 .cone false (0)) (InternalStep.mk 801206 610662 0) $
    .split (unitState 5 150 801206 641200 0 .cone false (0)) (InternalStep.mk 771255 640966 0) $
    .split (unitState 5 149 771255 670917 0 .cone false (0)) (InternalStep.mk 741871 670747 0) $
    .split (unitState 5 148 741871 700131 0 .cone false (0)) (InternalStep.mk 713027 700102 0) $
    .split (unitState 5 147 713027 728946 0 .cone false (0)) (InternalStep.mk 684873 728432 0) $
    .split (unitState 5 146 684873 756586 0 .cone false (0)) (InternalStep.mk 657219 756312 0) $
    .split (unitState 5 145 657219 783966 0 .cone false (0)) (InternalStep.mk 630054 783946 0) $
    .split (unitState 5 144 630054 811111 0 .cone false (0)) (InternalStep.mk 603432 811101 0) $
    .split (unitState 5 143 603432 837723 0 .cone false (0)) (InternalStep.mk 577434 837372 0) $
    .split (unitState 5 142 577434 863370 0 .cone false (0)) (InternalStep.mk 551883 863352 0) $
    .split (unitState 5 141 551883 888903 0 .cone false (0)) (InternalStep.mk 526917 888641 0) $
    .split (unitState 5 140 526917 913607 0 .cone false (0)) (InternalStep.mk 502418 913541 0) $
    .split (unitState 5 139 502418 938040 0 .cone false (0)) (InternalStep.mk 478438 937935 0) $
    .split (unitState 5 138 478438 961915 0 .cone false (0)) (InternalStep.mk 454986 961707 0) $
    .split (unitState 5 137 454986 985159 0 .cone false (0)) (InternalStep.mk 432098 984677 0) $
    .split (unitState 5 136 432098 1007565 0 .cone false (0)) (InternalStep.mk 409598 1007480 0) $
    .split (unitState 5 135 409598 1029980 0 .cone false (0)) (InternalStep.mk 387612 1029764 0) $
    .split (unitState 5 134 387612 1051750 0 .cone false (0)) (InternalStep.mk 366088 1051582 0) $
    .split (unitState 5 133 366088 1073106 0 .cone false (0)) (InternalStep.mk 345002 1073054 0) $
    .split (unitState 5 132 345002 1094140 0 .cone false (0)) (InternalStep.mk 324390 1094034 0) $
    .split (unitState 5 131 324390 1114646 0 .cone false (0)) (InternalStep.mk 304313 1114217 0) $
    .split (unitState 5 130 304313 1134294 0 .cone false (0)) (InternalStep.mk 284596 1134210 0) $
    .split (unitState 5 129 284596 1153927 0 .cone false (0)) (InternalStep.mk 265353 1153709 0) $
    .split (unitState 5 128 265353 1172952 0 .cone false (0)) (InternalStep.mk 246496 1172923 0) $
    .split (unitState 5 127 246496 1191780 0 .cone false (0)) (InternalStep.mk 228092 1191648 0) $
    .split (unitState 5 126 228092 1210052 0 .cone false (0)) (InternalStep.mk 210105 1209934 0) $
    .split (unitState 5 125 210105 1227921 0 .cone false (0)) (InternalStep.mk 192525 1227831 0) $
    .split (unitState 5 124 192525 1245411 0 .cone false (0)) (InternalStep.mk 175336 1245387 0) $
    .split (unitState 5 123 175336 1262576 0 .cone false (0)) (InternalStep.mk 158547 1262557 0) $
    .split (unitState 5 122 158547 1279346 0 .cone false (0)) (InternalStep.mk 142191 1279176 0) $
    .split (unitState 5 121 142191 1295532 0 .cone false (0)) (InternalStep.mk 126203 1295444 0) $
    .split (unitState 5 120 126203 1311432 0 .cone false (0)) (InternalStep.mk 110604 1311318 0) $
    .split (unitState 5 119 110604 1326917 0 .cone false (0)) (InternalStep.mk 95438 1326578 0) $
    .split (unitState 5 118 95438 1341744 0 .cone false (0)) (InternalStep.mk 80594 1341596 0) $
    .split (unitState 5 117 80594 1356440 0 .cone false (0)) (InternalStep.mk 66105 1356328 0) $
    .split (unitState 5 116 66105 1370817 0 .cone false (0)) (InternalStep.mk 51968 1370729 0) $
    .split (unitState 5 115 51968 1384866 0 .cone false (0)) (InternalStep.mk 38203 1384699 0) $
    .split (unitState 5 114 38203 1398464 0 .cone false (0)) (InternalStep.mk 24795 1398254 0) $
    .split (unitState 5 113 24795 1411662 0 .cone false (0)) (InternalStep.mk 11752 1411354 0) $
    .terminal (unitState 5 112 11752 1424397 0 .cone false (0)) (.paired 1420297 0 4100)
  right :=
    .split (unitState 168 4 40207 1406670 553 .tangent true (0)) (InternalStep.mk 1 162710 0) $
    .split (unitState 168 3 1 202916 553 .cone true (0)) (InternalStep.mk 1 4676 0) $
    .terminal (unitState 168 2 1 4676 0 .cone true (0)) .square

def root_169_1482576 : RootRecord where
  key := ⟨5, 169, 1482576⟩
  split := ⟨false, 1439973, 42603, unitBlocks 141, (-738), 0⟩
  left :=
    .split (unitState 5 168 1439973 42180 141 .enhanced false (-738)) (InternalStep.mk 1398138 42064 0) $
    .split (unitState 5 167 1398138 83899 141 .cone false (0)) (InternalStep.mk 1357209 83496 0) $
    .split (unitState 5 166 1357209 124425 0 .cone false (0)) (InternalStep.mk 1316795 124415 0) $
    .split (unitState 5 165 1316795 164829 0 .cone false (0)) (InternalStep.mk 1277133 164659 0) $
    .split (unitState 5 164 1277133 204321 0 .cone false (0)) (InternalStep.mk 1238159 204212 0) $
    .split (unitState 5 163 1238159 243186 0 .cone false (0)) (InternalStep.mk 1200006 242576 0) $
    .split (unitState 5 162 1200006 280729 0 .cone false (0)) (InternalStep.mk 1162431 280551 0) $
    .split (unitState 5 161 1162431 318126 0 .cone false (0)) (InternalStep.mk 1125551 317882 0) $
    .split (unitState 5 160 1125551 354762 0 .cone false (0)) (InternalStep.mk 1089312 354634 0) $
    .split (unitState 5 159 1089312 390873 0 .cone false (0)) (InternalStep.mk 1053852 390280 0) $
    .split (unitState 5 158 1053852 425740 0 .cone false (0)) (InternalStep.mk 1018942 425560 0) $
    .split (unitState 5 157 1018942 460470 0 .cone false (0)) (InternalStep.mk 984704 460186 0) $
    .split (unitState 5 156 984704 494424 0 .cone false (0)) (InternalStep.mk 951054 494338 0) $
    .split (unitState 5 155 951054 527988 0 .cone false (0)) (InternalStep.mk 918096 527655 0) $
    .split (unitState 5 154 918096 560613 0 .cone false (0)) (InternalStep.mk 885731 560395 0) $
    .split (unitState 5 153 885731 592760 0 .cone false (0)) (InternalStep.mk 854046 592280 0) $
    .split (unitState 5 152 854046 623965 0 .cone false (0)) (InternalStep.mk 822852 623943 0) $
    .split (unitState 5 151 822852 655137 0 .cone false (0)) (InternalStep.mk 792297 654954 0) $
    .split (unitState 5 150 792297 685509 0 .cone false (0)) (InternalStep.mk 762330 685337 0) $
    .split (unitState 5 149 762330 715304 0 .cone false (0)) (InternalStep.mk 732931 715192 0) $
    .split (unitState 5 148 732931 744591 0 .cone false (0)) (InternalStep.mk 704110 744469 0) $
    .split (unitState 5 147 704110 773290 0 .cone false (0)) (InternalStep.mk 675906 772973 0) $
    .split (unitState 5 146 675906 801177 0 .cone false (0)) (InternalStep.mk 648240 800949 0) $
    .split (unitState 5 145 648240 828615 0 .cone false (0)) (InternalStep.mk 621209 828061 0) $
    .split (unitState 5 144 621209 855092 0 .cone false (0)) (InternalStep.mk 594612 854981 0) $
    .split (unitState 5 143 594612 881578 0 .cone false (0)) (InternalStep.mk 568568 881408 0) $
    .split (unitState 5 142 568568 907452 0 .cone false (0)) (InternalStep.mk 543079 907186 0) $
    .split (unitState 5 141 543079 932675 0 .cone false (0)) (InternalStep.mk 518175 932165 0) $
    .split (unitState 5 140 518175 957069 0 .cone false (0)) (InternalStep.mk 493668 957033 0) $
    .split (unitState 5 139 493668 981540 0 .cone false (0)) (InternalStep.mk 469681 981461 0) $
    .split (unitState 5 138 469681 1005448 0 .cone false (0)) (InternalStep.mk 446223 1005262 0) $
    .split (unitState 5 137 446223 1028720 0 .cone false (0)) (InternalStep.mk 423330 1028256 0) $
    .split (unitState 5 136 423330 1051149 0 .cone false (0)) (InternalStep.mk 400826 1051078 0) $
    .split (unitState 5 135 400826 1073582 0 .cone false (0)) (InternalStep.mk 378837 1073376 0) $
    .split (unitState 5 134 378837 1095365 0 .cone false (0)) (InternalStep.mk 357311 1095203 0) $
    .split (unitState 5 133 357311 1116729 0 .cone false (0)) (InternalStep.mk 336224 1116679 0) $
    .split (unitState 5 132 336224 1137766 0 .cone false (0)) (InternalStep.mk 315612 1137658 0) $
    .split (unitState 5 131 315612 1158270 0 .cone false (0)) (InternalStep.mk 295536 1157835 0) $
    .split (unitState 5 130 295536 1177911 0 .cone false (0)) (InternalStep.mk 275821 1177817 0) $
    .split (unitState 5 129 275821 1197532 0 .cone false (0)) (InternalStep.mk 256581 1197300 0) $
    .split (unitState 5 128 256581 1216540 0 .cone false (0)) (InternalStep.mk 237728 1216493 0) $
    .split (unitState 5 127 237728 1235346 0 .cone false (0)) (InternalStep.mk 219329 1235192 0) $
    .split (unitState 5 126 219329 1253591 0 .cone false (0)) (InternalStep.mk 201348 1253447 0) $
    .split (unitState 5 125 201348 1271428 0 .cone false (0)) (InternalStep.mk 183775 1271308 0) $
    .split (unitState 5 124 183775 1288881 0 .cone false (0)) (InternalStep.mk 166594 1288823 0) $
    .split (unitState 5 123 166594 1306004 0 .cone false (0)) (InternalStep.mk 149814 1305947 0) $
    .split (unitState 5 122 149814 1322727 0 .cone false (0)) (InternalStep.mk 133468 1322515 0) $
    .split (unitState 5 121 133468 1338861 0 .cone false (0)) (InternalStep.mk 117491 1338727 0) $
    .split (unitState 5 120 117491 1354704 0 .cone false (0)) (InternalStep.mk 101874 1354659 0) $
    .split (unitState 5 119 101874 1370276 0 .cone false (0)) (InternalStep.mk 86632 1370236 0) $
    .split (unitState 5 118 86632 1385478 0 .cone false (0)) (InternalStep.mk 71803 1385268 0) $
    .split (unitState 5 117 71803 1400097 0 .cone false (0)) (InternalStep.mk 57330 1399919 0) $
    .split (unitState 5 116 57330 1414392 0 .cone false (0)) (InternalStep.mk 43181 1414349 0) $
    .split (unitState 5 115 43181 1428498 0 .cone false (0)) (InternalStep.mk 29463 1428142 0) $
    .split (unitState 5 114 29463 1441860 0 .cone false (0)) (InternalStep.mk 16017 1441798 0) $
    .split (unitState 5 113 16017 1455244 0 .cone false (0)) (InternalStep.mk 2938 1455076 0) $
    .terminal (unitState 5 112 2938 1468155 0 .cone false (0)) (.paired 1429111 0 39044)
  right :=
    .split (unitState 169 4 42180 1439973 141 .tangent true (0)) (InternalStep.mk 0 165732 0) $
    .split (unitState 169 3 0 207912 141 .cone true (0)) (InternalStep.mk 0 4845 0) $
    .terminal (unitState 169 2 0 4845 0 .cone true (0)) .square

def root_169_1482577 : RootRecord where
  key := ⟨5, 169, 1482577⟩
  split := ⟨false, 1439974, 42603, unitBlocks 146, (108), 0⟩
  left :=
    .split (unitState 5 168 1439974 42165 146 .enhanced false (108)) (InternalStep.mk 1398138 42048 0) $
    .split (unitState 5 167 1398138 83884 146 .cone false (0)) (InternalStep.mk 1357209 83496 0) $
    .split (unitState 5 166 1357209 124425 0 .cone false (0)) (InternalStep.mk 1316795 124415 0) $
    .split (unitState 5 165 1316795 164829 0 .cone false (0)) (InternalStep.mk 1277133 164659 0) $
    .split (unitState 5 164 1277133 204321 0 .cone false (0)) (InternalStep.mk 1238159 204212 0) $
    .split (unitState 5 163 1238159 243186 0 .cone false (0)) (InternalStep.mk 1200006 242576 0) $
    .split (unitState 5 162 1200006 280729 0 .cone false (0)) (InternalStep.mk 1162431 280551 0) $
    .split (unitState 5 161 1162431 318126 0 .cone false (0)) (InternalStep.mk 1125551 317882 0) $
    .split (unitState 5 160 1125551 354762 0 .cone false (0)) (InternalStep.mk 1089312 354634 0) $
    .split (unitState 5 159 1089312 390873 0 .cone false (0)) (InternalStep.mk 1053852 390280 0) $
    .split (unitState 5 158 1053852 425740 0 .cone false (0)) (InternalStep.mk 1018942 425560 0) $
    .split (unitState 5 157 1018942 460470 0 .cone false (0)) (InternalStep.mk 984704 460186 0) $
    .split (unitState 5 156 984704 494424 0 .cone false (0)) (InternalStep.mk 951054 494338 0) $
    .split (unitState 5 155 951054 527988 0 .cone false (0)) (InternalStep.mk 918096 527655 0) $
    .split (unitState 5 154 918096 560613 0 .cone false (0)) (InternalStep.mk 885731 560395 0) $
    .split (unitState 5 153 885731 592760 0 .cone false (0)) (InternalStep.mk 854046 592280 0) $
    .split (unitState 5 152 854046 623965 0 .cone false (0)) (InternalStep.mk 822852 623943 0) $
    .split (unitState 5 151 822852 655137 0 .cone false (0)) (InternalStep.mk 792297 654954 0) $
    .split (unitState 5 150 792297 685509 0 .cone false (0)) (InternalStep.mk 762330 685337 0) $
    .split (unitState 5 149 762330 715304 0 .cone false (0)) (InternalStep.mk 732931 715192 0) $
    .split (unitState 5 148 732931 744591 0 .cone false (0)) (InternalStep.mk 704110 744469 0) $
    .split (unitState 5 147 704110 773290 0 .cone false (0)) (InternalStep.mk 675906 772973 0) $
    .split (unitState 5 146 675906 801177 0 .cone false (0)) (InternalStep.mk 648240 800949 0) $
    .split (unitState 5 145 648240 828615 0 .cone false (0)) (InternalStep.mk 621209 828061 0) $
    .split (unitState 5 144 621209 855092 0 .cone false (0)) (InternalStep.mk 594612 854981 0) $
    .split (unitState 5 143 594612 881578 0 .cone false (0)) (InternalStep.mk 568568 881408 0) $
    .split (unitState 5 142 568568 907452 0 .cone false (0)) (InternalStep.mk 543079 907186 0) $
    .split (unitState 5 141 543079 932675 0 .cone false (0)) (InternalStep.mk 518175 932165 0) $
    .split (unitState 5 140 518175 957069 0 .cone false (0)) (InternalStep.mk 493668 957033 0) $
    .split (unitState 5 139 493668 981540 0 .cone false (0)) (InternalStep.mk 469681 981461 0) $
    .split (unitState 5 138 469681 1005448 0 .cone false (0)) (InternalStep.mk 446223 1005262 0) $
    .split (unitState 5 137 446223 1028720 0 .cone false (0)) (InternalStep.mk 423330 1028256 0) $
    .split (unitState 5 136 423330 1051149 0 .cone false (0)) (InternalStep.mk 400826 1051078 0) $
    .split (unitState 5 135 400826 1073582 0 .cone false (0)) (InternalStep.mk 378837 1073376 0) $
    .split (unitState 5 134 378837 1095365 0 .cone false (0)) (InternalStep.mk 357311 1095203 0) $
    .split (unitState 5 133 357311 1116729 0 .cone false (0)) (InternalStep.mk 336224 1116679 0) $
    .split (unitState 5 132 336224 1137766 0 .cone false (0)) (InternalStep.mk 315612 1137658 0) $
    .split (unitState 5 131 315612 1158270 0 .cone false (0)) (InternalStep.mk 295536 1157835 0) $
    .split (unitState 5 130 295536 1177911 0 .cone false (0)) (InternalStep.mk 275821 1177817 0) $
    .split (unitState 5 129 275821 1197532 0 .cone false (0)) (InternalStep.mk 256581 1197300 0) $
    .split (unitState 5 128 256581 1216540 0 .cone false (0)) (InternalStep.mk 237728 1216493 0) $
    .split (unitState 5 127 237728 1235346 0 .cone false (0)) (InternalStep.mk 219329 1235192 0) $
    .split (unitState 5 126 219329 1253591 0 .cone false (0)) (InternalStep.mk 201348 1253447 0) $
    .split (unitState 5 125 201348 1271428 0 .cone false (0)) (InternalStep.mk 183775 1271308 0) $
    .split (unitState 5 124 183775 1288881 0 .cone false (0)) (InternalStep.mk 166594 1288823 0) $
    .split (unitState 5 123 166594 1306004 0 .cone false (0)) (InternalStep.mk 149814 1305947 0) $
    .split (unitState 5 122 149814 1322727 0 .cone false (0)) (InternalStep.mk 133468 1322515 0) $
    .split (unitState 5 121 133468 1338861 0 .cone false (0)) (InternalStep.mk 117491 1338727 0) $
    .split (unitState 5 120 117491 1354704 0 .cone false (0)) (InternalStep.mk 101874 1354659 0) $
    .split (unitState 5 119 101874 1370276 0 .cone false (0)) (InternalStep.mk 86632 1370236 0) $
    .split (unitState 5 118 86632 1385478 0 .cone false (0)) (InternalStep.mk 71803 1385268 0) $
    .split (unitState 5 117 71803 1400097 0 .cone false (0)) (InternalStep.mk 57330 1399919 0) $
    .split (unitState 5 116 57330 1414392 0 .cone false (0)) (InternalStep.mk 43181 1414349 0) $
    .split (unitState 5 115 43181 1428498 0 .cone false (0)) (InternalStep.mk 29463 1428142 0) $
    .split (unitState 5 114 29463 1441860 0 .cone false (0)) (InternalStep.mk 16017 1441798 0) $
    .split (unitState 5 113 16017 1455244 0 .cone false (0)) (InternalStep.mk 2938 1455076 0) $
    .terminal (unitState 5 112 2938 1468155 0 .cone false (0)) (.paired 1429111 0 39044)
  right :=
    .split (unitState 169 4 42165 1439974 146 .tangent true (0)) (InternalStep.mk 0 165732 0) $
    .split (unitState 169 3 0 207897 146 .cone true (0)) (InternalStep.mk 0 4845 0) $
    .terminal (unitState 169 2 0 4845 0 .cone true (0)) .square

def root_170_1517215 : RootRecord where
  key := ⟨5, 170, 1517215⟩
  split := ⟨false, 1473865, 43350, unitBlocks 674, (-70), 0⟩
  left :=
    .split (unitState 5 169 1473865 41328 674 .enhanced false (-70)) (InternalStep.mk 1431430 40664 0) $
    .split (unitState 5 168 1431430 83099 674 .cone false (0)) (InternalStep.mk 1390074 83094 0) $
    .split (unitState 5 167 1390074 124450 0 .cone false (0)) (InternalStep.mk 1349026 124096 0) $
    .split (unitState 5 166 1349026 165144 0 .cone false (0)) (InternalStep.mk 1308661 164938 0) $
    .split (unitState 5 165 1308661 205303 0 .cone false (0)) (InternalStep.mk 1269048 204937 0) $
    .split (unitState 5 164 1269048 244550 0 .cone false (0)) (InternalStep.mk 1230082 244408 0) $
    .split (unitState 5 163 1230082 283374 0 .cone false (0)) (InternalStep.mk 1191856 283053 0) $
    .split (unitState 5 162 1191856 321279 0 .cone false (0)) (InternalStep.mk 1154250 321223 0) $
    .split (unitState 5 161 1154250 358829 0 .cone false (0)) (InternalStep.mk 1117340 358703 0) $
    .split (unitState 5 160 1117340 395613 0 .cone false (0)) (InternalStep.mk 1081072 395599 0) $
    .split (unitState 5 159 1081072 431867 0 .cone false (0)) (InternalStep.mk 1045584 431384 0) $
    .split (unitState 5 158 1045584 466872 0 .cone false (0)) (InternalStep.mk 1010647 466798 0) $
    .split (unitState 5 157 1010647 501735 0 .cone false (0)) (InternalStep.mk 976383 501553 0) $
    .split (unitState 5 156 976383 535817 0 .cone false (0)) (InternalStep.mk 942747 535674 0) $
    .split (unitState 5 155 942747 569310 0 .cone false (0)) (InternalStep.mk 909726 569226 0) $
    .split (unitState 5 154 909726 602247 0 .cone false (0)) (InternalStep.mk 877338 602119 0) $
    .split (unitState 5 153 877338 634507 0 .cone false (0)) (InternalStep.mk 845631 634113 0) $
    .split (unitState 5 152 845631 665820 0 .cone false (0)) (InternalStep.mk 814454 665729 0) $
    .split (unitState 5 151 814454 696906 0 .cone false (0)) (InternalStep.mk 783992 696352 0) $
    .split (unitState 5 150 783992 726814 0 .cone false (0)) (InternalStep.mk 754005 726720 0) $
    .split (unitState 5 149 754005 756707 0 .cone false (0)) (InternalStep.mk 724587 756669 0) $
    .split (unitState 5 148 724587 786087 0 .cone false (0)) (InternalStep.mk 695748 786035 0) $
    .split (unitState 5 147 695748 814874 0 .cone false (0)) (InternalStep.mk 667527 814623 0) $
    .split (unitState 5 146 667527 842844 0 .cone false (0)) (InternalStep.mk 639845 842678 0) $
    .split (unitState 5 145 639845 870360 0 .cone false (0)) (InternalStep.mk 612799 869864 0) $
    .split (unitState 5 144 612799 896910 0 .cone false (0)) (InternalStep.mk 586188 896853 0) $
    .split (unitState 5 143 586188 923464 0 .cone false (0)) (InternalStep.mk 560131 923344 0) $
    .split (unitState 5 142 560131 949401 0 .cone false (0)) (InternalStep.mk 534630 949181 0) $
    .split (unitState 5 141 534630 974682 0 .cone false (0)) (InternalStep.mk 509715 974214 0) $
    .split (unitState 5 140 509715 999129 0 .cone false (0)) (InternalStep.mk 485233 998992 0) $
    .split (unitState 5 139 485233 1023474 0 .cone false (0)) (InternalStep.mk 461341 1023016 0) $
    .split (unitState 5 138 461341 1046908 0 .cone false (0)) (InternalStep.mk 437874 1046756 0) $
    .split (unitState 5 137 437874 1070223 0 .cone false (0)) (InternalStep.mk 414973 1069789 0) $
    .split (unitState 5 136 414973 1092690 0 .cone false (0)) (InternalStep.mk 392462 1092645 0) $
    .split (unitState 5 135 392462 1115156 0 .cone false (0)) (InternalStep.mk 370467 1114972 0) $
    .split (unitState 5 134 370467 1136967 0 .cone false (0)) (InternalStep.mk 348936 1136823 0) $
    .split (unitState 5 133 348936 1158354 0 .cone false (0)) (InternalStep.mk 327845 1158318 0) $
    .split (unitState 5 132 327845 1179409 0 .cone false (0)) (InternalStep.mk 307230 1179311 0) $
    .split (unitState 5 131 307230 1199926 0 .cone false (0)) (InternalStep.mk 287152 1199497 0) $
    .split (unitState 5 130 287152 1219575 0 .cone false (0)) (InternalStep.mk 267436 1219483 0) $
    .split (unitState 5 129 267436 1239199 0 .cone false (0)) (InternalStep.mk 248196 1238965 0) $
    .split (unitState 5 128 248196 1258205 0 .cone false (0)) (InternalStep.mk 229344 1258152 0) $
    .split (unitState 5 127 229344 1277004 0 .cone false (0)) (InternalStep.mk 210947 1276840 0) $
    .split (unitState 5 126 210947 1295237 0 .cone false (0)) (InternalStep.mk 192969 1295079 0) $
    .split (unitState 5 125 192969 1313057 0 .cone false (0)) (InternalStep.mk 175400 1312919 0) $
    .split (unitState 5 124 175400 1330488 0 .cone false (0)) (InternalStep.mk 158224 1330408 0) $
    .split (unitState 5 123 158224 1347584 0 .cone false (0)) (InternalStep.mk 141450 1347501 0) $
    .split (unitState 5 122 141450 1364275 0 .cone false (0)) (InternalStep.mk 125050 1364275 0) $
    .split (unitState 5 121 125050 1380675 0 .cone false (0)) (InternalStep.mk 109142 1380265 0) $
    .split (unitState 5 120 109142 1396173 0 .cone false (0)) (InternalStep.mk 93534 1396090 0) $
    .split (unitState 5 119 93534 1411698 0 .cone false (0)) (InternalStep.mk 78302 1411616 0) $
    .split (unitState 5 118 78302 1426848 0 .cone false (0)) (InternalStep.mk 63425 1426826 0) $
    .split (unitState 5 117 63425 1441703 0 .cone false (0)) (InternalStep.mk 49023 1441241 0) $
    .split (unitState 5 116 49023 1455643 0 .cone false (0)) (InternalStep.mk 34887 1455546 0) $
    .split (unitState 5 115 34887 1469682 0 .cone false (0)) (InternalStep.mk 21183 1469268 0) $
    .split (unitState 5 114 21183 1482972 0 .cone false (0)) (InternalStep.mk 7752 1482848 0) $
    .terminal (unitState 5 113 7752 1496279 0 .cone false (0)) (.paired 1474989 0 21290)
  right :=
    .split (unitState 170 4 41328 1473865 674 .tangent true (0)) (InternalStep.mk 2 168408 0) $
    .split (unitState 170 3 2 209734 674 .cone true (0)) (InternalStep.mk 0 4900 0) $
    .terminal (unitState 170 2 0 4902 0 .cone true (0)) .square

def root_170_1517216 : RootRecord where
  key := ⟨5, 170, 1517216⟩
  split := ⟨false, 1473867, 43349, unitBlocks 3, (781), 0⟩
  left :=
    .split (unitState 5 169 1473867 43340 3 .enhanced false (781)) (InternalStep.mk 1431430 42675 0) $
    .split (unitState 5 168 1431430 85112 3 .cone false (0)) (InternalStep.mk 1389570 85098 0) $
    .split (unitState 5 167 1389570 126958 0 .cone false (0)) (InternalStep.mk 1348525 126592 0) $
    .split (unitState 5 166 1348525 167637 0 .cone false (0)) (InternalStep.mk 1308163 167419 0) $
    .split (unitState 5 165 1308163 207781 0 .cone false (0)) (InternalStep.mk 1268553 207403 0) $
    .split (unitState 5 164 1268553 247013 0 .cone false (0)) (InternalStep.mk 1229590 246859 0) $
    .split (unitState 5 163 1229590 285822 0 .cone false (0)) (InternalStep.mk 1191367 285489 0) $
    .split (unitState 5 162 1191367 323712 0 .cone false (0)) (InternalStep.mk 1153764 323644 0) $
    .split (unitState 5 161 1153764 361247 0 .cone false (0)) (InternalStep.mk 1116857 361109 0) $
    .split (unitState 5 160 1116857 398016 0 .cone false (0)) (InternalStep.mk 1080592 397990 0) $
    .split (unitState 5 159 1080592 434255 0 .cone false (0)) (InternalStep.mk 1045107 433760 0) $
    .split (unitState 5 158 1045107 469245 0 .cone false (0)) (InternalStep.mk 1010173 469159 0) $
    .split (unitState 5 157 1010173 504093 0 .cone false (0)) (InternalStep.mk 975912 503899 0) $
    .split (unitState 5 156 975912 538160 0 .cone false (0)) (InternalStep.mk 942240 538160 0) $
    .split (unitState 5 155 942240 571832 0 .cone false (0)) (InternalStep.mk 909261 571581 0) $
    .split (unitState 5 154 909261 604560 0 .cone false (0)) (InternalStep.mk 876876 604420 0) $
    .split (unitState 5 153 876876 636805 0 .cone false (0)) (InternalStep.mk 845172 636399 0) $
    .split (unitState 5 152 845172 668103 0 .cone false (0)) (InternalStep.mk 813998 668000 0) $
    .split (unitState 5 151 813998 699174 0 .cone false (0)) (InternalStep.mk 783539 698608 0) $
    .split (unitState 5 150 783539 729067 0 .cone false (0)) (InternalStep.mk 753555 728961 0) $
    .split (unitState 5 149 753555 758945 0 .cone false (0)) (InternalStep.mk 724140 758895 0) $
    .split (unitState 5 148 724140 788310 0 .cone false (0)) (InternalStep.mk 695304 788246 0) $
    .split (unitState 5 147 695304 817082 0 .cone false (0)) (InternalStep.mk 667086 816819 0) $
    .split (unitState 5 146 667086 845037 0 .cone false (0)) (InternalStep.mk 639407 844859 0) $
    .split (unitState 5 145 639407 872538 0 .cone false (0)) (InternalStep.mk 612364 872030 0) $
    .split (unitState 5 144 612364 899073 0 .cone false (0)) (InternalStep.mk 585756 899004 0) $
    .split (unitState 5 143 585756 925612 0 .cone false (0)) (InternalStep.mk 559702 925480 0) $
    .split (unitState 5 142 559702 951534 0 .cone false (0)) (InternalStep.mk 534204 951302 0) $
    .split (unitState 5 141 534204 976800 0 .cone false (0)) (InternalStep.mk 509292 976320 0) $
    .split (unitState 5 140 509292 1001232 0 .cone false (0)) (InternalStep.mk 484778 1001222 0) $
    .split (unitState 5 139 484778 1025736 0 .cone false (0)) (InternalStep.mk 460785 1025679 0) $
    .split (unitState 5 138 460785 1049672 0 .cone false (0)) (InternalStep.mk 437322 1049504 0) $
    .split (unitState 5 137 437322 1072967 0 .cone false (0)) (InternalStep.mk 414425 1072517 0) $
    .split (unitState 5 136 414425 1095414 0 .cone false (0)) (InternalStep.mk 391918 1095353 0) $
    .split (unitState 5 135 391918 1117860 0 .cone false (0)) (InternalStep.mk 369927 1117660 0) $
    .split (unitState 5 134 369927 1139651 0 .cone false (0)) (InternalStep.mk 348400 1139491 0) $
    .split (unitState 5 133 348400 1161018 0 .cone false (0)) (InternalStep.mk 327313 1160966 0) $
    .split (unitState 5 132 327313 1182053 0 .cone false (0)) (InternalStep.mk 306702 1181939 0) $
    .split (unitState 5 131 306702 1202550 0 .cone false (0)) (InternalStep.mk 286628 1202105 0) $
    .split (unitState 5 130 286628 1222179 0 .cone false (0)) (InternalStep.mk 266916 1222071 0) $
    .split (unitState 5 129 266916 1241783 0 .cone false (0)) (InternalStep.mk 247680 1241533 0) $
    .split (unitState 5 128 247680 1260769 0 .cone false (0)) (InternalStep.mk 228832 1260700 0) $
    .split (unitState 5 127 228832 1279548 0 .cone false (0)) (InternalStep.mk 210439 1279368 0) $
    .split (unitState 5 126 210439 1297761 0 .cone false (0)) (InternalStep.mk 192465 1297587 0) $
    .split (unitState 5 125 192465 1315561 0 .cone false (0)) (InternalStep.mk 174900 1315407 0) $
    .split (unitState 5 124 174900 1332972 0 .cone false (0)) (InternalStep.mk 157728 1332876 0) $
    .split (unitState 5 123 157728 1350048 0 .cone false (0)) (InternalStep.mk 140958 1349949 0) $
    .split (unitState 5 122 140958 1366719 0 .cone false (0)) (InternalStep.mk 124562 1366703 0) $
    .split (unitState 5 121 124562 1383099 0 .cone false (0)) (InternalStep.mk 108658 1382673 0) $
    .split (unitState 5 120 108658 1398577 0 .cone false (0)) (InternalStep.mk 93054 1398478 0) $
    .split (unitState 5 119 93054 1414082 0 .cone false (0)) (InternalStep.mk 77826 1413984 0) $
    .split (unitState 5 118 77826 1429212 0 .cone false (0)) (InternalStep.mk 62953 1429174 0) $
    .split (unitState 5 117 62953 1444047 0 .cone false (0)) (InternalStep.mk 48438 1444033 0) $
    .split (unitState 5 116 48438 1458548 0 .cone false (0)) (InternalStep.mk 34278 1458546 0) $
    .split (unitState 5 115 34278 1472706 0 .cone false (0)) (InternalStep.mk 20493 1472613 0) $
    .split (unitState 5 114 20493 1486398 0 .cone false (0)) (InternalStep.mk 7068 1486250 0) $
    .terminal (unitState 5 113 7068 1499675 0 .cone false (0)) (.paired 1475673 0 24002)
  right :=
    .split (unitState 170 4 43340 1473867 3 .tangent true (0)) (InternalStep.mk 2 168409 0) $
    .split (unitState 170 3 2 211747 3 .cone true (0)) (InternalStep.mk 0 4900 0) $
    .terminal (unitState 170 2 0 4902 0 .cone true (0)) .square

def root_171_1552456 : RootRecord where
  key := ⟨5, 171, 1552456⟩
  split := ⟨false, 1508352, 44104, unitBlocks 75, (-624), 0⟩
  left :=
    .split (unitState 5 170 1508352 43879 75 .enhanced false (-624)) (InternalStep.mk 1465009 43858 0) $
    .split (unitState 5 169 1465009 87201 75 .cone false (0)) (InternalStep.mk 1422473 87158 0) $
    .split (unitState 5 168 1422473 129694 0 .cone false (0)) (InternalStep.mk 1380624 129626 0) $
    .split (unitState 5 167 1380624 171475 0 .cone false (0)) (InternalStep.mk 1339507 171394 0) $
    .split (unitState 5 166 1339507 212511 0 .cone false (0)) (InternalStep.mk 1299116 212407 0) $
    .split (unitState 5 165 1299116 252798 0 .cone false (0)) (InternalStep.mk 1259478 252530 0) $
    .split (unitState 5 164 1259478 292168 0 .cone false (0)) (InternalStep.mk 1220488 292120 0) $
    .split (unitState 5 163 1220488 331110 0 .cone false (0)) (InternalStep.mk 1182239 330879 0) $
    .split (unitState 5 162 1182239 369128 0 .cone false (0)) (InternalStep.mk 1144692 368836 0) $
    .split (unitState 5 161 1144692 406383 0 .cone false (0)) (InternalStep.mk 1107841 406021 0) $
    .split (unitState 5 160 1107841 442872 0 .cone false (0)) (InternalStep.mk 1071592 442781 0) $
    .split (unitState 5 159 1071592 479030 0 .cone false (0)) (InternalStep.mk 1036044 478784 0) $
    .split (unitState 5 158 1036044 514332 0 .cone false (0)) (InternalStep.mk 1001088 514332 0) $
    .split (unitState 5 157 1001088 549288 0 .cone false (0)) (InternalStep.mk 966806 549176 0) $
    .split (unitState 5 156 966806 583458 0 .cone false (0)) (InternalStep.mk 933153 583381 0) $
    .split (unitState 5 155 933153 617034 0 .cone false (0)) (InternalStep.mk 900116 617012 0) $
    .split (unitState 5 154 900116 650049 0 .cone false (0)) (InternalStep.mk 867713 649979 0) $
    .split (unitState 5 153 867713 682382 0 .cone false (0)) (InternalStep.mk 835992 682042 0) $
    .split (unitState 5 152 835992 713763 0 .cone false (0)) (InternalStep.mk 804802 713722 0) $
    .split (unitState 5 151 804802 744912 0 .cone false (0)) (InternalStep.mk 774328 744404 0) $
    .split (unitState 5 150 774328 774878 0 .cone false (0)) (InternalStep.mk 744330 774826 0) $
    .split (unitState 5 149 744330 804824 0 .cone false (0)) (InternalStep.mk 714902 804824 0) $
    .split (unitState 5 148 714902 834252 0 .cone false (0)) (InternalStep.mk 686054 834234 0) $
    .split (unitState 5 147 686054 863082 0 .cone false (0)) (InternalStep.mk 657825 862861 0) $
    .split (unitState 5 146 657825 891090 0 .cone false (0)) (InternalStep.mk 630136 890950 0) $
    .split (unitState 5 145 630136 918639 0 .cone false (0)) (InternalStep.mk 603084 918165 0) $
    .split (unitState 5 144 603084 945217 0 .cone false (0)) (InternalStep.mk 576468 945178 0) $
    .split (unitState 5 143 576468 971794 0 .cone false (0)) (InternalStep.mk 550407 971688 0) $
    .split (unitState 5 142 550407 997749 0 .cone false (0)) (InternalStep.mk 524903 997539 0) $
    .split (unitState 5 141 524903 1023043 0 .cone false (0)) (InternalStep.mk 499986 1022581 0) $
    .split (unitState 5 140 499986 1047498 0 .cone false (0)) (InternalStep.mk 475503 1047363 0) $
    .split (unitState 5 139 475503 1071846 0 .cone false (0)) (InternalStep.mk 451611 1071386 0) $
    .split (unitState 5 138 451611 1095278 0 .cone false (0)) (InternalStep.mk 428145 1095120 0) $
    .split (unitState 5 137 428145 1118586 0 .cone false (0)) (InternalStep.mk 405246 1118142 0) $
    .split (unitState 5 136 405246 1141041 0 .cone false (0)) (InternalStep.mk 382738 1140982 0) $
    .split (unitState 5 135 382738 1163490 0 .cone false (0)) (InternalStep.mk 360747 1163288 0) $
    .split (unitState 5 134 360747 1185279 0 .cone false (0)) (InternalStep.mk 339221 1185113 0) $
    .split (unitState 5 133 339221 1206639 0 .cone false (0)) (InternalStep.mk 318136 1206577 0) $
    .split (unitState 5 132 318136 1227662 0 .cone false (0)) (InternalStep.mk 297528 1227534 0) $
    .split (unitState 5 131 297528 1248142 0 .cone false (0)) (InternalStep.mk 277458 1247679 0) $
    .split (unitState 5 130 277458 1267749 0 .cone false (0)) (InternalStep.mk 257751 1267619 0) $
    .split (unitState 5 129 257751 1287326 0 .cone false (0)) (InternalStep.mk 238521 1287050 0) $
    .split (unitState 5 128 238521 1306280 0 .cone false (0)) (InternalStep.mk 219680 1306181 0) $
    .split (unitState 5 127 219680 1325022 0 .cone false (0)) (InternalStep.mk 201295 1324808 0) $
    .split (unitState 5 126 201295 1343193 0 .cone false (0)) (InternalStep.mk 183330 1342981 0) $
    .split (unitState 5 125 183330 1360946 0 .cone false (0)) (InternalStep.mk 165775 1360750 0) $
    .split (unitState 5 124 165775 1378305 0 .cone false (0)) (InternalStep.mk 148583 1378286 0) $
    .split (unitState 5 123 148583 1395478 0 .cone false (0)) (InternalStep.mk 131856 1395206 0) $
    .split (unitState 5 122 131856 1411933 0 .cone false (0)) (InternalStep.mk 115473 1411863 0) $
    .split (unitState 5 121 115473 1428246 0 .cone false (0)) (InternalStep.mk 99462 1428242 0) $
    .split (unitState 5 120 99462 1444253 0 .cone false (0)) (InternalStep.mk 83844 1444207 0) $
    .split (unitState 5 119 83844 1459825 0 .cone false (0)) (InternalStep.mk 68663 1459538 0) $
    .split (unitState 5 118 68663 1474719 0 .cone false (0)) (InternalStep.mk 53808 1474607 0) $
    .split (unitState 5 117 53808 1489462 0 .cone false (0)) (InternalStep.mk 39312 1489370 0) $
    .split (unitState 5 116 39312 1503866 0 .cone false (0)) (InternalStep.mk 25172 1503782 0) $
    .split (unitState 5 115 25172 1517922 0 .cone false (0)) (InternalStep.mk 11408 1517743 0) $
    .terminal (unitState 5 114 11408 1531507 0 .cone false (0)) (.paired 1523359 0 8148)
  right :=
    .split (unitState 171 4 43879 1508352 75 .tangent true (0)) (InternalStep.mk 2 171372 0) $
    .split (unitState 171 3 2 215249 75 .cone true (0)) (InternalStep.mk 1 4844 0) $
    .terminal (unitState 171 2 1 4845 0 .cone true (0)) .square

def records23 : List RootRecord := [root_167_1415084, root_168_1448535, root_168_1448536, root_169_1482576, root_169_1482577, root_170_1517215, root_170_1517216, root_171_1552456]

set_option maxHeartbeats 6000000 in
private theorem records23_checked_impl : records23.all RootRecord.degreeFiveChecked = true := by decide +kernel

theorem records23_checked : records23.all RootRecord.degreeFiveChecked = true := records23_checked_impl

end
end BDD.GeneralDegree.DegreeFive.Bridge
