module

public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-! # Shifted rational margins for the two small uniform root degrees -/

@[expose] public section

namespace BDD.GeneralDegree.UniformRoot.SharpMargins

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def k6_root_inside_available (x : ℚ) : ℚ :=
  ((((x + 260) * (x + 261) * (x + 262) * (x + 263) * (x + 264) * (x + 265)) / ((4320 * x) + 1123920)) + (-4 : ℚ))

theorem k6_root_inside_available_pos (x : ℚ) (hx : 0 ≤ x) : 0 < k6_root_inside_available x := by
  let P : ℚ := (327130238257920 + x * (7477579195320 + x * (71217451774 + x * (361748625 + x * (1033585 + x * (1575 + x * 1))))))
  let Q : ℚ := (1123920 + x * 4320)
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : k6_root_inside_available x = P / Q := by
    dsimp [k6_root_inside_available, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def k6_root_outside_available (x : ℚ) : ℚ :=
  (((-1 : ℚ) * 15 * x) + (((x + 261) * (x + 262) * (x + 263) * (x + 264) * (x + 265)) / ((720 * x) + 187320)) + (-3889 : ℚ))

theorem k6_root_outside_available_pos (x : ℚ) (hx : 0 ≤ x) : 0 < k6_root_outside_available x := by
  let P : ℚ := (1257464753880 + x * (23915105394 + x * (181899725 + x * (691685 + x * (1315 + x * 1)))))
  let Q : ℚ := (187320 + x * 720)
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : k6_root_outside_available x = P / Q := by
    dsimp [k6_root_outside_available, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def k6_left_alpha_available (x : ℚ) : ℚ :=
  (((-1 : ℚ) * x) + (-259 : ℚ) + (((((x + 260) * (x + 261) * (x + 262) * (x + 263) * (x + 264) * (x + 265)) / ((720 * x) + 187320)) + (-24 : ℚ)) / (x + 265)))

theorem k6_left_alpha_available_pos (x : ℚ) (hx : 0 ≤ x) : 0 < k6_left_alpha_available x := by
  let P : ℚ := (327117381549720 + x * (7477431622440 + x * (71216887174 + x * (361747905 + x * (1033585 + x * (1575 + x * 1))))))
  let Q : ℚ := (49639800 + x * (378120 + x * 720))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : k6_left_alpha_available x = P / Q := by
    dsimp [k6_left_alpha_available, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def k6_left_beta_nonnegative (x : ℚ) : ℚ :=
  (((-1 : ℚ) * 5 * x) + (((x + 260) * (((-1 : ℚ) * 15 * x) + (((x + 261) * (x + 262) * (x + 263) * (x + 264) * (x + 265)) / ((720 * x) + 187320)) + (-3889 : ℚ))) / (x + 265)) + (-1290 : ℚ) + ((((-1 : ℚ) * 6 * x) + (-1561 : ℚ)) / (x + 265)))

theorem k6_left_beta_nonnegative_pos (x : ℚ) (hx : 0 ≤ x) : 0 < k6_left_beta_nonnegative x := by
  let P : ℚ := (326876508260280 + x * (7474653934680 + x * (71206210174 + x * (361734225 + x * (1033585 + x * (1575 + x * 1))))))
  let Q : ℚ := (49639800 + x * (378120 + x * 720))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : k6_left_beta_nonnegative x = P / Q := by
    dsimp [k6_left_beta_nonnegative, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def k6_left_beta_available (x : ℚ) : ℚ :=
  ((((-1 : ℚ) * ((3 * x) + 781) * ((5 * x) + 1295)) / (x + 265)) + ((((-1 : ℚ) * 6 * x) + (-1561 : ℚ)) / (x + 265)) + ((((-1 : ℚ) * 75 * x) + (((x + 261) * (x + 262) * (x + 263) * (x + 264) * (x + 265)) / ((144 * x) + 37464)) + (-19445 : ℚ)) / (x + 265)))

theorem k6_left_beta_available_pos (x : ℚ) (hx : 0 ≤ x) : 0 < k6_left_beta_available x := by
  let P : ℚ := (1219515370296 + x * (23477170386 + x * (180215141 + x * (689525 + x * (1315 + x * 1)))))
  let Q : ℚ := (9927960 + x * (75624 + x * 144))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : k6_left_beta_available x = P / Q := by
    dsimp [k6_left_beta_available, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def k6_left_T_G_prefixes (x : ℚ) : ℚ :=
  ((((x + 260) * (x + 261) * (x + 262) * (x + 263) * (x + 264)) / 120) + ((-1 : ℚ) * ((3 * x) + 781) * ((5 * x) + 1295)) + ((-1 : ℚ) * ((5 * x) + 1295) * ((5 * x) + 1296)) + (((-1 : ℚ) * ((5 * x) + 1296) * ((((x + 260) * (x + 261) * (x + 262) * (x + 263) * (x + 264) * (x + 265)) / ((720 * x) + 187320)) + 24)) / (x + 265)))

theorem k6_left_T_G_prefixes_pos (x : ℚ) (hx : 0 ≤ x) : 0 < k6_left_T_G_prefixes x := by
  let P : ℚ := (86555991588645720 + x * (2306641876532520 + x * (26338437560110 + x * (167050776199 + x * (635619850 + x * (1450960 + x * (1840 + x * 1)))))))
  let Q : ℚ := (49639800 + x * (378120 + x * 720))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : k6_left_T_G_prefixes x = P / Q := by
    dsimp [k6_left_T_G_prefixes, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def k6_left_T_G_A_prefix (x : ℚ) : ℚ :=
  (((-1 : ℚ) * 11 * x) + ((-1 : ℚ) * (x + 259) * ((5 * x) + 1296)) + ((6 * (x + 259) * ((((x + 260) * (x + 261) * (x + 262) * (x + 263) * (x + 264) * (x + 265)) / ((4320 * x) + 1123920)) + (-4 : ℚ))) / (x + 265)) + (((x + 260) * (((-1 : ℚ) * 15 * x) + (((x + 261) * (x + 262) * (x + 263) * (x + 264) * (x + 265)) / ((720 * x) + 187320)) + (-3889 : ℚ))) / (x + 265)) + (-2851 : ℚ) + ((((-1 : ℚ) * 6 * x) + (-1561 : ℚ)) / (x + 265)))

theorem k6_left_T_G_A_prefix_pos (x : ℚ) (hx : 0 ≤ x) : 0 < k6_left_T_G_A_prefix x := by
  let P : ℚ := (85036868435506560 + x * (2271041477702880 + x * (25992632436320 + x * (165268319434 + x * (630477125 + x * (1443085 + x * (1835 + x * 1)))))))
  let Q : ℚ := (49639800 + x * (378120 + x * 720))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : k6_left_T_G_A_prefix x = P / Q := by
    dsimp [k6_left_T_G_A_prefix, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def k6_left_final_cofactor_prefix (x : ℚ) : ℚ :=
  (((-1 : ℚ) * 36 * x) + (((x + 260) * (((-1 : ℚ) * 15 * x) + (((x + 261) * (x + 262) * (x + 263) * (x + 264) * (x + 265)) / ((720 * x) + 187320)) + (-3889 : ℚ))) / (x + 265)) + (-9331 : ℚ) + ((((-1 : ℚ) * 6 * x) + (-1561 : ℚ)) / (x + 265)))

theorem k6_left_final_cofactor_prefix_pos (x : ℚ) (hx : 0 ≤ x) : 0 < k6_left_final_cofactor_prefix x := by
  let P : ℚ := (326477354628480 + x * (7470074637960 + x * (71188698934 + x * (361711905 + x * (1033585 + x * (1575 + x * 1))))))
  let Q : ℚ := (49639800 + x * (378120 + x * 720))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : k6_left_final_cofactor_prefix x = P / Q := by
    dsimp [k6_left_final_cofactor_prefix, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def k6_left_tangent_reserve (x : ℚ) : ℚ :=
  (((-1 : ℚ) * 2 * ((x + 258) ^ 2)) + (((x + 259) * ((((x + 260) * (x + 261) * (x + 262) * (x + 263) * (x + 264) * (x + 265)) / ((4320 * x) + 1123920)) + (-4 : ℚ))) / (x + 265)))

theorem k6_left_tangent_reserve_pos (x : ℚ) (hx : 0 ≤ x) : 0 < k6_left_tangent_reserve x := by
  let P : ℚ := (84687081025034880 + x * (2263213850048040 + x * (25919387095186 + x * (164901349969 + x * (629438500 + x * (1441510 + x * (1834 + x * 1)))))))
  let Q : ℚ := (297838800 + x * (2268720 + x * 4320))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : k6_left_tangent_reserve x = P / Q := by
    dsimp [k6_left_tangent_reserve, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def k6_left_cone_reserve (x : ℚ) : ℚ :=
  (((-1 : ℚ) * 6 * x) + (((x + 260) * (((-1 : ℚ) * 15 * x) + (((x + 261) * (x + 262) * (x + 263) * (x + 264) * (x + 265)) / ((720 * x) + 187320)) + (-3889 : ℚ))) / (x + 265)) + (-1549 : ℚ) + ((((-1 : ℚ) * 6 * x) + (-1561 : ℚ)) / (x + 265)) + (((((x + 260) * (x + 261) * (x + 262) * (x + 263) * (x + 264) * (x + 265)) / ((720 * x) + 187320)) + (-24 : ℚ)) / (x + 265)) + (((-1 : ℚ) * 7 * (x + 260) * (x + 261) * (x + 262) * (x + 263) * (x + 264)) / ((5760 * x) + 1491840)))

theorem k6_left_cone_reserve_pos (x : ℚ) (hx : 0 ≤ x) : 0 < k6_left_cone_reserve x := by
  let P : ℚ := (4555899875549332800 + x * (121829056105264440 + x * (1396052630508398 + x * (8886678312981 + x * (33938774135 + x * (77764365 + x * (98987 + x * 54)))))))
  let Q : ℚ := (617121993600 + x * (7083498240 + x * (27100800 + x * 34560)))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : k6_left_cone_reserve x = P / Q := by
    dsimp [k6_left_cone_reserve, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def k6_right1_alpha_available (x : ℚ) : ℚ :=
  ((((x + 260) * (((-1 : ℚ) * 15 * x) + (((x + 261) * (x + 262) * (x + 263) * (x + 264) * (x + 265)) / ((720 * x) + 187320)) + (-3889 : ℚ))) / (x + 265)) + (-5 : ℚ))

theorem k6_right1_alpha_available_pos (x : ℚ) (hx : 0 ≤ x) : 0 < k6_right1_alpha_available x := by
  let P : ℚ := (326940587809800 + x * (7475390265720 + x * (71209030294 + x * (361737825 + x * (1033585 + x * (1575 + x * 1))))))
  let Q : ℚ := (49639800 + x * (378120 + x * 720))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : k6_right1_alpha_available x = P / Q := by
    dsimp [k6_right1_alpha_available, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def k6_right1_beta_nonnegative (x : ℚ) : ℚ :=
  (((-1 : ℚ) * 4 * x) + (-1036 : ℚ) + (((((x + 260) * (x + 261) * (x + 262) * (x + 263) * (x + 264) * (x + 265)) / ((720 * x) + 187320)) + (-24 : ℚ)) / (x + 265)))

theorem k6_right1_beta_nonnegative_pos (x : ℚ) (hx : 0 ≤ x) : 0 < k6_right1_beta_nonnegative x := by
  let P : ℚ := (327078811425120 + x * (7476988903800 + x * (71215193374 + x * (361745745 + x * (1033585 + x * (1575 + x * 1))))))
  let Q : ℚ := (49639800 + x * (378120 + x * 720))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : k6_right1_beta_nonnegative x = P / Q := by
    dsimp [k6_right1_beta_nonnegative, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def k6_right1_beta_available (x : ℚ) : ℚ :=
  ((((x + 259) * ((((x + 260) * (x + 261) * (x + 262) * (x + 263) * (x + 264) * (x + 265)) / ((4320 * x) + 1123920)) + (-4 : ℚ))) / (x + 265)) + (((-1 : ℚ) * ((5 * x) + 1295) * ((12 * x) + 3107)) / (x + 265)))

theorem k6_right1_beta_available_pos (x : ℚ) (hx : 0 ≤ x) : 0 < k6_right1_beta_available x := by
  let P : ℚ := (84722209543626480 + x * (2263770942231000 + x * (25922697525586 + x * (164910086449 + x * (629447140 + x * (1441510 + x * (1834 + x * 1)))))))
  let Q : ℚ := (297838800 + x * (2268720 + x * 4320))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : k6_right1_beta_available x = P / Q := by
    dsimp [k6_right1_beta_available, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def k6_right1_early_prefixes (x : ℚ) : ℚ :=
  (((-1 : ℚ) * (5 + (((((x + 261) * (x + 262) * (x + 263) * (x + 264) * (x + 265)) / ((144 * x) + 37464)) + 20) / (x + 265))) * (x + 260)) + (((x + 260) * (x + 261) * (x + 262) * (x + 263) * (x + 264)) / 120) + (((-1 : ℚ) * (x + 260) * ((5 * x) + 1296) * ((((x + 261) * (x + 262) * (x + 263) * (x + 264) * (x + 265)) / ((720 * x) + 187320)) + 4)) / (x + 265)) + ((-1 : ℚ) * ((5 * x) + 1295) * ((15 * x) + 3887)) + ((-1 : ℚ) * ((15 * x) + 3886) * ((15 * x) + 3887)))

theorem k6_right1_early_prefixes_pos (x : ℚ) (hx : 0 ≤ x) : 0 < k6_right1_early_prefixes x := by
  let P : ℚ := (84053871687372600 + x * (2255965632707880 + x * (25905930271520 + x * (165046712674 + x * (630264725 + x * (1443085 + x * (1835 + x * 1)))))))
  let Q : ℚ := (49639800 + x * (378120 + x * 720))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : k6_right1_early_prefixes x = P / Q := by
    dsimp [k6_right1_early_prefixes, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def k6_right1_final_cone_prefix (x : ℚ) : ℚ :=
  (((-1 : ℚ) * 79 * x) + (-20471 : ℚ) + (((((x + 260) * (x + 261) * (x + 262) * (x + 263) * (x + 264) * (x + 265)) / ((720 * x) + 187320)) + (-24 : ℚ)) / (x + 265)))

theorem k6_right1_final_cone_prefix_pos (x : ℚ) (hx : 0 ≤ x) : 0 < k6_right1_final_cone_prefix x := by
  let P : ℚ := (326114061912120 + x * (7465917156600 + x * (71172841174 + x * (361691745 + x * (1033585 + x * (1575 + x * 1))))))
  let Q : ℚ := (49639800 + x * (378120 + x * 720))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : k6_right1_final_cone_prefix x = P / Q := by
    dsimp [k6_right1_final_cone_prefix, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def k6_right2_alpha_available (x : ℚ) : ℚ :=
  ((((x + 260) * (((-1 : ℚ) * 75 * x) + (((x + 261) * (x + 262) * (x + 263) * (x + 264) * (x + 265)) / ((144 * x) + 37464)) + (-19445 : ℚ))) / ((x + 264) * (x + 265))) + (-4 : ℚ))

theorem k6_right2_alpha_available_pos (x : ℚ) (hx : 0 ≤ x) : 0 < k6_right2_alpha_available x := by
  let P : ℚ := (326930352083040 + x * (7475272585536 + x * (71208579334 + x * (361737249 + x * (1033585 + x * (1575 + x * 1))))))
  let Q : ℚ := (2620981440 + x * (29892696 + x * (113640 + x * 144)))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : k6_right2_alpha_available x = P / Q := by
    dsimp [k6_right2_alpha_available, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def k6_right2_beta_nonnegative (x : ℚ) : ℚ :=
  (((-1 : ℚ) * 3 * x) + (-777 : ℚ) + ((((-1 : ℚ) * 20 * x) + ((5 * (x + 260) * (((-1 : ℚ) * 15 * x) + (((x + 261) * (x + 262) * (x + 263) * (x + 264) * (x + 265)) / ((720 * x) + 187320)) + (-3889 : ℚ))) / (x + 265)) + (-5205 : ℚ) + (((((x + 260) * (x + 261) * (x + 262) * (x + 263) * (x + 264) * (x + 265)) / ((144 * x) + 37464)) + (-120 : ℚ)) / (x + 265))) / (x + 264)))

theorem k6_right2_beta_nonnegative_pos (x : ℚ) (hx : 0 ≤ x) : 0 < k6_right2_beta_nonnegative x := by
  let P : ℚ := (325991448328020 + x * (7460644800204 + x * (71123123650 + x * (361515381 + x * (1033369 + x * (1575 + x * 1))))))
  let Q : ℚ := (1310490720 + x * (14946348 + x * (56820 + x * 72)))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : k6_right2_beta_nonnegative x = P / Q := by
    dsimp [k6_right2_beta_nonnegative, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def k6_right2_beta_available (x : ℚ) : ℚ :=
  ((((x + 259) * (((-1 : ℚ) * 4 * x) + (((x + 260) * (((-1 : ℚ) * 15 * x) + (((x + 261) * (x + 262) * (x + 263) * (x + 264) * (x + 265)) / ((720 * x) + 187320)) + (-3889 : ℚ))) / (x + 265)) + (-1041 : ℚ) + (((((x + 260) * (x + 261) * (x + 262) * (x + 263) * (x + 264) * (x + 265)) / ((720 * x) + 187320)) + (-24 : ℚ)) / (x + 265)))) / (x + 264)) + ((((-1 : ℚ) * 75 * x) + (-19425 : ℚ)) / (x + 264)))

theorem k6_right2_beta_available_pos (x : ℚ) (hx : 0 ≤ x) : 0 < k6_right2_beta_available x := by
  let P : ℚ := (84695030074364640 + x * (2263337268087300 + x * (25920105377266 + x * (164903207149 + x * (629440300 + x * (1441510 + x * (1834 + x * 1)))))))
  let Q : ℚ := (6552453600 + x * (74731740 + x * (284100 + x * 360)))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : k6_right2_beta_available x = P / Q := by
    dsimp [k6_right2_beta_available, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def k6_right2_early_prefixes (x : ℚ) : ℚ :=
  (((-1 : ℚ) * 75 * x) + (((-1 : ℚ) * (5 + (((((x + 261) * (x + 262) * (x + 263) * (x + 264) * (x + 265)) / ((144 * x) + 37464)) + 20) / (x + 265))) * (x + 260) * ((4 * x) + 1037)) / (x + 264)) + (((x + 260) * (x + 261) * (x + 262) * (x + 263)) / 24) + ((-1 : ℚ) * (x + 260) * (((20 + (((((x + 261) * (x + 262) * (x + 263) * (x + 264) * (x + 265)) / ((36 * x) + 9366)) + 80) / (x + 265))) / (x + 264)) + 4)) + ((-1 : ℚ) * ((4 * x) + 1036) * ((4 * x) + 1037)) + (-19425 : ℚ))

theorem k6_right2_early_prefixes_pos (x : ℚ) (hx : 0 ≤ x) : 0 < k6_right2_early_prefixes x := by
  let P : ℚ := (83612322652955760 + x * (2243863512693384 + x * (25785231931412 + x * (164476975942 + x * (628967453 + x * (1441933 + x * (1835 + x * 1)))))))
  let Q : ℚ := (1310490720 + x * (14946348 + x * (56820 + x * 72)))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : k6_right2_early_prefixes x = P / Q := by
    dsimp [k6_right2_early_prefixes, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def k6_right2_final_cone_prefix (x : ℚ) : ℚ :=
  (((-1 : ℚ) * 19 * x) + (-4925 : ℚ) + ((((-1 : ℚ) * 20 * x) + ((5 * (x + 260) * (((-1 : ℚ) * 15 * x) + (((x + 261) * (x + 262) * (x + 263) * (x + 264) * (x + 265)) / ((720 * x) + 187320)) + (-3889 : ℚ))) / (x + 265)) + (-5205 : ℚ) + (((((x + 260) * (x + 261) * (x + 262) * (x + 263) * (x + 264) * (x + 265)) / ((144 * x) + 37464)) + (-120 : ℚ)) / (x + 265))) / (x + 264)))

theorem k6_right2_final_cone_prefix_pos (x : ℚ) (hx : 0 ≤ x) : 0 < k6_right2_final_cone_prefix x := by
  let P : ℚ := (320555532821460 + x * (7377679497180 + x * (70648292722 + x * (360307605 + x * (1032217 + x * (1575 + x * 1))))))
  let Q : ℚ := (1310490720 + x * (14946348 + x * (56820 + x * 72)))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : k6_right2_final_cone_prefix x = P / Q := by
    dsimp [k6_right2_final_cone_prefix, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def k6_right2_tangent_reserve (x : ℚ) : ℚ :=
  ((-18 : ℚ) + ((((-1 : ℚ) * 300 * x) + (((x + 261) * (x + 262) * (x + 263) * (x + 264) * (x + 265)) / ((36 * x) + 9366)) + (-77780 : ℚ)) / ((x + 264) * (x + 265))))

theorem k6_right2_tangent_reserve_pos (x : ℚ) (hx : 0 ≤ x) : 0 < k6_right2_tangent_reserve x := by
  let P : ℚ := (1245670337400 + x * (23780588262 + x * (181388345 + x * (691037 + x * (1315 + x * 1)))))
  let Q : ℚ := (655245360 + x * (7473174 + x * (28410 + x * 36)))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : k6_right2_tangent_reserve x = P / Q := by
    dsimp [k6_right2_tangent_reserve, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def k6_right2_cone_reserve (x : ℚ) : ℚ :=
  (((-1 : ℚ) * 3 * x) + (((x + 260) * (((-1 : ℚ) * 75 * x) + (((x + 261) * (x + 262) * (x + 263) * (x + 264) * (x + 265)) / ((144 * x) + 37464)) + (-19445 : ℚ))) / ((x + 264) * (x + 265))) + (((-1 : ℚ) * 7 * (x + 261) * (x + 262) * (x + 263)) / 768) + (-781 : ℚ) + ((((-1 : ℚ) * 20 * x) + ((5 * (x + 260) * (((-1 : ℚ) * 15 * x) + (((x + 261) * (x + 262) * (x + 263) * (x + 264) * (x + 265)) / ((720 * x) + 187320)) + (-3889 : ℚ))) / (x + 265)) + (-5205 : ℚ) + (((((x + 260) * (x + 261) * (x + 262) * (x + 263) * (x + 264) * (x + 265)) / ((144 * x) + 37464)) + (-120 : ℚ)) / (x + 265))) / (x + 264)))

theorem k6_right2_cone_reserve_pos (x : ℚ) (hx : 0 ≤ x) : 0 < k6_right2_cone_reserve x := by
  let P : ℚ := (17576946411309840 + x * (402464218014090 + x * (3838148104105 + x * (19514292307 + x * (55790561 + x * (85043 + x * 54))))))
  let Q : ℚ := (83871406080 + x * (956566272 + x * (3636480 + x * 4608)))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : k6_right2_cone_reserve x = P / Q := by
    dsimp [k6_right2_cone_reserve, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def k7_root_inside_available (x : ℚ) : ℚ :=
  ((((x + 260) * (x + 261) * (x + 262) * (x + 263) * (x + 264) * (x + 265) * (x + 266)) / ((35280 * x) + 9177840)) + (-4 : ℚ))

theorem k7_root_inside_available_pos (x : ℚ) (hx : 0 ≤ x) : 0 < k7_root_inside_available x := by
  let P : ℚ := (87016644535746240 + x * (2316166313164080 + x * (26421421384484 + x * (167442586024 + x * (636682235 + x * (1452535 + x * (1841 + x * 1)))))))
  let Q : ℚ := (9177840 + x * 35280)
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : k7_root_inside_available x = P / Q := by
    dsimp [k7_root_inside_available, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def k7_root_outside_available (x : ℚ) : ℚ :=
  (((-1 : ℚ) * 18 * x) + (((x + 261) * (x + 262) * (x + 263) * (x + 264) * (x + 265) * (x + 266)) / ((5040 * x) + 1311120)) + (-4666 : ℚ))

theorem k7_root_outside_available_pos (x : ℚ) (hx : 0 ≤ x) : 0 < k7_root_outside_available x := by
  let P : ℚ := (334673284515840 + x * (7621056387444 + x * (72308824204 + x * (365898735 + x * (1041475 + x * (1581 + x * 1))))))
  let Q : ℚ := (1311120 + x * 5040)
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : k7_root_outside_available x = P / Q := by
    dsimp [k7_root_outside_available, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def k7_left_alpha_available (x : ℚ) : ℚ :=
  (((-1 : ℚ) * x) + (-259 : ℚ) + (((((x + 260) * (x + 261) * (x + 262) * (x + 263) * (x + 264) * (x + 265) * (x + 266)) / ((5040 * x) + 1311120)) + (-28 : ℚ)) / (x + 266)))

theorem k7_left_alpha_available_pos (x : ℚ) (hx : 0 ≤ x) : 0 < k7_left_alpha_available x := by
  let P : ℚ := (87016554207444960 + x * (2316165277600320 + x * (26421417427364 + x * (167442580984 + x * (636682235 + x * (1452535 + x * (1841 + x * 1)))))))
  let Q : ℚ := (348757920 + x * (2651760 + x * 5040))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : k7_left_alpha_available x = P / Q := by
    dsimp [k7_left_alpha_available, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def k7_left_beta_nonnegative (x : ℚ) : ℚ :=
  (((-1 : ℚ) * 6 * x) + (((x + 260) * (((-1 : ℚ) * 18 * x) + (((x + 261) * (x + 262) * (x + 263) * (x + 264) * (x + 265) * (x + 266)) / ((5040 * x) + 1311120)) + (-4666 : ℚ))) / (x + 266)) + (-1548 : ℚ) + ((((-1 : ℚ) * 7 * x) + (-1821 : ℚ)) / (x + 266)))

theorem k7_left_beta_nonnegative_pos (x : ℚ) (hx : 0 ≤ x) : 0 < k7_left_beta_nonnegative x := by
  let P : ℚ := (87014511709308720 + x * (2316141729423600 + x * (26421326932724 + x * (167442465064 + x * (636682235 + x * (1452535 + x * (1841 + x * 1)))))))
  let Q : ℚ := (348757920 + x * (2651760 + x * 5040))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : k7_left_beta_nonnegative x = P / Q := by
    dsimp [k7_left_beta_nonnegative, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def k7_left_beta_available (x : ℚ) : ℚ :=
  ((((-1 : ℚ) * ((3 * x) + 781) * ((6 * x) + 1554)) / (x + 266)) + ((((-1 : ℚ) * 7 * x) + (-1821 : ℚ)) / (x + 266)) + ((((-1 : ℚ) * 108 * x) + (((x + 261) * (x + 262) * (x + 263) * (x + 264) * (x + 265) * (x + 266)) / ((840 * x) + 218520)) + (-27996 : ℚ)) / (x + 266)))

theorem k7_left_beta_available_pos (x : ℚ) (hx : 0 ≤ x) : 0 < k7_left_beta_available x := by
  let P : ℚ := (334407674548440 + x * (7617991117044 + x * (72297032644 + x * (365883615 + x * (1041475 + x * (1581 + x * 1))))))
  let Q : ℚ := (58126320 + x * (441960 + x * 840))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : k7_left_beta_available x = P / Q := by
    dsimp [k7_left_beta_available, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def k7_left_T_G_prefixes (x : ℚ) : ℚ :=
  ((((x + 260) * (x + 261) * (x + 262) * (x + 263) * (x + 264) * (x + 265)) / 720) + ((-1 : ℚ) * ((3 * x) + 781) * ((6 * x) + 1554)) + ((-1 : ℚ) * ((6 * x) + 1554) * ((6 * x) + 1555)) + (((-1 : ℚ) * ((6 * x) + 1555) * ((((x + 260) * (x + 261) * (x + 262) * (x + 263) * (x + 264) * (x + 265) * (x + 266)) / ((5040 * x) + 1311120)) + 28)) / (x + 266)))

theorem k7_left_T_G_prefixes_pos (x : ℚ) (hx : 0 ≤ x) : 0 < k7_left_T_G_prefixes x := by
  let P : ℚ := (23145161357716816320 + x * (703097491282001760 + x * (9344153017294264 + x * (70960864941748 + x * (336799788374 + x * (1023056545 + x * (1942241 + x * (2107 + x * 1))))))))
  let Q : ℚ := (348757920 + x * (2651760 + x * 5040))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : k7_left_T_G_prefixes x = P / Q := by
    dsimp [k7_left_T_G_prefixes, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def k7_left_T_G_A_prefix (x : ℚ) : ℚ :=
  (((-1 : ℚ) * 13 * x) + ((-1 : ℚ) * (x + 259) * ((6 * x) + 1555)) + ((7 * (x + 259) * ((((x + 260) * (x + 261) * (x + 262) * (x + 263) * (x + 264) * (x + 265) * (x + 266)) / ((35280 * x) + 9177840)) + (-4 : ℚ))) / (x + 266)) + (((x + 260) * (((-1 : ℚ) * 18 * x) + (((x + 261) * (x + 262) * (x + 263) * (x + 264) * (x + 265) * (x + 266)) / ((5040 * x) + 1311120)) + (-4666 : ℚ))) / (x + 266)) + (-3369 : ℚ) + ((((-1 : ℚ) * 7 * x) + (-1821 : ℚ)) / (x + 266)))

theorem k7_left_T_G_A_prefix_pos (x : ℚ) (hx : 0 ≤ x) : 0 < k7_left_T_G_A_prefix x := by
  let P : ℚ := (22624184350870922160 + x * (689217701833051680 + x * (9185723384233840 + x * (69956462014564 + x * (332979936884 + x * (1014341335 + x * (1931195 + x * (2101 + x * 1))))))))
  let Q : ℚ := (348757920 + x * (2651760 + x * 5040))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : k7_left_T_G_A_prefix x = P / Q := by
    dsimp [k7_left_T_G_A_prefix, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def k7_left_final_cofactor_prefix (x : ℚ) : ℚ :=
  (((-1 : ℚ) * 49 * x) + (((x + 260) * (((-1 : ℚ) * 18 * x) + (((x + 261) * (x + 262) * (x + 263) * (x + 264) * (x + 265) * (x + 266)) / ((5040 * x) + 1311120)) + (-4666 : ℚ))) / (x + 266)) + (-12699 : ℚ) + ((((-1 : ℚ) * 7 * x) + (-1821 : ℚ)) / (x + 266)))

theorem k7_left_final_cofactor_prefix_pos (x : ℚ) (hx : 0 ≤ x) : 0 < k7_left_final_cofactor_prefix x := by
  let P : ℚ := (87010622709742800 + x * (2316097163057280 + x * (26421156706004 + x * (167442248344 + x * (636682235 + x * (1452535 + x * (1841 + x * 1)))))))
  let Q : ℚ := (348757920 + x * (2651760 + x * 5040))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : k7_left_final_cofactor_prefix x = P / Q := by
    dsimp [k7_left_final_cofactor_prefix, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def k7_left_tangent_reserve (x : ℚ) : ℚ :=
  (((-1 : ℚ) * 2 * ((x + 258) ^ 2)) + (((x + 259) * ((((x + 260) * (x + 261) * (x + 262) * (x + 263) * (x + 264) * (x + 265) * (x + 266)) / ((35280 * x) + 9177840)) + (-4 : ℚ))) / (x + 266)))

theorem k7_left_tangent_reserve_pos (x : ℚ) (hx : 0 ≤ x) : 0 < k7_left_tangent_reserve x := by
  let P : ℚ := (22536985928647659840 + x * (686898729053491920 + x * (9159285716064476 + x * (69788977631100 + x * (332343214329 + x * (1012888800 + x * (1929354 + x * (2100 + x * 1))))))))
  let Q : ℚ := (2441305440 + x * (18562320 + x * 35280))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : k7_left_tangent_reserve x = P / Q := by
    dsimp [k7_left_tangent_reserve, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def k7_left_cone_reserve (x : ℚ) : ℚ :=
  (((-1 : ℚ) * 7 * x) + (((x + 260) * (((-1 : ℚ) * 18 * x) + (((x + 261) * (x + 262) * (x + 263) * (x + 264) * (x + 265) * (x + 266)) / ((5040 * x) + 1311120)) + (-4666 : ℚ))) / (x + 266)) + (-1807 : ℚ) + ((((-1 : ℚ) * 7 * x) + (-1821 : ℚ)) / (x + 266)) + (((((x + 260) * (x + 261) * (x + 262) * (x + 263) * (x + 264) * (x + 265) * (x + 266)) / ((5040 * x) + 1311120)) + (-28 : ℚ)) / (x + 266)) + (((-1 : ℚ) * (x + 260) * (x + 261) * (x + 262) * (x + 263) * (x + 264) * (x + 265)) / ((5760 * x) + 1491840)))

theorem k7_left_cone_reserve_pos (x : ℚ) (hx : 0 ≤ x) : 0 < k7_left_cone_reserve x := by
  let P : ℚ := (202135058813068335360 + x * (6163533277351619280 + x * (82222049836011932 + x * (626760871451068 + x * (2985995098121 + x * (9104378920 + x * (17349458 + x * (18892 + x * 9))))))))
  let Q : ℚ := (722626410240 + x * (8284510080 + x * (31656960 + x * 40320)))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : k7_left_cone_reserve x = P / Q := by
    dsimp [k7_left_cone_reserve, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def k7_right1_alpha_available (x : ℚ) : ℚ :=
  ((((x + 260) * (((-1 : ℚ) * 18 * x) + (((x + 261) * (x + 262) * (x + 263) * (x + 264) * (x + 265) * (x + 266)) / ((5040 * x) + 1311120)) + (-4666 : ℚ))) / (x + 266)) + (-6 : ℚ))

theorem k7_right1_alpha_available_pos (x : ℚ) (hx : 0 ≤ x) : 0 < k7_right1_alpha_available x := by
  let P : ℚ := (87015051881570880 + x * (2316147929340720 + x * (26421350650244 + x * (167442495304 + x * (636682235 + x * (1452535 + x * (1841 + x * 1)))))))
  let Q : ℚ := (348757920 + x * (2651760 + x * 5040))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : k7_right1_alpha_available x = P / Q := by
    dsimp [k7_right1_alpha_available, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def k7_right1_beta_nonnegative (x : ℚ) : ℚ :=
  (((-1 : ℚ) * 5 * x) + (-1295 : ℚ) + (((((x + 260) * (x + 261) * (x + 262) * (x + 263) * (x + 264) * (x + 265) * (x + 266)) / ((5040 * x) + 1311120)) + (-28 : ℚ)) / (x + 266)))

theorem k7_right1_beta_nonnegative_pos (x : ℚ) (hx : 0 ≤ x) : 0 < k7_right1_beta_nonnegative x := by
  let P : ℚ := (87016192894239840 + x * (2316161135345280 + x * (26421401598884 + x * (167442560824 + x * (636682235 + x * (1452535 + x * (1841 + x * 1)))))))
  let Q : ℚ := (348757920 + x * (2651760 + x * 5040))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : k7_right1_beta_nonnegative x = P / Q := by
    dsimp [k7_right1_beta_nonnegative, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def k7_right1_beta_available (x : ℚ) : ℚ :=
  ((((x + 259) * ((((x + 260) * (x + 261) * (x + 262) * (x + 263) * (x + 264) * (x + 265) * (x + 266)) / ((35280 * x) + 9177840)) + (-4 : ℚ))) / (x + 266)) + (((-1 : ℚ) * ((6 * x) + 1554) * ((15 * x) + 3884)) / (x + 266)))

theorem k7_right1_beta_available_pos (x : ℚ) (hx : 0 ≤ x) : 0 < k7_right1_beta_available x := by
  let P : ℚ := (22537255539738985920 + x * (686903078888643120 + x * (9159311981197916 + x * (69789047989500 + x * (332343284889 + x * (1012888800 + x * (1929354 + x * (2100 + x * 1))))))))
  let Q : ℚ := (2441305440 + x * (18562320 + x * 35280))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : k7_right1_beta_available x = P / Q := by
    dsimp [k7_right1_beta_available, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def k7_right1_early_prefixes (x : ℚ) : ℚ :=
  (((-1 : ℚ) * (6 + (((((x + 261) * (x + 262) * (x + 263) * (x + 264) * (x + 265) * (x + 266)) / ((840 * x) + 218520)) + 24) / (x + 266))) * (x + 260)) + (((x + 260) * (x + 261) * (x + 262) * (x + 263) * (x + 264) * (x + 265)) / 720) + (((-1 : ℚ) * (x + 260) * ((6 * x) + 1555) * ((((x + 261) * (x + 262) * (x + 263) * (x + 264) * (x + 265) * (x + 266)) / ((5040 * x) + 1311120)) + 4)) / (x + 266)) + ((-1 : ℚ) * ((6 * x) + 1554) * ((18 * x) + 4664)) + ((-1 : ℚ) * ((18 * x) + 4663) * ((18 * x) + 4664)))

theorem k7_right1_early_prefixes_pos (x : ℚ) (hx : 0 ≤ x) : 0 < k7_right1_early_prefixes x := by
  let P : ℚ := (22614212300912951040 + x * (689064897915713280 + x * (9184845376144960 + x * (69954219875524 + x * (332977789844 + x * (1014341335 + x * (1931195 + x * (2101 + x * 1))))))))
  let Q : ℚ := (348757920 + x * (2651760 + x * 5040))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : k7_right1_early_prefixes x = P / Q := by
    dsimp [k7_right1_early_prefixes, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def k7_right1_final_cone_prefix (x : ℚ) : ℚ :=
  (((-1 : ℚ) * 113 * x) + (-29279 : ℚ) + (((((x + 260) * (x + 261) * (x + 262) * (x + 263) * (x + 264) * (x + 265) * (x + 266)) / ((5040 * x) + 1311120)) + (-28 : ℚ)) / (x + 266)))

theorem k7_right1_final_cone_prefix_pos (x : ℚ) (hx : 0 ≤ x) : 0 < k7_right1_final_cone_prefix x := by
  let P : ℚ := (87006433252606560 + x * (2316049262638080 + x * (26420974169444 + x * (167442016504 + x * (636682235 + x * (1452535 + x * (1841 + x * 1)))))))
  let Q : ℚ := (348757920 + x * (2651760 + x * 5040))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : k7_right1_final_cone_prefix x = P / Q := by
    dsimp [k7_right1_final_cone_prefix, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def k7_right2_alpha_available (x : ℚ) : ℚ :=
  ((((x + 260) * (((-1 : ℚ) * 108 * x) + (((x + 261) * (x + 262) * (x + 263) * (x + 264) * (x + 265) * (x + 266)) / ((840 * x) + 218520)) + (-27996 : ℚ))) / ((x + 265) * (x + 266))) + (-5 : ℚ))

theorem k7_right2_alpha_available_pos (x : ℚ) (hx : 0 ≤ x) : 0 < k7_right2_alpha_available x := by
  let P : ℚ := (87014976956744400 + x * (2316147069022680 + x * (26421347357684 + x * (167442491104 + x * (636682235 + x * (1452535 + x * (1841 + x * 1)))))))
  let Q : ℚ := (15403474800 + x * (175245720 + x * (664560 + x * 840)))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : k7_right2_alpha_available x = P / Q := by
    dsimp [k7_right2_alpha_available, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def k7_right2_beta_nonnegative (x : ℚ) : ℚ :=
  (((-1 : ℚ) * 4 * x) + (-1036 : ℚ) + ((((-1 : ℚ) * 30 * x) + ((6 * (x + 260) * (((-1 : ℚ) * 18 * x) + (((x + 261) * (x + 262) * (x + 263) * (x + 264) * (x + 265) * (x + 266)) / ((5040 * x) + 1311120)) + (-4666 : ℚ))) / (x + 266)) + (-7806 : ℚ) + (((((x + 260) * (x + 261) * (x + 262) * (x + 263) * (x + 264) * (x + 265) * (x + 266)) / ((840 * x) + 218520)) + (-168 : ℚ)) / (x + 266))) / (x + 265)))

theorem k7_right2_beta_nonnegative_pos (x : ℚ) (hx : 0 ≤ x) : 0 < k7_right2_beta_nonnegative x := by
  let P : ℚ := (87007643387958960 + x * (2316032948110440 + x * (26420681391044 + x * (167440763824 + x * (636680555 + x * (1452535 + x * (1841 + x * 1)))))))
  let Q : ℚ := (7701737400 + x * (87622860 + x * (332280 + x * 420)))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : k7_right2_beta_nonnegative x = P / Q := by
    dsimp [k7_right2_beta_nonnegative, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def k7_right2_beta_available (x : ℚ) : ℚ :=
  ((((x + 259) * (((-1 : ℚ) * 5 * x) + (((x + 260) * (((-1 : ℚ) * 18 * x) + (((x + 261) * (x + 262) * (x + 263) * (x + 264) * (x + 265) * (x + 266)) / ((5040 * x) + 1311120)) + (-4666 : ℚ))) / (x + 266)) + (-1301 : ℚ) + (((((x + 260) * (x + 261) * (x + 262) * (x + 263) * (x + 264) * (x + 265) * (x + 266)) / ((5040 * x) + 1311120)) + (-28 : ℚ)) / (x + 266)))) / (x + 265)) + ((((-1 : ℚ) * 108 * x) + (-27972 : ℚ)) / (x + 265)))

theorem k7_right2_beta_available_pos (x : ℚ) (hx : 0 ≤ x) : 0 < k7_right2_beta_available x := by
  let P : ℚ := (22537041320739219120 + x * (686899590344299320 + x * (9159290734920596 + x * (69788990620980 + x * (332343226929 + x * (1012888800 + x * (1929354 + x * (2100 + x * 1))))))))
  let Q : ℚ := (46210424400 + x * (525737160 + x * (1993680 + x * 2520)))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : k7_right2_beta_available x = P / Q := by
    dsimp [k7_right2_beta_available, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def k7_right2_early_prefixes (x : ℚ) : ℚ :=
  (((-1 : ℚ) * 108 * x) + (((-1 : ℚ) * (6 + (((((x + 261) * (x + 262) * (x + 263) * (x + 264) * (x + 265) * (x + 266)) / ((840 * x) + 218520)) + 24) / (x + 266))) * (x + 260) * ((5 * x) + 1296)) / (x + 265)) + (((x + 260) * (x + 261) * (x + 262) * (x + 263) * (x + 264)) / 120) + ((-1 : ℚ) * (x + 260) * (((30 + (((((x + 261) * (x + 262) * (x + 263) * (x + 264) * (x + 265) * (x + 266)) / ((168 * x) + 43704)) + 120) / (x + 266))) / (x + 265)) + 5)) + ((-1 : ℚ) * ((5 * x) + 1295) * ((5 * x) + 1296)) + (-27972 : ℚ))

theorem k7_right2_early_prefixes_pos (x : ℚ) (hx : 0 ≤ x) : 0 < k7_right2_early_prefixes x := by
  let P : ℚ := (22611116291242723200 + x * (688968703350762480 + x * (9183825663378640 + x * (69949230521224 + x * (332966158964 + x * (1014330835 + x * (1931195 + x * (2101 + x * 1))))))))
  let Q : ℚ := (7701737400 + x * (87622860 + x * (332280 + x * 420)))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : k7_right2_early_prefixes x = P / Q := by
    dsimp [k7_right2_early_prefixes, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def k7_right2_final_cone_prefix (x : ℚ) : ℚ :=
  (((-1 : ℚ) * 29 * x) + (-7516 : ℚ) + ((((-1 : ℚ) * 30 * x) + ((6 * (x + 260) * (((-1 : ℚ) * 18 * x) + (((x + 261) * (x + 262) * (x + 263) * (x + 264) * (x + 265) * (x + 266)) / ((5040 * x) + 1311120)) + (-4666 : ℚ))) / (x + 266)) + (-7806 : ℚ) + (((((x + 260) * (x + 261) * (x + 262) * (x + 263) * (x + 264) * (x + 265) * (x + 266)) / ((840 * x) + 218520)) + (-168 : ℚ)) / (x + 266))) / (x + 265)))

theorem k7_right2_final_cone_prefix_pos (x : ℚ) (hx : 0 ≤ x) : 0 < k7_right2_final_cone_prefix x := by
  let P : ℚ := (86957736129606960 + x * (2315272608542640 + x * (26416337645144 + x * (167429735224 + x * (636670055 + x * (1452535 + x * (1841 + x * 1)))))))
  let Q : ℚ := (7701737400 + x * (87622860 + x * (332280 + x * 420)))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : k7_right2_final_cone_prefix x = P / Q := by
    dsimp [k7_right2_final_cone_prefix, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def k7_right2_tangent_reserve (x : ℚ) : ℚ :=
  ((-32 : ℚ) + ((((-1 : ℚ) * 540 * x) + (((x + 261) * (x + 262) * (x + 263) * (x + 264) * (x + 265) * (x + 266)) / ((168 * x) + 43704)) + (-139980 : ℚ)) / ((x + 265) * (x + 266))))

theorem k7_right2_tangent_reserve_pos (x : ℚ) (hx : 0 ≤ x) : 0 < k7_right2_tangent_reserve x := by
  let P : ℚ := (334574702277120 + x * (7619934814836 + x * (72304571020 + x * (365893359 + x * (1041475 + x * (1581 + x * 1))))))
  let Q : ℚ := (3080694960 + x * (35049144 + x * (132912 + x * 168)))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : k7_right2_tangent_reserve x = P / Q := by
    dsimp [k7_right2_tangent_reserve, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def k7_right2_cone_reserve (x : ℚ) : ℚ :=
  (((-1 : ℚ) * 4 * x) + (((x + 260) * (((-1 : ℚ) * 108 * x) + (((x + 261) * (x + 262) * (x + 263) * (x + 264) * (x + 265) * (x + 266)) / ((840 * x) + 218520)) + (-27996 : ℚ))) / ((x + 265) * (x + 266))) + (((-1 : ℚ) * 7 * (x + 261) * (x + 262) * (x + 263) * (x + 264)) / 4800) + (-1041 : ℚ) + ((((-1 : ℚ) * 30 * x) + ((6 * (x + 260) * (((-1 : ℚ) * 18 * x) + (((x + 261) * (x + 262) * (x + 263) * (x + 264) * (x + 265) * (x + 266)) / ((5040 * x) + 1311120)) + (-4666 : ℚ))) / (x + 266)) + (-7806 : ℚ) + (((((x + 260) * (x + 261) * (x + 262) * (x + 263) * (x + 264) * (x + 265) * (x + 266)) / ((840 * x) + 218520)) + (-168 : ℚ)) / (x + 266))) / (x + 265)))

theorem k7_right2_cone_reserve_pos (x : ℚ) (hx : 0 ≤ x) : 0 < k7_right2_cone_reserve x := by
  let P : ℚ := (6175052209440658080 + x * (164383021533257892 + x * (1875352595346696 + x * (11885712743759 + x * (45197013960 + x * (103118918 + x * (130704 + x * 71)))))))
  let Q : ℚ := (616138992000 + x * (7009828800 + x * (26582400 + x * 33600)))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : k7_right2_cone_reserve x = P / Q := by
    dsimp [k7_right2_cone_reserve, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

end BDD.GeneralDegree.UniformRoot.SharpMargins

end
