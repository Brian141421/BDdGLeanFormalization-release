module

public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-! # Shifted rational degree-five margins -/

@[expose] public section

namespace BDD.GeneralDegree.DegreeFive.SharpMargins

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def root_ordinary_inside_positive (x : ℚ) : ℚ :=
  ((-3 : ℚ) + (((200 + x) * (201 + x) * (202 + x) * (203 + x) * (204 + x)) / (120120 + (600 * x))))

theorem root_ordinary_inside_positive_pos (x : ℚ) (hx : 0 ≤ x) : 0 < root_ordinary_inside_positive x := by
  let P : ℚ := (336281644440 + x * (8324218224 + x * (82421050 + x * (408035 + x * (1010 + x * 1)))))
  let Q : ℚ := (120120 + x * 600)
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : root_ordinary_inside_positive x = P / Q := by
    dsimp [root_ordinary_inside_positive, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def root_ordinary_outside_positive (x : ℚ) : ℚ :=
  ((-2389 : ℚ) + ((-12 : ℚ) * x) + (((201 + x) * (202 + x) * (203 + x) * (204 + x)) / (24024 + (120 * x))))

theorem root_ordinary_outside_positive_pos (x : ℚ) (hx : 0 ≤ x) : 0 < root_ordinary_outside_positive x := by
  let P : ℚ := (1624016688 + x * (32639082 + x * (244595 + x * (810 + x * 1))))
  let Q : ℚ := (24024 + x * 120)
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : root_ordinary_outside_positive x = P / Q := by
    dsimp [root_ordinary_outside_positive, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def left1_alpha_available (x : ℚ) : ℚ :=
  ((-199 : ℚ) + ((-1 : ℚ) * x) + (((-15 : ℚ) + (((200 + x) * (201 + x) * (202 + x) * (203 + x) * (204 + x)) / (24024 + (120 * x)))) / (204 + x)))

theorem left1_alpha_available_pos (x : ℚ) (hx : 0 ≤ x) : 0 < left1_alpha_available x := by
  let P : ℚ := (335306366136 + x * (8309665032 + x * (82348666 + x * (407915 + x * (1010 + x * 1)))))
  let Q : ℚ := (4900896 + x * (48504 + x * 120))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : left1_alpha_available x = P / Q := by
    dsimp [left1_alpha_available, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def left1_beta_nonnegative (x : ℚ) : ℚ :=
  ((-792 : ℚ) + ((-4 : ℚ) * x) + (((-1001 : ℚ) + ((-5 : ℚ) * x)) / (204 + x)) + (((-8756 : ℚ) + ((-44 : ℚ) * x)) / (204 + x)) + (((200 + x) * ((-2389 : ℚ) + ((-12 : ℚ) * x) + (((201 + x) * (202 + x) * (203 + x) * (204 + x)) / (24024 + (120 * x))))) / (204 + x)))

theorem left1_beta_nonnegative_pos (x : ℚ) (hx : 0 ≤ x) : 0 < left1_beta_nonnegative x := by
  let P : ℚ := (320687425800 + x * (8091466320 + x * (81263146 + x * (406115 + x * (1010 + x * 1)))))
  let Q : ℚ := (4900896 + x * (48504 + x * 120))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : left1_beta_nonnegative x = P / Q := by
    dsimp [left1_beta_nonnegative, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def left1_beta_available (x : ℚ) : ℚ :=
  ((((-9556 : ℚ) + ((-48 : ℚ) * x) + (((201 + x) * (202 + x) * (203 + x) * (204 + x)) / (6006 + (30 * x)))) / (204 + x)) + (((-1001 : ℚ) + ((-5 : ℚ) * x)) / (204 + x)))

theorem left1_beta_available_pos (x : ℚ) (hx : 0 ≤ x) : 0 < left1_beta_available x := by
  let P : ℚ := (1618004682 + x * (32579022 + x * (244445 + x * (810 + x * 1))))
  let Q : ℚ := (1225224 + x * (12126 + x * 30))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : left1_beta_available x = P / Q := by
    dsimp [left1_beta_available, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def left1_T_prefix (x : ℚ) : ℚ :=
  (((-1 : ℚ) * (796 + (4 * x)) * (797 + (4 * x))) + (((-1 : ℚ) * (10 + (((200 + x) * (201 + x) * (202 + x) * (203 + x) * (204 + x)) / (24024 + (120 * x)))) * (797 + (4 * x))) / (204 + x)) + (((200 + x) * (201 + x) * (202 + x) * (203 + x)) / 24))

theorem left1_T_prefix_pos (x : ℚ) (hx : 0 ≤ x) : 0 < left1_T_prefix x := by
  let P : ℚ := (65492150274768 + x * (1972420943376 + x * (24674498160 + x * (164119486 + x * (612155 + x * (1214 + x * 1))))))
  let Q : ℚ := (4900896 + x * (48504 + x * 120))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : left1_T_prefix x = P / Q := by
    dsimp [left1_T_prefix, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def left1_T_A_prefix (x : ℚ) : ℚ :=
  ((-1793 : ℚ) + ((-9 : ℚ) * x) + (((-1001 : ℚ) + ((-5 : ℚ) * x)) / (204 + x)) + (((-8756 : ℚ) + ((-44 : ℚ) * x)) / (204 + x)) + ((-1 : ℚ) * (199 + x) * (797 + (4 * x))) + (((200 + x) * ((-2389 : ℚ) + ((-12 : ℚ) * x) + (((201 + x) * (202 + x) * (203 + x) * (204 + x)) / (24024 + (120 * x))))) / (204 + x)) + ((5 * ((-3 : ℚ) + (((200 + x) * (201 + x) * (202 + x) * (203 + x) * (204 + x)) / (120120 + (600 * x)))) * (199 + x)) / (204 + x)))

theorem left1_T_A_prefix_pos (x : ℚ) (hx : 0 ≤ x) : 0 < left1_T_A_prefix x := by
  let P : ℚ := (66458532064176 + x * (1985319473112 + x * (24691004864 + x * (163640354 + x * (609555 + x * (1210 + x * 1))))))
  let Q : ℚ := (4900896 + x * (48504 + x * 120))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : left1_T_A_prefix x = P / Q := by
    dsimp [left1_T_A_prefix, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def left1_final_prefixes (x : ℚ) : ℚ :=
  ((-4981 : ℚ) + ((-25 : ℚ) * x) + (((-1001 : ℚ) + ((-5 : ℚ) * x)) / (204 + x)) + (((-8756 : ℚ) + ((-44 : ℚ) * x)) / (204 + x)) + (((200 + x) * ((-2389 : ℚ) + ((-12 : ℚ) * x) + (((201 + x) * (202 + x) * (203 + x) * (204 + x)) / (24024 + (120 * x))))) / (204 + x)))

theorem left1_final_prefixes_pos (x : ℚ) (hx : 0 ≤ x) : 0 < left1_final_prefixes x := by
  let P : ℚ := (300157572456 + x * (7785364248 + x * (79741882 + x * (403595 + x * (1010 + x * 1)))))
  let Q : ℚ := (4900896 + x * (48504 + x * 120))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : left1_final_prefixes x = P / Q := by
    dsimp [left1_final_prefixes, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def left2_alpha_available (x : ℚ) : ℚ :=
  ((-198 : ℚ) + ((-1 : ℚ) * x) + ((5 * ((-3 : ℚ) + (((200 + x) * (201 + x) * (202 + x) * (203 + x) * (204 + x)) / (120120 + (600 * x)))) * (199 + x)) / ((203 + x) * (204 + x))))

theorem left2_alpha_available_pos (x : ℚ) (hx : 0 ≤ x) : 0 < left2_alpha_available x := by
  let P : ℚ := (66723060629736 + x * (1988886241944 + x * (24696832894 + x * (163523391 + x * (608905 + x * (1209 + x * 1))))))
  let Q : ℚ := (994881888 + x * (14747208 + x * (72864 + x * 120)))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : left2_alpha_available x = P / Q := by
    dsimp [left2_alpha_available, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def left2_beta_nonnegative (x : ℚ) : ℚ :=
  ((-788 : ℚ) + ((-4 : ℚ) * x) + (((199 + x) * ((-991 : ℚ) + ((-5 : ℚ) * x) + (((-15 : ℚ) + (((200 + x) * (201 + x) * (202 + x) * (203 + x) * (204 + x)) / (24024 + (120 * x)))) / (204 + x)) + (((-1001 : ℚ) + ((-5 : ℚ) * x)) / (204 + x)) + (((-8756 : ℚ) + ((-44 : ℚ) * x)) / (204 + x)) + (((200 + x) * ((-2389 : ℚ) + ((-12 : ℚ) * x) + (((201 + x) * (202 + x) * (203 + x) * (204 + x)) / (24024 + (120 * x))))) / (204 + x)))) / (203 + x)))

theorem left2_beta_nonnegative_pos (x : ℚ) (hx : 0 ≤ x) : 0 < left2_beta_nonnegative x := by
  let P : ℚ := (64879398833760 + x * (1952109301764 + x * (24421738138 + x * (162608883 + x * (607765 + x * (1209 + x * 1))))))
  let Q : ℚ := (497440944 + x * (7373604 + x * (36432 + x * 60)))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : left2_beta_nonnegative x = P / Q := by
    dsimp [left2_beta_nonnegative, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def left2_beta_available (x : ℚ) : ℚ :=
  (((-3964 : ℚ) + ((-20 : ℚ) * x) + ((-1 : ℚ) * (199 + x) * (2388 + (12 * x))) + (((-4004 : ℚ) + ((-20 : ℚ) * x)) / (204 + x)) + (((-35024 : ℚ) + ((-176 : ℚ) * x)) / (204 + x)) + (((-60 : ℚ) + (((200 + x) * (201 + x) * (202 + x) * (203 + x) * (204 + x)) / (6006 + (30 * x)))) / (204 + x)) + ((4 * (200 + x) * ((-2389 : ℚ) + ((-12 : ℚ) * x) + (((201 + x) * (202 + x) * (203 + x) * (204 + x)) / (24024 + (120 * x))))) / (204 + x))) / (203 + x))

theorem left2_beta_available_pos (x : ℚ) (hx : 0 ≤ x) : 0 < left2_beta_available x := by
  let P : ℚ := (36876322224 + x * (2393520408 + x * (38369494 + x * (262619 + x * (830 + x * 1)))))
  let Q : ℚ := (124360236 + x * (1843401 + x * (9108 + x * 15)))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : left2_beta_available x = P / Q := by
    dsimp [left2_beta_available, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def pure_left_tangent_reserve (x : ℚ) : ℚ :=
  (((-2 : ℚ) * ((197 + x) ^ 2)) + ((((-3 : ℚ) + (((200 + x) * (201 + x) * (202 + x) * (203 + x) * (204 + x)) / (120120 + (600 * x)))) * (198 + x) * (199 + x)) / ((203 + x) * (204 + x))))

theorem pure_left_tangent_reserve_pos (x : ℚ) (hx : 0 ≤ x) : 0 < pure_left_tangent_reserve x := by
  let P : ℚ := (12864065642310960 + x * (451851580713288 + x * (6792219883308 + x * (56641643104 + x * (283005525 + x * (847207 + x * (1407 + x * 1)))))))
  let Q : ℚ := (4974409440 + x * (73736040 + x * (364320 + x * 600)))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : pure_left_tangent_reserve x = P / Q := by
    dsimp [pure_left_tangent_reserve, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def pure_left_cone_reserve (x : ℚ) : ℚ :=
  ((-986 : ℚ) + ((-5 : ℚ) * x) + (((199 + x) * ((-991 : ℚ) + ((-5 : ℚ) * x) + (((-15 : ℚ) + (((200 + x) * (201 + x) * (202 + x) * (203 + x) * (204 + x)) / (24024 + (120 * x)))) / (204 + x)) + (((-1001 : ℚ) + ((-5 : ℚ) * x)) / (204 + x)) + (((-8756 : ℚ) + ((-44 : ℚ) * x)) / (204 + x)) + (((200 + x) * ((-2389 : ℚ) + ((-12 : ℚ) * x) + (((201 + x) * (202 + x) * (203 + x) * (204 + x)) / (24024 + (120 * x))))) / (204 + x)))) / (203 + x)) + ((5 * ((-3 : ℚ) + (((200 + x) * (201 + x) * (202 + x) * (203 + x) * (204 + x)) / (120120 + (600 * x)))) * (199 + x)) / ((203 + x) * (204 + x))) + (((-7 : ℚ) * (199 + x) * (200 + x) * (201 + x) * (202 + x)) / (190080 + (960 * x))))

theorem pure_left_cone_reserve_pos (x : ℚ) (hx : 0 ≤ x) : 0 < pure_left_cone_reserve x := by
  let P : ℚ := (1087227044195181120 + x * (38226898405037448 + x * (575160234929302 + x * (4800546571045 + x * (24005032780 + x * (71915902 + x * (119518 + x * 85)))))))
  let Q : ℚ := (7879464552960 + x * (156593162880 + x * (1166971200 + x * (3864960 + x * 4800))))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : pure_left_cone_reserve x = P / Q := by
    dsimp [pure_left_cone_reserve, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def left2_T_G_prefixes (x : ℚ) : ℚ :=
  (((-1 : ℚ) * (199 + x) * (2388 + (12 * x))) + ((-1 : ℚ) * (792 + (4 * x)) * (793 + (4 * x))) + (((-1 : ℚ) * (793 + (4 * x)) * (995 + (5 * x) + ((5 * (2 + (((200 + x) * (201 + x) * (202 + x) * (203 + x) * (204 + x)) / (120120 + (600 * x)))) * (199 + x)) / (204 + x)))) / (203 + x)) + (((199 + x) * (200 + x) * (201 + x) * (202 + x)) / 24))

theorem left2_T_G_prefixes_pos (x : ℚ) (hx : 0 ≤ x) : 0 < left2_T_G_prefixes x := by
  let P : ℚ := (12817858501842576 + x * (454015881362136 + x * (6863055545464 + x * (57401773606 + x * (286920703 + x * (857137 + x * (1417 + x * 1)))))))
  let Q : ℚ := (994881888 + x * (14747208 + x * (72864 + x * 120)))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : left2_T_G_prefixes x = P / Q := by
    dsimp [left2_T_G_prefixes, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def left2_T_G_A_prefix (x : ℚ) : ℚ :=
  ((-788 : ℚ) + ((-4 : ℚ) * x) + ((-1 : ℚ) * (198 + x) * (793 + (4 * x))) + (((199 + x) * ((-991 : ℚ) + ((-5 : ℚ) * x) + (((-15 : ℚ) + (((200 + x) * (201 + x) * (202 + x) * (203 + x) * (204 + x)) / (24024 + (120 * x)))) / (204 + x)) + (((-1001 : ℚ) + ((-5 : ℚ) * x)) / (204 + x)) + (((-8756 : ℚ) + ((-44 : ℚ) * x)) / (204 + x)) + (((200 + x) * ((-2389 : ℚ) + ((-12 : ℚ) * x) + (((201 + x) * (202 + x) * (203 + x) * (204 + x)) / (24024 + (120 * x))))) / (204 + x)))) / (203 + x)) + ((5 * ((-3 : ℚ) + (((200 + x) * (201 + x) * (202 + x) * (203 + x) * (204 + x)) / (120120 + (600 * x)))) * (198 + x) * (199 + x)) / ((203 + x) * (204 + x))))

theorem left2_T_G_A_prefix_pos (x : ℚ) (hx : 0 ≤ x) : 0 < left2_T_G_A_prefix x := by
  let P : ℚ := (13223717767129968 + x * (461506471998864 + x * (6898599447416 + x * (57254667958 + x * (284940839 + x * (850345 + x * (1409 + x * 1)))))))
  let Q : ℚ := (994881888 + x * (14747208 + x * (72864 + x * 120)))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : left2_T_G_A_prefix x = P / Q := by
    dsimp [left2_T_G_A_prefix, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def left2_final_prefix (x : ℚ) : ℚ :=
  ((-3960 : ℚ) + ((-20 : ℚ) * x) + (((199 + x) * ((-991 : ℚ) + ((-5 : ℚ) * x) + (((-15 : ℚ) + (((200 + x) * (201 + x) * (202 + x) * (203 + x) * (204 + x)) / (24024 + (120 * x)))) / (204 + x)) + (((-1001 : ℚ) + ((-5 : ℚ) * x)) / (204 + x)) + (((-8756 : ℚ) + ((-44 : ℚ) * x)) / (204 + x)) + (((200 + x) * ((-2389 : ℚ) + ((-12 : ℚ) * x) + (((201 + x) * (202 + x) * (203 + x) * (204 + x)) / (24024 + (120 * x))))) / (204 + x)))) / (203 + x)))

theorem left2_final_prefix_pos (x : ℚ) (hx : 0 ≤ x) : 0 < left2_final_prefix x := by
  let P : ℚ := (63301516159392 + x * (1920761174772 + x * (24188198170 + x * (161835651 + x * (606805 + x * (1209 + x * 1))))))
  let Q : ℚ := (497440944 + x * (7373604 + x * (36432 + x * 60)))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : left2_final_prefix x = P / Q := by
    dsimp [left2_final_prefix, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def right1_alpha_available (x : ℚ) : ℚ :=
  ((-4 : ℚ) + (((200 + x) * ((-2389 : ℚ) + ((-12 : ℚ) * x) + (((201 + x) * (202 + x) * (203 + x) * (204 + x)) / (24024 + (120 * x))))) / (204 + x)))

theorem right1_alpha_available_pos (x : ℚ) (hx : 0 ≤ x) : 0 < right1_alpha_available x := by
  let P : ℚ := (324783734016 + x * (8151639072 + x * (81557602 + x * (406595 + x * (1010 + x * 1)))))
  let Q : ℚ := (4900896 + x * (48504 + x * 120))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : right1_alpha_available x = P / Q := by
    dsimp [right1_alpha_available, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def right1_beta_nonnegative (x : ℚ) : ℚ :=
  ((-597 : ℚ) + ((-3 : ℚ) * x) + (((-15 : ℚ) + (((200 + x) * (201 + x) * (202 + x) * (203 + x) * (204 + x)) / (24024 + (120 * x)))) / (204 + x)))

theorem right1_beta_nonnegative_pos (x : ℚ) (hx : 0 ≤ x) : 0 < right1_beta_nonnegative x := by
  let P : ℚ := (333355809528 + x * (8280558648 + x * (82203898 + x * (407675 + x * (1010 + x * 1)))))
  let Q : ℚ := (4900896 + x * (48504 + x * 120))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : right1_beta_nonnegative x = P / Q := by
    dsimp [right1_beta_nonnegative, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def right1_beta_available (x : ℚ) : ℚ :=
  (((((-3 : ℚ) + (((200 + x) * (201 + x) * (202 + x) * (203 + x) * (204 + x)) / (120120 + (600 * x)))) * (199 + x)) + ((-1 : ℚ) * (796 + (4 * x)) * (1790 + (9 * x)))) / (204 + x))

theorem right1_beta_available_pos (x : ℚ) (hx : 0 ≤ x) : 0 < right1_beta_available x := by
  let P : ℚ := (66748895462760 + x * (1990225568136 + x * (24713088454 + x * (163598415 + x * (609025 + x * (1209 + x * 1))))))
  let Q : ℚ := (24504480 + x * (242520 + x * 600))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : right1_beta_available x = P / Q := by
    dsimp [right1_beta_available, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def right1_all_early_prefixes (x : ℚ) : ℚ :=
  (((-1 : ℚ) * (2 + (((201 + x) * (202 + x) * (203 + x) * (204 + x)) / (24024 + (120 * x)))) * (797 + (4 * x))) + ((-1 : ℚ) * (4 + ((8 + (((201 + x) * (202 + x) * (203 + x) * (204 + x)) / (6006 + (30 * x)))) / (204 + x))) * (200 + x)) + ((-1 : ℚ) * (796 + (4 * x)) * (2390 + (12 * x))) + ((-1 : ℚ) * (2389 + (12 * x)) * (2390 + (12 * x))) + (((200 + x) * (201 + x) * (202 + x) * (203 + x)) / 24))

theorem right1_all_early_prefixes_pos (x : ℚ) (hx : 0 ≤ x) : 0 < right1_all_early_prefixes x := by
  let P : ℚ := (24577939133664 + x * (1124219512536 + x * (17928729484 + x * (139019802 + x * (570847 + x * (1194 + x * 1))))))
  let Q : ℚ := (4900896 + x * (48504 + x * 120))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : right1_all_early_prefixes x = P / Q := by
    dsimp [right1_all_early_prefixes, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def right1_final_cone_prefix (x : ℚ) : ℚ :=
  ((-10157 : ℚ) + ((-51 : ℚ) * x) + (((-15 : ℚ) + (((200 + x) * (201 + x) * (202 + x) * (203 + x) * (204 + x)) / (24024 + (120 * x)))) / (204 + x)))

theorem right1_final_cone_prefix_pos (x : ℚ) (hx : 0 ≤ x) : 0 < right1_final_cone_prefix x := by
  let P : ℚ := (286503243768 + x * (7581617400 + x * (78728506 + x * (401915 + x * (1010 + x * 1)))))
  let Q : ℚ := (4900896 + x * (48504 + x * 120))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : right1_final_cone_prefix x = P / Q := by
    dsimp [right1_final_cone_prefix, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def terminal_epsilon_available (x : ℚ) : ℚ :=
  ((-1 : ℚ) + (((-9556 : ℚ) + ((-48 : ℚ) * x) + (((201 + x) * (202 + x) * (203 + x) * (204 + x)) / (6006 + (30 * x)))) / (204 + x)))

theorem terminal_epsilon_available_pos (x : ℚ) (hx : 0 ≤ x) : 0 < terminal_epsilon_available x := by
  let P : ℚ := (1622791464 + x * (32626956 + x * (244565 + x * (810 + x * 1))))
  let Q : ℚ := (1225224 + x * (12126 + x * 30))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : terminal_epsilon_available x = P / Q := by
    dsimp [terminal_epsilon_available, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def terminal_beta_nonnegative (x : ℚ) : ℚ :=
  (((-410 : ℚ) / 3) + (((-2 : ℚ) * x) / 3) + (((-8 : ℚ) + (((-1 : ℚ) * (201 + x) * (202 + x) * (203 + x) * (204 + x)) / (6006 + (30 * x)))) / (204 + x)) + (((201 + x) * (202 + x)) / 6))

theorem terminal_beta_nonnegative_pos (x : ℚ) (hx : 0 ≤ x) : 0 < terminal_beta_nonnegative x := by
  let P : ℚ := (3221092728 + x * (64331264 + x * (481729 + x * (1603 + x * 2))))
  let Q : ℚ := (612612 + x * (6063 + x * 15))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : terminal_beta_nonnegative x = P / Q := by
    dsimp [terminal_beta_nonnegative, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def terminal_beta_available (x : ℚ) : ℚ :=
  ((-601 : ℚ) + ((-3 : ℚ) * x) + (((-15 : ℚ) + (((200 + x) * (201 + x) * (202 + x) * (203 + x) * (204 + x)) / (24024 + (120 * x)))) / (204 + x)) + (((-9556 : ℚ) + ((-48 : ℚ) * x) + (((201 + x) * (202 + x) * (203 + x) * (204 + x)) / (6006 + (30 * x)))) / (204 + x)) + (((-1 : ℚ) * (201 + x) * (202 + x)) / 6) + (((200 + x) * ((-2389 : ℚ) + ((-12 : ℚ) * x) + (((201 + x) * (202 + x) * (203 + x) * (204 + x)) / (24024 + (120 * x))))) / (204 + x)))

theorem terminal_beta_available_pos (x : ℚ) (hx : 0 ≤ x) : 0 < terminal_beta_available x := by
  let P : ℚ := (315735623532 + x * (7952675316 + x * (79926586 + x * (400683 + x * (1002 + x * 1)))))
  let Q : ℚ := (2450448 + x * (24252 + x * 60))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : terminal_beta_available x = P / Q := by
    dsimp [terminal_beta_available, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def terminal_all_early_prefixes (x : ℚ) : ℚ :=
  ((-9752 : ℚ) + ((-1 : ℚ) * ((598 + (3 * x)) ^ 2)) + ((-49 : ℚ) * x) + ((-1 : ℚ) * (4 + ((8 + (((201 + x) * (202 + x) * (203 + x) * (204 + x)) / (6006 + (30 * x)))) / (204 + x))) * (598 + (3 * x))) + (((200 + x) * (201 + x) * (202 + x)) / 6))

theorem terminal_all_early_prefixes_pos (x : ℚ) (hx : 0 ≤ x) : 0 < terminal_all_early_prefixes x := by
  let P : ℚ := (99841055496 + x * (3650167674 + x * (47773612 + x * (293894 + x * (869 + x * 1)))))
  let Q : ℚ := (612612 + x * (6063 + x * 15))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : terminal_all_early_prefixes x = P / Q := by
    dsimp [terminal_all_early_prefixes, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

def terminal_final_cone_prefix (x : ℚ) : ℚ :=
  (((-5792 : ℚ) / 3) + (((-29 : ℚ) * x) / 3) + (((-8 : ℚ) + (((-1 : ℚ) * (201 + x) * (202 + x) * (203 + x) * (204 + x)) / (6006 + (30 * x)))) / (204 + x)) + (((201 + x) * (202 + x)) / 6))

theorem terminal_final_cone_prefix_pos (x : ℚ) (hx : 0 ≤ x) : 0 < terminal_final_cone_prefix x := by
  let P : ℚ := (2122066800 + x * (47940734 + x * (400252 + x * (1468 + x * 2))))
  let Q : ℚ := (612612 + x * (6063 + x * 15))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : terminal_final_cone_prefix x = P / Q := by
    dsimp [terminal_final_cone_prefix, P, Q]
    field_simp (disch := positivity); ring
  rw [he]
  exact div_pos hP hQ

end BDD.GeneralDegree.DegreeFive.SharpMargins

end
