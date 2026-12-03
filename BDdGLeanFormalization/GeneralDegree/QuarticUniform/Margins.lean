module

public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-! # Exact quartic count inequalities. The margins are positive from height 5000 onward. -/
namespace BDD.GeneralDegree.QuarticUniform.Margins
@[expose] public section

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def capLroot (d : ℚ) : ℚ := d*(d+1)*(d+2)*(d+3)/24

def capRroot (d : ℚ) : ℚ := (d+1)*(d+2)*(d+3)/6

def capRleft1 (d : ℚ) : ℚ := d*(d+1)*(d+2)/6

def capRleft2 (d : ℚ) : ℚ := (d-1)*d*(d+1)/6

def capFunnel (d : ℚ) : ℚ := (d-2)*(d-1)*d*(d+1)/24

def capSquare (d : ℚ) : ℚ := (d+1)*(d+2)/2

def a0 (d : ℚ) : ℚ := (capLroot d)/(4*d+1)

def b0 (d : ℚ) : ℚ := (capRroot d)/(4*d+1)

def al (d : ℚ) : ℚ := (a0 d)-5

def au (d : ℚ) : ℚ := (a0 d)+5

def bprelo (d : ℚ) : ℚ := (b0 d)-5

def bprehi (d : ℚ) : ℚ := (b0 d)+5

def bl (d : ℚ) : ℚ := (bprelo d)-2*d

def a1lo (d : ℚ) : ℚ := (al d)*(d-1)/(d+3)

def a1hi (d : ℚ) : ℚ := (au d)*(d-1)/(d+3)+(d-1)

def beta1lo (d : ℚ) : ℚ := (bl d)*d/(d+3)-3*(d-2)-6*d/(d+3)-(4*d+1)/(d+3)

def b1lo (d : ℚ) : ℚ := 4*(al d)/(d+3)+(beta1lo d)-(d-1)

def a2lo (d : ℚ) : ℚ := (a1lo d)*(d-2)/(d+2)+(d-2)

def beta2lo (d : ℚ) : ℚ := (b1lo d)*(d-1)/(d+2)-6*(d-3)

def b2lo (d : ℚ) : ℚ := 4*(a1lo d)/(d+2)+(beta2lo d)-2*(d-2)

def gammaLo (d : ℚ) : ℚ := ((capSquare d)-3*(bprehi d)-2*(d-1))/3

def gammaHi (d : ℚ) : ℚ := ((capSquare d)-3*(bprelo d))/3

def root_inside_available (d : ℚ) : ℚ := (al d)

theorem root_inside_available_pos (d : ℚ) (hd : 5000 ≤ d) : 0 < root_inside_available d := by
  let x : ℚ := d - 5000
  have hx : 0 ≤ x := sub_nonneg.mpr hd
  have hd' : d = 5000 + x := by dsimp [x]; ring
  let P : ℚ := (625750272629880 + x * (500450109526 + x * (150090011 + x * (20006 + x * 1))))
  let Q : ℚ := (480024 + x * 96)
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : root_inside_available d = P / Q := by
    rw [hd']
    dsimp only [root_inside_available, al, a0, capLroot, P, Q]
    field_simp (disch := first | positivity | linarith)
    ring
  rw [he]
  exact div_pos hP hQ

def root_ordinary_outside_available (d : ℚ) : ℚ := (bl d)

theorem root_ordinary_outside_available_pos (d : ℚ) (hd : 5000 ≤ d) : 0 < root_ordinary_outside_available d := by
  let x : ℚ := d - 5000
  have hx : 0 ≤ x := sub_nonneg.mpr hd
  have hd' : d = 5000 + x := by dsimp [x]; ring
  let P : ℚ := (123949394976 + x * (74579879 + x * (14958 + x * 1)))
  let Q : ℚ := (120006 + x * 24)
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : root_ordinary_outside_available d = P / Q := by
    rw [hd']
    dsimp only [root_ordinary_outside_available, bl, bprelo, b0, capRroot, P, Q]
    field_simp (disch := first | positivity | linarith)
    ring
  rw [he]
  exact div_pos hP hQ

def point_block_budget_J_le_2d (d : ℚ) : ℚ := 2*d-(9*d+56)/5

theorem point_block_budget_J_le_2d_pos (d : ℚ) (hd : 5000 ≤ d) : 0 < point_block_budget_J_le_2d d := by
  let x : ℚ := d - 5000
  have hx : 0 ≤ x := sub_nonneg.mpr hd
  have hd' : d = 5000 + x := by dsimp [x]; ring
  let P : ℚ := (4944 + x * 1)
  let Q : ℚ := 5
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : point_block_budget_J_le_2d d = P / Q := by
    rw [hd']
    dsimp only [point_block_budget_J_le_2d, P, Q]
    field_simp (disch := first | positivity | linarith)
    ring
  rw [he]
  exact div_pos hP hQ

def left1_alpha_available (d : ℚ) : ℚ := 4*(al d)/(d+3)-(d-1)

theorem left1_alpha_available_pos (d : ℚ) (hd : 5000 ≤ d) : 0 < left1_alpha_available d := by
  let x : ℚ := d - 5000
  have hx : 0 ≤ x := sub_nonneg.mpr hd
  have hd' : d = 5000 + x := by dsimp [x]; ring
  let P : ℚ := (622748922929898 + x * (498649569586 + x * (149729957 + x * (19982 + x * 1))))
  let Q : ℚ := (600390018 + x * (240078 + x * 24))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : left1_alpha_available d = P / Q := by
    rw [hd']
    dsimp only [left1_alpha_available, al, a0, capLroot, P, Q]
    field_simp (disch := first | positivity | linarith)
    ring
  rw [he]
  exact div_pos hP hQ

def left1_beta_nonnegative (d : ℚ) : ℚ := (beta1lo d)

theorem left1_beta_nonnegative_pos (d : ℚ) (hd : 5000 ≤ d) : 0 < left1_beta_nonnegative d := by
  let x : ℚ := d - 5000
  have hx : 0 ≤ x := sub_nonneg.mpr hd
  have hd' : d = 5000 + x := by dsimp [x]; ring
  let P : ℚ := (610738726530102 + x * (491445490306 + x * (148289549 + x * (19886 + x * 1))))
  let Q : ℚ := (600390018 + x * (240078 + x * 24))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : left1_beta_nonnegative d = P / Q := by
    rw [hd']
    dsimp only [left1_beta_nonnegative, beta1lo, bl, bprelo, b0, capRroot, P, Q]
    field_simp (disch := first | positivity | linarith)
    ring
  rw [he]
  exact div_pos hP hQ

def left1_beta_available (d : ℚ) : ℚ := (3*(bl d)-(4*d+1))/(d+3)

theorem left1_beta_available_pos (d : ℚ) (hd : 5000 ≤ d) : 0 < left1_beta_available d := by
  let x : ℚ := d - 5000
  have hx : 0 ≤ x := sub_nonneg.mpr hd
  have hd' : d = 5000 + x := by dsimp [x]; ring
  let P : ℚ := (123149314974 + x * (74259863 + x * (14926 + x * 1)))
  let Q : ℚ := (200130006 + x * (80026 + x * 8))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : left1_beta_available d = P / Q := by
    rw [hd']
    dsimp only [left1_beta_available, bl, bprelo, b0, capRroot, P, Q]
    field_simp (disch := first | positivity | linarith)
    ring
  rw [he]
  exact div_pos hP hQ

def left1_tangent_prefix (d : ℚ) : ℚ := (capRleft1 d)-(4*(au d)/(d+3))*(3*d-2)-(3*d-2)*(3*d-3)

theorem left1_tangent_prefix_pos (d : ℚ) (hd : 5000 ≤ d) : 0 < left1_tangent_prefix d := by
  let x : ℚ := d - 5000
  have hx : 0 ≤ x := sub_nonneg.mpr hd
  have hd' : d = 5000 + x := by dsimp [x]; ring
  let P : ℚ := (2995585861577100132 + x * (3021476519630420 + x * (1218945304463 + x * (245859687 + x * (24793 + x * 1)))))
  let Q : ℚ := (600390018 + x * (240078 + x * 24))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : left1_tangent_prefix d = P / Q := by
    rw [hd']
    dsimp only [left1_tangent_prefix, capRleft1, au, a0, capLroot, P, Q]
    field_simp (disch := first | positivity | linarith)
    ring
  rw [he]
  exact div_pos hP hQ

def left1_cone_and_constant_prefixes (d : ℚ) : ℚ := (beta1lo d)+4*(a1lo d)-(4*d+1)-(3*d-2)*(d-1)

theorem left1_cone_and_constant_prefixes_pos (d : ℚ) (hd : 5000 ≤ d) : 0 < left1_cone_and_constant_prefixes d := by
  let x : ℚ := d - 5000
  have hx : 0 ≤ x := sub_nonneg.mpr hd
  have hd' : d = 5000 + x := by dsimp [x]; ring
  let P : ℚ := (3083710100402220168 + x * (3091976065160444 + x * (1240095214016 + x * (248679681 + x * (24934 + x * 1)))))
  let Q : ℚ := (600390018 + x * (240078 + x * 24))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : left1_cone_and_constant_prefixes d = P / Q := by
    rw [hd']
    dsimp only [left1_cone_and_constant_prefixes, beta1lo, a1lo, bl, al, bprelo, a0, b0, capLroot, capRroot, P, Q]
    field_simp (disch := first | positivity | linarith)
    ring
  rw [he]
  exact div_pos hP hQ

def left1_final_cofactor_prefix (d : ℚ) : ℚ := (beta1lo d)-(4*d+1)-3*(3*d-2)

theorem left1_final_cofactor_prefix_pos (d : ℚ) (hd : 5000 ≤ d) : 0 < left1_final_cofactor_prefix d := by
  let x : ℚ := d - 5000
  have hx : 0 ≤ x := sub_nonneg.mpr hd
  have hd' : d = 5000 + x := by dsimp [x]; ring
  let P : ℚ := (571716377310192 + x * (468036550462 + x * (143608655 + x * (19574 + x * 1))))
  let Q : ℚ := (600390018 + x * (240078 + x * 24))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : left1_final_cofactor_prefix d = P / Q := by
    rw [hd']
    dsimp only [left1_final_cofactor_prefix, beta1lo, bl, bprelo, b0, capRroot, P, Q]
    field_simp (disch := first | positivity | linarith)
    ring
  rw [he]
  exact div_pos hP hQ

def left2_alpha_available (d : ℚ) : ℚ := 4*(a1lo d)/(d+2)-2*(d-2)

theorem left2_alpha_available_pos (d : ℚ) (hd : 5000 ≤ d) : 0 < left2_alpha_available d := by
  let x : ℚ := d - 5000
  have hx : 0 ≤ x := sub_nonneg.mpr hd
  have hd' : d = 5000 + x := by dsimp [x]; ring
  let P : ℚ := (3098106116779890264 + x * (3103488671710978 + x * (1243547734671 + x * (249139849 + x * (24957 + x * 1)))))
  let Q : ℚ := (3003150870036 + x * (1801260174 + x * (360126 + x * 24)))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : left2_alpha_available d = P / Q := by
    rw [hd']
    dsimp only [left2_alpha_available, a1lo, al, a0, capLroot, P, Q]
    field_simp (disch := first | positivity | linarith)
    ring
  rw [he]
  exact div_pos hP hQ

def left2_beta_nonnegative (d : ℚ) : ℚ := (beta2lo d)

theorem left2_beta_nonnegative_pos (d : ℚ) (hd : 5000 ≤ d) : 0 < left2_beta_nonnegative d := by
  let x : ℚ := d - 5000
  have hx : 0 ≤ x := sub_nonneg.mpr hd
  have hd' : d = 5000 + x := by dsimp [x]; ring
  let P : ℚ := (3038082145132560324 + x * (3055474283051512 + x * (1229144855805 + x * (247219657 + x * (24861 + x * 1)))))
  let Q : ℚ := (1501575435018 + x * (900630087 + x * (180063 + x * 12)))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : left2_beta_nonnegative d = P / Q := by
    rw [hd']
    dsimp only [left2_beta_nonnegative, beta2lo, b1lo, al, beta1lo, a0, bl, capLroot, bprelo, b0, capRroot, P, Q]
    field_simp (disch := first | positivity | linarith)
    ring
  rw [he]
  exact div_pos hP hQ

def left2_beta_available (d : ℚ) : ℚ := (3*(b1lo d)-2*d*(d-1))/(d+2)+3*(d-3)

theorem left2_beta_available_pos (d : ℚ) (hd : 5000 ≤ d) : 0 < left2_beta_available d := by
  let x : ℚ := d - 5000
  have hx : 0 ≤ x := sub_nonneg.mpr hd
  have hd' : d = 5000 + x := by dsimp [x]; ring
  let P : ℚ := (3117866773544946 + x * (2495721709709 + x * (749144671 + x * (99943 + x * 5))))
  let Q : ℚ := (500525145006 + x * (300210029 + x * (60021 + x * 4)))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : left2_beta_available d = P / Q := by
    rw [hd']
    dsimp only [left2_beta_available, b1lo, al, beta1lo, a0, bl, capLroot, bprelo, b0, capRroot, P, Q]
    field_simp (disch := first | positivity | linarith)
    ring
  rw [he]
  exact div_pos hP hQ

def left2_gadgets_and_tangent_prefixes (d : ℚ) : ℚ := (capRleft2 d)-2*d*(d-1)-(4*(a1hi d)/(d+2))*(3*d-5)-(4*(d-1))^2

theorem left2_gadgets_and_tangent_prefixes_pos (d : ℚ) (hd : 5000 ≤ d) : 0 < left2_gadgets_and_tangent_prefixes d := by
  let x : ℚ := d - 5000
  have hx : 0 ≤ x := sub_nonneg.mpr hd
  have hd' : d = 5000 + x := by dsimp [x]; ring
  let P : ℚ := (14308309273337379898464 + x * (17433522438959955980 + x * (8848494237783496 + x * (2394715899185 + x * (364473295 + x * (29579 + x * 1))))))
  let Q : ℚ := (3003150870036 + x * (1801260174 + x * (360126 + x * 24)))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : left2_gadgets_and_tangent_prefixes d = P / Q := by
    rw [hd']
    dsimp only [left2_gadgets_and_tangent_prefixes, capRleft2, a1hi, au, a0, capLroot, P, Q]
    field_simp (disch := first | positivity | linarith)
    ring
  rw [he]
  exact div_pos hP hQ

def left2_cone_prefix (d : ℚ) : ℚ := (beta2lo d)+4*(a2lo d)-4*(d-1)*(d-2)

theorem left2_cone_prefix_pos (d : ℚ) (hd : 5000 ≤ d) : 0 < left2_cone_prefix d := by
  let x : ℚ := d - 5000
  have hx : 0 ≤ x := sub_nonneg.mpr hd
  have hd' : d = 5000 + x := by dsimp [x]; ring
  let P : ℚ := (15340373094463951139832 + x * (18465423481660580228 + x * (9261189546328558 + x * (2477241939755 + x * (372724597 + x * (29909 + x * 1))))))
  let Q : ℚ := (3003150870036 + x * (1801260174 + x * (360126 + x * 24)))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : left2_cone_prefix d = P / Q := by
    rw [hd']
    dsimp only [left2_cone_prefix, beta2lo, a2lo, b1lo, a1lo, al, beta1lo, a0, bl, capLroot, bprelo, b0, capRroot, P, Q]
    field_simp (disch := first | positivity | linarith)
    ring
  rw [he]
  exact div_pos hP hQ

def left2_final_cofactor_prefix (d : ℚ) : ℚ := (beta2lo d)-3*4*(d-1)

theorem left2_final_cofactor_prefix_pos (d : ℚ) (hd : 5000 ≤ d) : 0 < left2_final_cofactor_prefix d := by
  let x : ℚ := d - 5000
  have hx : 0 ≤ x := sub_nonneg.mpr hd
  have hd' : d = 5000 + x := by dsimp [x]; ring
  let P : ℚ := (2948005637936700540 + x * (2983428380172340 + x * (1207535675517 + x * (244339045 + x * (24717 + x * 1)))))
  let Q : ℚ := (1501575435018 + x * (900630087 + x * (180063 + x * 12)))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : left2_final_cofactor_prefix d = P / Q := by
    rw [hd']
    dsimp only [left2_final_cofactor_prefix, beta2lo, b1lo, al, beta1lo, a0, bl, capLroot, bprelo, b0, capRroot, P, Q]
    field_simp (disch := first | positivity | linarith)
    ring
  rw [he]
  exact div_pos hP hQ

def pure_left_tangent_reserve (d : ℚ) : ℚ := (a2lo d)-2*(d-3)^2

theorem pure_left_tangent_reserve_pos (d : ℚ) (hd : 5000 ≤ d) : 0 < pure_left_tangent_reserve d := by
  let x : ℚ := d - 5000
  have hx : 0 ≤ x := sub_nonneg.mpr hd
  have hd' : d = 5000 + x := by dsimp [x]; ring
  let P : ℚ := (15034522218125036816880 + x * (18159492705875027364 + x * (9138785291175004 + x * (2452754702745 + x * (370275235 + x * (29811 + x * 1))))))
  let Q : ℚ := (12012603480144 + x * (7205040696 + x * (1440504 + x * 96)))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : pure_left_tangent_reserve d = P / Q := by
    rw [hd']
    dsimp only [pure_left_tangent_reserve, a2lo, a1lo, al, a0, capLroot, P, Q]
    field_simp (disch := first | positivity | linarith)
    ring
  rw [he]
  exact div_pos hP hQ

def pure_left_cone_reserve (d : ℚ) : ℚ := (b2lo d)-7*(capFunnel d)/(8*(d-2)^2)

theorem pure_left_cone_reserve_pos (d : ℚ) (hd : 5000 ≤ d) : 0 < pure_left_cone_reserve d := by
  let x : ℚ := d - 5000
  have hx : 0 ≤ x := sub_nonneg.mpr hd
  have hd' : d = 5000 + x := by dsimp [x]; ring
  let P : ℚ := (1029336627459280940431632 + x * (1241837424600337603098 + x * (624235289170021283 + x * (167347121794665 + x * (25234718585 + x * (2029389 + x * 68))))))
  let Q : ℚ := (480311937550077696 + x * (384187175030016 + x * (115237437504 + x * (15362496 + x * 768))))
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : pure_left_cone_reserve d = P / Q := by
    rw [hd']
    dsimp only [pure_left_cone_reserve, b2lo, capFunnel, a1lo, beta2lo, al, b1lo, a0, beta1lo, capLroot, bl, bprelo, b0, capRroot, P, Q]
    field_simp (disch := first | positivity | linarith)
    ring
  rw [he]
  exact div_pos hP hQ

def right_terminal_epsilon_available (d : ℚ) : ℚ := (bl d)-1

theorem right_terminal_epsilon_available_pos (d : ℚ) (hd : 5000 ≤ d) : 0 < right_terminal_epsilon_available d := by
  let x : ℚ := d - 5000
  have hx : 0 ≤ x := sub_nonneg.mpr hd
  have hd' : d = 5000 + x := by dsimp [x]; ring
  let P : ℚ := (123949274970 + x * (74579855 + x * (14958 + x * 1)))
  let Q : ℚ := (120006 + x * 24)
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : right_terminal_epsilon_available d = P / Q := by
    rw [hd']
    dsimp only [right_terminal_epsilon_available, bl, bprelo, b0, capRroot, P, Q]
    field_simp (disch := first | positivity | linarith)
    ring
  rw [he]
  exact div_pos hP hQ

def right_terminal_beta_nonnegative (d : ℚ) : ℚ := (gammaLo d)

theorem right_terminal_beta_nonnegative_pos (d : ℚ) (hd : 5000 ≤ d) : 0 < right_terminal_beta_nonnegative d := by
  let x : ℚ := d - 5000
  have hx : 0 ≤ x := sub_nonneg.mpr hd
  have hd' : d = 5000 + x := by dsimp [x]; ring
  let P : ℚ := (124924819990 + x * (74969964 + x * (14997 + x * 1)))
  let Q : ℚ := (40002 + x * 8)
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : right_terminal_beta_nonnegative d = P / Q := by
    rw [hd']
    dsimp only [right_terminal_beta_nonnegative, gammaLo, capSquare, bprehi, b0, capRroot, P, Q]
    field_simp (disch := first | positivity | linarith)
    ring
  rw [he]
  exact div_pos hP hQ

def right_terminal_beta_available (d : ℚ) : ℚ := (al d)-(gammaHi d)

theorem right_terminal_beta_available_pos (d : ℚ) (hd : 5000 ≤ d) : 0 < right_terminal_beta_available d := by
  let x : ℚ := d - 5000
  have hx : 0 ≤ x := sub_nonneg.mpr hd
  have hd' : d = 5000 + x := by dsimp [x]; ring
  let P : ℚ := (624249570229776 + x * (499549829046 + x * (149909983 + x * (19994 + x * 1))))
  let Q : ℚ := (480024 + x * 96)
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : right_terminal_beta_available d = P / Q := by
    rw [hd']
    dsimp only [right_terminal_beta_available, al, gammaHi, a0, capSquare, bprelo, capLroot, b0, capRroot, P, Q]
    field_simp (disch := first | positivity | linarith)
    ring
  rw [he]
  exact div_pos hP hQ

def right_terminal_all_early_prefixes (d : ℚ) : ℚ := (capRleft1 d)-(3*d/5)*(9*d-11)-4*(12*d-10)-(bprehi d)*(3*d-2)-d-(12*d-10)^2

theorem right_terminal_all_early_prefixes_pos (d : ℚ) (hd : 5000 ≤ d) : 0 < right_terminal_all_early_prefixes d := by
  let x : ℚ := d - 5000
  have hx : 0 ≤ x := sub_nonneg.mpr hd
  have hd' : d = 5000 + x := by dsimp [x]; ring
  let P : ℚ := (882559497538560 + x * (1154448799508 + x * (480872380 + x * (82057 + x * 5))))
  let Q : ℚ := (600030 + x * 120)
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : right_terminal_all_early_prefixes d = P / Q := by
    rw [hd']
    dsimp only [right_terminal_all_early_prefixes, capRleft1, bprehi, b0, capRroot, P, Q]
    field_simp (disch := first | positivity | linarith)
    ring
  rw [he]
  exact div_pos hP hQ

def right_terminal_final_cone_prefix (d : ℚ) : ℚ := (gammaLo d)-3*(12*d-10)

theorem right_terminal_final_cone_prefix_pos (d : ℚ) (hd : 5000 ≤ d) : 0 < right_terminal_final_cone_prefix d := by
  let x : ℚ := d - 5000
  have hx : 0 ≤ x := sub_nonneg.mpr hd
  have hd' : d = 5000 + x := by dsimp [x]; ring
  let P : ℚ := (117725660050 + x * (72090132 + x * (14709 + x * 1)))
  let Q : ℚ := (40002 + x * 8)
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : right_terminal_final_cone_prefix d = P / Q := by
    rw [hd']
    dsimp only [right_terminal_final_cone_prefix, gammaLo, capSquare, bprehi, b0, capRroot, P, Q]
    field_simp (disch := first | positivity | linarith)
    ring
  rw [he]
  exact div_pos hP hQ

end
end BDD.GeneralDegree.QuarticUniform.Margins
