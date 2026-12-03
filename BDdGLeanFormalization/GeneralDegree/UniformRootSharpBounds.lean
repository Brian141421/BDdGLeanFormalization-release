module

public import BDdGLeanFormalization.GeneralDegree.UniformRootSharpMargins
public import BDdGLeanFormalization.GeneralDegree.UniformRootCounts
import Mathlib.Tactic

/-! # Sharp rational interval margins expressed using the actual capacities -/

namespace BDD.GeneralDegree.UniformRoot

@[expose] public section

structure CountIntervals where
  al : ℚ
  au : ℚ
  bl : ℚ
  bu : ℚ

def CountIntervals.swap (I : CountIntervals) : CountIntervals := ⟨I.bl,I.bu,I.al,I.au⟩

def CountIntervals.Contains (I : CountIntervals) (a b : ℚ) : Prop :=
  I.al ≤ a ∧ a ≤ I.au ∧ I.bl ≤ b ∧ b ≤ I.bu

def rootIntervals (k d : ℕ) : CountIntervals :=
  let A : ℚ := (capacity k (d-1) : ℚ) / tangentSize k d
  let B : ℚ := (capacity (k-1) d : ℚ) / tangentSize k d
  ⟨A-4,A+4,B-4-3*((k : ℚ)-1)*(d-1),B+4⟩

def nextIntervals (q h : ℚ) (I : CountIntervals) (c E g0 ell : ℚ) : CountIntervals :=
  let s := q+h
  let g := (q-1)*(h-1)
  ⟨I.al*h/s,I.au*h/s+h,
    I.al*q/s+I.bl*(h+1)/s-E/s-(h+g),
    I.au*q/s+I.bu*(h+1)/s+E/s+c*(g0/s-ell)⟩

def betaLower (q h : ℚ) (I : CountIntervals) (E : ℚ) : ℚ :=
  I.bl*(h+1)/(q+h)-E/(q+h)-(q-1)*(h-1)

structure AvailabilityMargins (q h : ℚ) (I : CountIntervals) (c E g0 ell : ℚ) : Prop where
  alpha : 0 < I.al*q/(q+h)-h
  betaNonnegative : 0 < betaLower q h I E
  beta : 0 < I.bl*(q-1)/(q+h)-E/(q+h)-c*(g0/(q+h)-ell)

structure SharpMargins (k d : ℕ) : Prop where
  inside : 0 < (rootIntervals k d).al
  outside : 0 < (rootIntervals k d).bl
  left :
    let q : ℚ := k
    let h : ℚ := (d : ℚ)-1
    let c := (q-1)*h
    let E : ℚ := tangentSize k d
    let p := 3*(h+1)+1
    let I := rootIntervals k d
    let s := q+h
    let t := (q-1)*h+1
    let I' := nextIntervals q h I c E p 0
    AvailabilityMargins q h I c E p 0 ∧
    0 < (capacity (k-1) (d-1) : ℚ)-(q*I.au/s)*t-c*p-t*(t-1) ∧
    0 < betaLower q h I E+q*I'.al-E-t*h ∧
    0 < betaLower q h I E-E-t*(q-1) ∧
    0 < I'.al-2*(h-1)^2 ∧
    0 < I'.bl-7*(capacity k (d-2) : ℚ)/(8*h^2)
  firstRight :
    let q : ℚ := d
    let h : ℚ := (k : ℚ)-1
    let c := (q-1)*h
    let p := 3*((q-1)*h+1)-1
    let g0 := 3*(q*h+1)-1
    let I := (rootIntervals k d).swap
    let s := q+h
    let t := (q-1)*h+1
    let I' := nextIntervals q h I c 0 g0 3
    AvailabilityMargins q h I c 0 g0 3 ∧
    0 < (capacity (k-1) (d-1) : ℚ)-c*p-(q*I.au/s)*t-I'.au*q-p*(p-1) ∧
    0 < betaLower q h I 0-p*h
  secondRight :
    let q : ℚ := d
    let h : ℚ := (k : ℚ)-2
    let c := (q-1)*(h+1)
    let p := 3*(h+1)
    let I := nextIntervals q (h+1) (rootIntervals k d).swap c 0 (3*(q*(h+1)+1)-1) 3
    let s := q+h
    let t := (q-1)*h+1
    let I' := nextIntervals q h I c 0 p 0
    AvailabilityMargins q h I c 0 p 0 ∧
    0 < (capacity (k-2) (d-1) : ℚ)-(q*I.au/s)*t-I'.au*q-c*p-t*(t-1) ∧
    0 < betaLower q h I 0-t*h ∧
    0 < I'.al-2*(h-1)^2 ∧
    0 < I'.bl-7*(capacity (k-3) d : ℚ)/(8*h^2)

private theorem cast_choose {n j : ℕ} :
    (n.choose j : ℚ) = (n.descFactorial j : ℚ)/(j.factorial : ℚ) := by
  have hn : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
  apply (eq_div_iff hn).2
  have he := congrArg (fun x : ℕ => (x : ℚ)) (Nat.descFactorial_eq_factorial_mul_choose n j)
  simpa [Nat.cast_mul,mul_comm] using he.symm

theorem choose3 {n : ℕ} (hn : 3 ≤ n) : (n.choose 3 : ℚ) =
    ((n : ℚ) * ((n : ℚ)-1) * ((n : ℚ)-2)) / ((3 : ℕ).factorial : ℚ) := by
  rw [cast_choose, Nat.descFactorial_succ n 2, Nat.descFactorial_succ n 1, Nat.descFactorial_succ n 0]
  simp only [Nat.descFactorial_zero,Nat.sub_zero,Nat.cast_mul,mul_one]

  rw [show ((n-1 : ℕ) : ℚ) = (n : ℚ)-1 by simpa using (Nat.cast_sub (R := ℚ) (show 1 ≤ n by omega))]
  rw [show ((n-2 : ℕ) : ℚ) = (n : ℚ)-2 by simpa using (Nat.cast_sub (R := ℚ) (show 2 ≤ n by omega))]
  ring

theorem choose4 {n : ℕ} (hn : 4 ≤ n) : (n.choose 4 : ℚ) =
    ((n : ℚ) * ((n : ℚ)-1) * ((n : ℚ)-2) * ((n : ℚ)-3)) / ((4 : ℕ).factorial : ℚ) := by
  rw [cast_choose, Nat.descFactorial_succ n 3, Nat.descFactorial_succ n 2, Nat.descFactorial_succ n 1, Nat.descFactorial_succ n 0]
  simp only [Nat.descFactorial_zero,Nat.sub_zero,Nat.cast_mul,mul_one]

  rw [show ((n-1 : ℕ) : ℚ) = (n : ℚ)-1 by simpa using (Nat.cast_sub (R := ℚ) (show 1 ≤ n by omega))]
  rw [show ((n-2 : ℕ) : ℚ) = (n : ℚ)-2 by simpa using (Nat.cast_sub (R := ℚ) (show 2 ≤ n by omega))]
  rw [show ((n-3 : ℕ) : ℚ) = (n : ℚ)-3 by simpa using (Nat.cast_sub (R := ℚ) (show 3 ≤ n by omega))]
  ring

theorem choose5 {n : ℕ} (hn : 5 ≤ n) : (n.choose 5 : ℚ) =
    ((n : ℚ) * ((n : ℚ)-1) * ((n : ℚ)-2) * ((n : ℚ)-3) * ((n : ℚ)-4)) / ((5 : ℕ).factorial : ℚ) := by
  rw [cast_choose, Nat.descFactorial_succ n 4, Nat.descFactorial_succ n 3, Nat.descFactorial_succ n 2, Nat.descFactorial_succ n 1, Nat.descFactorial_succ n 0]
  simp only [Nat.descFactorial_zero,Nat.sub_zero,Nat.cast_mul,mul_one]

  rw [show ((n-1 : ℕ) : ℚ) = (n : ℚ)-1 by simpa using (Nat.cast_sub (R := ℚ) (show 1 ≤ n by omega))]
  rw [show ((n-2 : ℕ) : ℚ) = (n : ℚ)-2 by simpa using (Nat.cast_sub (R := ℚ) (show 2 ≤ n by omega))]
  rw [show ((n-3 : ℕ) : ℚ) = (n : ℚ)-3 by simpa using (Nat.cast_sub (R := ℚ) (show 3 ≤ n by omega))]
  rw [show ((n-4 : ℕ) : ℚ) = (n : ℚ)-4 by simpa using (Nat.cast_sub (R := ℚ) (show 4 ≤ n by omega))]
  ring

private theorem choose6 {n : ℕ} (hn : 6 ≤ n) : (n.choose 6 : ℚ) =
    ((n : ℚ) * ((n : ℚ)-1) * ((n : ℚ)-2) * ((n : ℚ)-3) * ((n : ℚ)-4) * ((n : ℚ)-5)) / ((6 : ℕ).factorial : ℚ) := by
  rw [cast_choose, Nat.descFactorial_succ n 5, Nat.descFactorial_succ n 4, Nat.descFactorial_succ n 3, Nat.descFactorial_succ n 2, Nat.descFactorial_succ n 1, Nat.descFactorial_succ n 0]
  simp only [Nat.descFactorial_zero,Nat.sub_zero,Nat.cast_mul,mul_one]

  rw [show ((n-1 : ℕ) : ℚ) = (n : ℚ)-1 by simpa using (Nat.cast_sub (R := ℚ) (show 1 ≤ n by omega))]
  rw [show ((n-2 : ℕ) : ℚ) = (n : ℚ)-2 by simpa using (Nat.cast_sub (R := ℚ) (show 2 ≤ n by omega))]
  rw [show ((n-3 : ℕ) : ℚ) = (n : ℚ)-3 by simpa using (Nat.cast_sub (R := ℚ) (show 3 ≤ n by omega))]
  rw [show ((n-4 : ℕ) : ℚ) = (n : ℚ)-4 by simpa using (Nat.cast_sub (R := ℚ) (show 4 ≤ n by omega))]
  rw [show ((n-5 : ℕ) : ℚ) = (n : ℚ)-5 by simpa using (Nat.cast_sub (R := ℚ) (show 5 ≤ n by omega))]
  ring

private theorem choose7 {n : ℕ} (hn : 7 ≤ n) : (n.choose 7 : ℚ) =
    ((n : ℚ) * ((n : ℚ)-1) * ((n : ℚ)-2) * ((n : ℚ)-3) * ((n : ℚ)-4) * ((n : ℚ)-5) * ((n : ℚ)-6)) / ((7 : ℕ).factorial : ℚ) := by
  rw [cast_choose, Nat.descFactorial_succ n 6, Nat.descFactorial_succ n 5, Nat.descFactorial_succ n 4, Nat.descFactorial_succ n 3, Nat.descFactorial_succ n 2, Nat.descFactorial_succ n 1, Nat.descFactorial_succ n 0]
  simp only [Nat.descFactorial_zero,Nat.sub_zero,Nat.cast_mul,mul_one]

  rw [show ((n-1 : ℕ) : ℚ) = (n : ℚ)-1 by simpa using (Nat.cast_sub (R := ℚ) (show 1 ≤ n by omega))]
  rw [show ((n-2 : ℕ) : ℚ) = (n : ℚ)-2 by simpa using (Nat.cast_sub (R := ℚ) (show 2 ≤ n by omega))]
  rw [show ((n-3 : ℕ) : ℚ) = (n : ℚ)-3 by simpa using (Nat.cast_sub (R := ℚ) (show 3 ≤ n by omega))]
  rw [show ((n-4 : ℕ) : ℚ) = (n : ℚ)-4 by simpa using (Nat.cast_sub (R := ℚ) (show 4 ≤ n by omega))]
  rw [show ((n-5 : ℕ) : ℚ) = (n : ℚ)-5 by simpa using (Nat.cast_sub (R := ℚ) (show 5 ≤ n by omega))]
  rw [show ((n-6 : ℕ) : ℚ) = (n : ℚ)-6 by simpa using (Nat.cast_sub (R := ℚ) (show 6 ≤ n by omega))]
  ring

set_option maxHeartbeats 4000000 in
theorem sharp_margins6 {d : ℕ} (hd : 260 ≤ d) : SharpMargins 6 d := by
  let x : ℚ := (d : ℚ)-260
  have hdq : (260 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
  have hx : 0 ≤ x := sub_nonneg.mpr hdq
  have dx : (d : ℚ) = x+260 := by dsimp [x]; ring
  have c0 : (capacity 6 (d-1) : ℚ) = (x+260) * (x+261) * (x+262) * (x+263) * (x+264) * (x+265)/720 := by
    rw [capacity,choose6 (by omega)]
    rw [Nat.cast_add,show ((d-1 : ℕ) : ℚ) = (d : ℚ)-1 by simpa using (Nat.cast_sub (R := ℚ) (show 1 ≤ d by omega))]
    rw [dx]
    norm_num [Nat.factorial]
    ring
  have c1 : (capacity 5 d : ℚ) = (x+261) * (x+262) * (x+263) * (x+264) * (x+265)/120 := by
    rw [capacity,choose5 (by omega)]
    rw [Nat.cast_add]
    rw [dx]
    norm_num [Nat.factorial]
    ring
  have c2 : (capacity 5 (d-1) : ℚ) = (x+260) * (x+261) * (x+262) * (x+263) * (x+264)/120 := by
    rw [capacity,choose5 (by omega)]
    rw [Nat.cast_add,show ((d-1 : ℕ) : ℚ) = (d : ℚ)-1 by simpa using (Nat.cast_sub (R := ℚ) (show 1 ≤ d by omega))]
    rw [dx]
    norm_num [Nat.factorial]
    ring
  have c3 : (capacity 6 (d-2) : ℚ) = (x+259) * (x+260) * (x+261) * (x+262) * (x+263) * (x+264)/720 := by
    rw [capacity,choose6 (by omega)]
    rw [Nat.cast_add,show ((d-2 : ℕ) : ℚ) = (d : ℚ)-2 by simpa using (Nat.cast_sub (R := ℚ) (show 2 ≤ d by omega))]
    rw [dx]
    norm_num [Nat.factorial]
    ring
  have c4 : (capacity 4 (d-1) : ℚ) = (x+260) * (x+261) * (x+262) * (x+263)/24 := by
    rw [capacity,choose4 (by omega)]
    rw [Nat.cast_add,show ((d-1 : ℕ) : ℚ) = (d : ℚ)-1 by simpa using (Nat.cast_sub (R := ℚ) (show 1 ≤ d by omega))]
    rw [dx]
    norm_num [Nat.factorial]
    ring
  have c5 : (capacity 3 d : ℚ) = (x+261) * (x+262) * (x+263)/6 := by
    rw [capacity,choose3 (by omega)]
    rw [Nat.cast_add]
    rw [dx]
    norm_num [Nat.factorial]
    ring
  refine ⟨?_,?_,⟨⟨?_,?_,?_⟩,?_,?_,?_,?_,?_⟩,⟨⟨?_,?_,?_⟩,?_,?_⟩,⟨⟨?_,?_,?_⟩,?_,?_,?_,?_⟩⟩
  all_goals
    dsimp [rootIntervals,CountIntervals.swap,nextIntervals,betaLower]
    simp only [tangentSize,Nat.cast_add,Nat.cast_mul,Nat.cast_one,c0,c1,c2,c3,c4,c5,dx]
  · convert SharpMargins.k6_root_inside_available_pos x hx using 1
    unfold SharpMargins.k6_root_inside_available
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.k6_root_outside_available_pos x hx using 1
    unfold SharpMargins.k6_root_outside_available
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.k6_left_alpha_available_pos x hx using 1
    unfold SharpMargins.k6_left_alpha_available
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.k6_left_beta_nonnegative_pos x hx using 1
    unfold SharpMargins.k6_left_beta_nonnegative
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.k6_left_beta_available_pos x hx using 1
    unfold SharpMargins.k6_left_beta_available
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.k6_left_T_G_prefixes_pos x hx using 1
    unfold SharpMargins.k6_left_T_G_prefixes
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.k6_left_T_G_A_prefix_pos x hx using 1
    unfold SharpMargins.k6_left_T_G_A_prefix
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.k6_left_final_cofactor_prefix_pos x hx using 1
    unfold SharpMargins.k6_left_final_cofactor_prefix
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.k6_left_tangent_reserve_pos x hx using 1
    unfold SharpMargins.k6_left_tangent_reserve
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.k6_left_cone_reserve_pos x hx using 1
    unfold SharpMargins.k6_left_cone_reserve
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.k6_right1_alpha_available_pos x hx using 1
    unfold SharpMargins.k6_right1_alpha_available
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.k6_right1_beta_nonnegative_pos x hx using 1
    unfold SharpMargins.k6_right1_beta_nonnegative
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.k6_right1_beta_available_pos x hx using 1
    unfold SharpMargins.k6_right1_beta_available
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.k6_right1_early_prefixes_pos x hx using 1
    unfold SharpMargins.k6_right1_early_prefixes
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.k6_right1_final_cone_prefix_pos x hx using 1
    unfold SharpMargins.k6_right1_final_cone_prefix
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.k6_right2_alpha_available_pos x hx using 1
    unfold SharpMargins.k6_right2_alpha_available
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.k6_right2_beta_nonnegative_pos x hx using 1
    unfold SharpMargins.k6_right2_beta_nonnegative
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.k6_right2_beta_available_pos x hx using 1
    unfold SharpMargins.k6_right2_beta_available
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.k6_right2_early_prefixes_pos x hx using 1
    unfold SharpMargins.k6_right2_early_prefixes
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.k6_right2_final_cone_prefix_pos x hx using 1
    unfold SharpMargins.k6_right2_final_cone_prefix
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.k6_right2_tangent_reserve_pos x hx using 1
    unfold SharpMargins.k6_right2_tangent_reserve
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.k6_right2_cone_reserve_pos x hx using 1
    unfold SharpMargins.k6_right2_cone_reserve
    ring_nf
    field_simp (disch := positivity); ring

set_option maxHeartbeats 4000000 in
theorem sharp_margins7 {d : ℕ} (hd : 260 ≤ d) : SharpMargins 7 d := by
  let x : ℚ := (d : ℚ)-260
  have hdq : (260 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
  have hx : 0 ≤ x := sub_nonneg.mpr hdq
  have dx : (d : ℚ) = x+260 := by dsimp [x]; ring
  have c0 : (capacity 7 (d-1) : ℚ) = (x+260) * (x+261) * (x+262) * (x+263) * (x+264) * (x+265) * (x+266)/5040 := by
    rw [capacity,choose7 (by omega)]
    rw [Nat.cast_add,show ((d-1 : ℕ) : ℚ) = (d : ℚ)-1 by simpa using (Nat.cast_sub (R := ℚ) (show 1 ≤ d by omega))]
    rw [dx]
    norm_num [Nat.factorial]
    ring
  have c1 : (capacity 6 d : ℚ) = (x+261) * (x+262) * (x+263) * (x+264) * (x+265) * (x+266)/720 := by
    rw [capacity,choose6 (by omega)]
    rw [Nat.cast_add]
    rw [dx]
    norm_num [Nat.factorial]
    ring
  have c2 : (capacity 6 (d-1) : ℚ) = (x+260) * (x+261) * (x+262) * (x+263) * (x+264) * (x+265)/720 := by
    rw [capacity,choose6 (by omega)]
    rw [Nat.cast_add,show ((d-1 : ℕ) : ℚ) = (d : ℚ)-1 by simpa using (Nat.cast_sub (R := ℚ) (show 1 ≤ d by omega))]
    rw [dx]
    norm_num [Nat.factorial]
    ring
  have c3 : (capacity 7 (d-2) : ℚ) = (x+259) * (x+260) * (x+261) * (x+262) * (x+263) * (x+264) * (x+265)/5040 := by
    rw [capacity,choose7 (by omega)]
    rw [Nat.cast_add,show ((d-2 : ℕ) : ℚ) = (d : ℚ)-2 by simpa using (Nat.cast_sub (R := ℚ) (show 2 ≤ d by omega))]
    rw [dx]
    norm_num [Nat.factorial]
    ring
  have c4 : (capacity 5 (d-1) : ℚ) = (x+260) * (x+261) * (x+262) * (x+263) * (x+264)/120 := by
    rw [capacity,choose5 (by omega)]
    rw [Nat.cast_add,show ((d-1 : ℕ) : ℚ) = (d : ℚ)-1 by simpa using (Nat.cast_sub (R := ℚ) (show 1 ≤ d by omega))]
    rw [dx]
    norm_num [Nat.factorial]
    ring
  have c5 : (capacity 4 d : ℚ) = (x+261) * (x+262) * (x+263) * (x+264)/24 := by
    rw [capacity,choose4 (by omega)]
    rw [Nat.cast_add]
    rw [dx]
    norm_num [Nat.factorial]
    ring
  refine ⟨?_,?_,⟨⟨?_,?_,?_⟩,?_,?_,?_,?_,?_⟩,⟨⟨?_,?_,?_⟩,?_,?_⟩,⟨⟨?_,?_,?_⟩,?_,?_,?_,?_⟩⟩
  all_goals
    dsimp [rootIntervals,CountIntervals.swap,nextIntervals,betaLower]
    simp only [tangentSize,Nat.cast_add,Nat.cast_mul,Nat.cast_one,c0,c1,c2,c3,c4,c5,dx]
  · convert SharpMargins.k7_root_inside_available_pos x hx using 1
    unfold SharpMargins.k7_root_inside_available
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.k7_root_outside_available_pos x hx using 1
    unfold SharpMargins.k7_root_outside_available
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.k7_left_alpha_available_pos x hx using 1
    unfold SharpMargins.k7_left_alpha_available
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.k7_left_beta_nonnegative_pos x hx using 1
    unfold SharpMargins.k7_left_beta_nonnegative
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.k7_left_beta_available_pos x hx using 1
    unfold SharpMargins.k7_left_beta_available
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.k7_left_T_G_prefixes_pos x hx using 1
    unfold SharpMargins.k7_left_T_G_prefixes
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.k7_left_T_G_A_prefix_pos x hx using 1
    unfold SharpMargins.k7_left_T_G_A_prefix
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.k7_left_final_cofactor_prefix_pos x hx using 1
    unfold SharpMargins.k7_left_final_cofactor_prefix
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.k7_left_tangent_reserve_pos x hx using 1
    unfold SharpMargins.k7_left_tangent_reserve
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.k7_left_cone_reserve_pos x hx using 1
    unfold SharpMargins.k7_left_cone_reserve
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.k7_right1_alpha_available_pos x hx using 1
    unfold SharpMargins.k7_right1_alpha_available
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.k7_right1_beta_nonnegative_pos x hx using 1
    unfold SharpMargins.k7_right1_beta_nonnegative
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.k7_right1_beta_available_pos x hx using 1
    unfold SharpMargins.k7_right1_beta_available
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.k7_right1_early_prefixes_pos x hx using 1
    unfold SharpMargins.k7_right1_early_prefixes
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.k7_right1_final_cone_prefix_pos x hx using 1
    unfold SharpMargins.k7_right1_final_cone_prefix
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.k7_right2_alpha_available_pos x hx using 1
    unfold SharpMargins.k7_right2_alpha_available
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.k7_right2_beta_nonnegative_pos x hx using 1
    unfold SharpMargins.k7_right2_beta_nonnegative
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.k7_right2_beta_available_pos x hx using 1
    unfold SharpMargins.k7_right2_beta_available
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.k7_right2_early_prefixes_pos x hx using 1
    unfold SharpMargins.k7_right2_early_prefixes
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.k7_right2_final_cone_prefix_pos x hx using 1
    unfold SharpMargins.k7_right2_final_cone_prefix
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.k7_right2_tangent_reserve_pos x hx using 1
    unfold SharpMargins.k7_right2_tangent_reserve
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.k7_right2_cone_reserve_pos x hx using 1
    unfold SharpMargins.k7_right2_cone_reserve
    ring_nf
    field_simp (disch := positivity); ring

end
end BDD.GeneralDegree.UniformRoot
