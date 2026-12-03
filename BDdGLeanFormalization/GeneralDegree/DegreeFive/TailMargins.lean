module

public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Counts
public import BDdGLeanFormalization.GeneralDegree.DegreeFive.SharpMargins
public import BDdGLeanFormalization.GeneralDegree.UniformMixedEntry
import Mathlib.Tactic

/-! # The 26 shifted identities in the actual degree-five tail arithmetic -/

namespace BDD.GeneralDegree.DegreeFive

open UniformRoot

@[expose] public section

def tailBlockBound (d : ℕ) : ℚ := 4*((d : ℚ)-1)
def tailOffsetBound (d : ℕ) : ℚ := tangentSize 5 d

/-- Propagate the lower cone bound and the two tangent bounds with an arbitrary
proved lower bound on the additive block and offset term. -/
def tailNext (q h : ℚ) (I : CountIntervals) (lower : ℚ) : CountIntervals :=
  let s := q+h
  let g := (q-1)*(h-1)
  ⟨I.al*h/s,I.au*h/s+h,I.al*q/s+I.bl*(h+1)/s-g-h+lower,0⟩

def tailLeft1 (d : ℕ) : CountIntervals :=
  tailNext 5 ((d : ℚ)-1) (fiveIntervals d)
    ((-11*tailBlockBound d-tailOffsetBound d)/((d : ℚ)+4))

def tailLeft2 (d : ℕ) : CountIntervals :=
  tailNext 5 ((d : ℚ)-2) (tailLeft1 d) 0

def tailRight1 (d : ℕ) : CountIntervals :=
  tailNext d 4 (fiveIntervals d).swap 0

def tailBetaLower (q h : ℚ) (I : CountIntervals) (lower : ℚ) : ℚ :=
  I.bl*(h+1)/(q+h)-(q-1)*(h-1)+lower

structure TailMargins (d : ℕ) : Prop where
  rootInside : 0 < (fiveIntervals d).al
  rootOutside : 0 < (fiveIntervals d).bl
  left1 :
    let h : ℚ := (d : ℚ)-1
    let s := 5+h
    let I := fiveIntervals d
    let c := tailBlockBound d
    let D := tailOffsetBound d
    let T := 4*h+1
    let B := tailBetaLower 5 h I ((-11*c-D)/s)
    0 < I.al*5/s-h ∧ 0 < B ∧ 0 < I.bl*4/s-D/s ∧
    0 < (capacity 4 (d-1) : ℚ)-(5*I.au/s)*T-T*(T-1) ∧
    0 < B+5*(tailLeft1 d).al-D-T*h ∧ 0 < B-D-4*T
  left2 :
    let h : ℚ := (d : ℚ)-2
    let s := 5+h
    let I := tailLeft1 d
    let c := tailBlockBound d
    let T := 4*h+1
    let B := tailBetaLower 5 h I 0
    0 < I.al*5/s-h ∧ 0 < B ∧ 0 < (4*I.bl-3*c*(h+1))/s ∧
    0 < (tailLeft2 d).al-2*(h-1)^2 ∧
    0 < (tailLeft2 d).bl-7*(capacity 5 (d-3) : ℚ)/(8*h^2) ∧
    0 < (capacity 4 (d-2) : ℚ)-(5*I.au/s)*T-3*c*(h+1)-T*(T-1) ∧
    0 < B+5*(tailLeft2 d).al-T*h ∧ 0 < B-4*T
  right1 :
    let q : ℚ := d
    let s := q+4
    let I := (fiveIntervals d).swap
    let c := tailBlockBound d
    let p := 12*q-10
    let B := tailBetaLower q 4 I 0
    0 < I.al*q/s-4 ∧ 0 < B ∧ 0 < ((q-1)*I.bl-c*(9*q-10))/s ∧
    0 < (capacity 4 (d-1) : ℚ)-c*p-I.au*(4*q-3)-(tailRight1 d).au*q-p*(p-1) ∧
    0 < B-4*p
  right2 :
    let q : ℚ := d
    let I := tailRight1 d
    let c := tailBlockBound d
    let p := 3*q-2
    let L : ℚ := capacity 2 d
    let R : ℚ := capacity 3 (d-1)
    let B := (L-3*I.au-2*(q-1))/3
    0 < I.al-1 ∧ 0 < B ∧ 0 < I.bl-(L-3*I.al)/3 ∧
    0 < R-I.au*p-q-12*c-p^2 ∧ 0 < B-3*p

private theorem choose2 (n : ℕ) :
    (n.choose 2 : ℚ) = (n : ℚ)*((n : ℚ)-1)/2 := by
  have h := congrArg (Int.cast : ℤ → ℚ) (UniformMixed.choose_two_scaled n)
  push_cast at h
  linarith only [h]

set_option maxHeartbeats 4000000 in
theorem tail_margins {d : ℕ} (hd : 200 ≤ d) : TailMargins d := by
  let x : ℚ := (d : ℚ)-200
  have hdq : (200 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
  have hx : 0 ≤ x := sub_nonneg.mpr hdq
  have dx : (d : ℚ) = x+200 := by dsimp [x]; ring
  have c0 : (capacity 5 (d-1) : ℚ) = (x+200) * (x+201) * (x+202) * (x+203) * (x+204)/120 := by
    rw [capacity,choose5 (by omega),Nat.cast_add]
    rw [show ((d-1 : ℕ) : ℚ) = (d : ℚ)-1 by
      simpa using (Nat.cast_sub (R := ℚ) (show 1 ≤ d by omega))]
    rw [dx]
    norm_num [Nat.factorial]
    ring
  have c1 : (capacity 4 d : ℚ) = (x+201) * (x+202) * (x+203) * (x+204)/24 := by
    rw [capacity,choose4 (by omega),Nat.cast_add]
    rw [dx]
    norm_num [Nat.factorial]
    ring
  have c2 : (capacity 4 (d-1) : ℚ) = (x+200) * (x+201) * (x+202) * (x+203)/24 := by
    rw [capacity,choose4 (by omega),Nat.cast_add]
    rw [show ((d-1 : ℕ) : ℚ) = (d : ℚ)-1 by
      simpa using (Nat.cast_sub (R := ℚ) (show 1 ≤ d by omega))]
    rw [dx]
    norm_num [Nat.factorial]
    ring
  have c3 : (capacity 5 (d-3) : ℚ) = (x+198) * (x+199) * (x+200) * (x+201) * (x+202)/120 := by
    rw [capacity,choose5 (by omega),Nat.cast_add]
    rw [show ((d-3 : ℕ) : ℚ) = (d : ℚ)-3 by
      simpa using (Nat.cast_sub (R := ℚ) (show 3 ≤ d by omega))]
    rw [dx]
    norm_num [Nat.factorial]
    ring
  have c4 : (capacity 4 (d-2) : ℚ) = (x+199) * (x+200) * (x+201) * (x+202)/24 := by
    rw [capacity,choose4 (by omega),Nat.cast_add]
    rw [show ((d-2 : ℕ) : ℚ) = (d : ℚ)-2 by
      simpa using (Nat.cast_sub (R := ℚ) (show 2 ≤ d by omega))]
    rw [dx]
    norm_num [Nat.factorial]
    ring
  have c5 : (capacity 2 d : ℚ) = (x+201) * (x+202)/2 := by
    rw [capacity,choose2,Nat.cast_add]
    rw [dx]
    ring
  have c6 : (capacity 3 (d-1) : ℚ) = (x+200) * (x+201) * (x+202)/6 := by
    rw [capacity,choose3 (by omega),Nat.cast_add]
    rw [show ((d-1 : ℕ) : ℚ) = (d : ℚ)-1 by
      simpa using (Nat.cast_sub (R := ℚ) (show 1 ≤ d by omega))]
    rw [dx]
    norm_num [Nat.factorial]
    ring
  refine ⟨?_,?_, ⟨?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_⟩⟩
  all_goals
    dsimp [fiveIntervals,tailLeft1,tailLeft2,tailRight1,tailBetaLower,tailNext,tailBlockBound,tailOffsetBound,CountIntervals.swap]
    simp only [tangentSize,Nat.cast_add,Nat.cast_mul,Nat.cast_one,c0,c1,c2,c3,c4,c5,c6,dx]
  · convert SharpMargins.root_ordinary_inside_positive_pos x hx using 1
    unfold SharpMargins.root_ordinary_inside_positive
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.root_ordinary_outside_positive_pos x hx using 1
    unfold SharpMargins.root_ordinary_outside_positive
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.left1_alpha_available_pos x hx using 1
    unfold SharpMargins.left1_alpha_available
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.left1_beta_nonnegative_pos x hx using 1
    unfold SharpMargins.left1_beta_nonnegative
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.left1_beta_available_pos x hx using 1
    unfold SharpMargins.left1_beta_available
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.left1_T_prefix_pos x hx using 1
    unfold SharpMargins.left1_T_prefix
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.left1_T_A_prefix_pos x hx using 1
    unfold SharpMargins.left1_T_A_prefix
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.left1_final_prefixes_pos x hx using 1
    unfold SharpMargins.left1_final_prefixes
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.left2_alpha_available_pos x hx using 1
    unfold SharpMargins.left2_alpha_available
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.left2_beta_nonnegative_pos x hx using 1
    unfold SharpMargins.left2_beta_nonnegative
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.left2_beta_available_pos x hx using 1
    unfold SharpMargins.left2_beta_available
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.pure_left_tangent_reserve_pos x hx using 1
    unfold SharpMargins.pure_left_tangent_reserve
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.pure_left_cone_reserve_pos x hx using 1
    unfold SharpMargins.pure_left_cone_reserve
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.left2_T_G_prefixes_pos x hx using 1
    unfold SharpMargins.left2_T_G_prefixes
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.left2_T_G_A_prefix_pos x hx using 1
    unfold SharpMargins.left2_T_G_A_prefix
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.left2_final_prefix_pos x hx using 1
    unfold SharpMargins.left2_final_prefix
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.right1_alpha_available_pos x hx using 1
    unfold SharpMargins.right1_alpha_available
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.right1_beta_nonnegative_pos x hx using 1
    unfold SharpMargins.right1_beta_nonnegative
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.right1_beta_available_pos x hx using 1
    unfold SharpMargins.right1_beta_available
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.right1_all_early_prefixes_pos x hx using 1
    unfold SharpMargins.right1_all_early_prefixes
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.right1_final_cone_prefix_pos x hx using 1
    unfold SharpMargins.right1_final_cone_prefix
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.terminal_epsilon_available_pos x hx using 1
    unfold SharpMargins.terminal_epsilon_available
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.terminal_beta_nonnegative_pos x hx using 1
    unfold SharpMargins.terminal_beta_nonnegative
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.terminal_beta_available_pos x hx using 1
    unfold SharpMargins.terminal_beta_available
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.terminal_all_early_prefixes_pos x hx using 1
    unfold SharpMargins.terminal_all_early_prefixes
    ring_nf
    field_simp (disch := positivity); ring
  · convert SharpMargins.terminal_final_cone_prefix_pos x hx using 1
    unfold SharpMargins.terminal_final_cone_prefix
    ring_nf
    field_simp (disch := positivity); ring

end
end BDD.GeneralDegree.DegreeFive
