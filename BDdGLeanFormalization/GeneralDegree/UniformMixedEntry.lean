module

public import BDdGLeanFormalization.GeneralDegree.UniformMixedArithmetic

/-! # Exact entry inequalities for the moderate mixed continuation -/

namespace BDD.GeneralDegree.UniformMixed

@[expose] public section

theorem capacity_height_step (q h : ℕ) :
    (h+1)*capacity q (h+1) = (q+h+1)*capacity q h := by
  have he := Nat.choose_mul_succ_eq (q+h) q
  rw [show q+h+1-q=h+1 by omega] at he
  unfold capacity
  rw [show q+(h+1)=q+h+1 by omega]
  simpa only [Nat.mul_comm] using he.symm

theorem right_height_step {q : ℕ} (hq : 1 ≤ q) (h : ℕ) :
    ((h : ℤ)+1)*R q (h+1) = ((q : ℤ)+h)*R q h := by
  have he := capacity_height_step (q-1) h
  rw [show q-1+h+1=q+h by omega] at he
  exact_mod_cast he

theorem right_degree_step {q : ℕ} (hq : 1 ≤ q) (h : ℕ) :
    (q : ℤ)*R (q+1) h = ((q : ℤ)+h)*R q h := by
  have he := Nat.choose_mul_succ_eq (q-1+h) h
  rw [show q-1+h+1=q+h by omega,show q+h-h=q by omega] at he
  have ha : capacity (q-1) h = (q-1+h).choose h := Nat.choose_symm_add
  have hb : capacity q h = (q+h).choose h := Nat.choose_symm_add
  rw [← ha, ← hb] at he
  rw [show R (q+1) h = (capacity q h : ℤ) from rfl]
  exact_mod_cast (by simpa only [Nat.mul_comm] using he.symm :
    q*capacity q h=(q+h)*capacity (q-1) h)

theorem choose_two_scaled (n : ℕ) :
    2*(n.choose 2 : ℤ) = (n : ℤ)*((n : ℤ)-1) := by
  cases n with
  | zero => norm_num
  | succ n =>
    have h := Nat.choose_succ_right_eq (n+1) 1
    rw [Nat.choose_one_right, Nat.add_sub_cancel] at h
    have h' : (((n+1).choose 2 : ℕ) : ℤ)*2 = ((n : ℤ)+1)*n := by exact_mod_cast h
    push_cast
    linarith only [h']

theorem choose_three_scaled {n : ℕ} (hn : 2 ≤ n) :
    6*(n.choose 3 : ℤ) = (n : ℤ)*((n : ℤ)-1)*((n : ℤ)-2) := by
  have h := Nat.choose_succ_right_eq n 2
  have h' : (n.choose 3 : ℤ)*3 = (n.choose 2 : ℤ)*((n : ℤ)-2) := by
    have hz : (n.choose 3 : ℤ)*3 = (n.choose 2 : ℤ)*((n-2 : ℕ) : ℤ) := by exact_mod_cast h
    rwa [Nat.cast_sub hn] at hz
  linear_combination 2*h'+((n : ℤ)-2)*choose_two_scaled n

theorem choose_four_scaled {n : ℕ} (hn : 3 ≤ n) :
    24*(n.choose 4 : ℤ) = (n : ℤ)*((n : ℤ)-1)*((n : ℤ)-2)*((n : ℤ)-3) := by
  have h := Nat.choose_succ_right_eq n 3
  have h' : (n.choose 4 : ℤ)*4 = (n.choose 3 : ℤ)*((n : ℤ)-3) := by
    have hz : (n.choose 4 : ℤ)*4 = (n.choose 3 : ℤ)*((n-3 : ℕ) : ℤ) := by exact_mod_cast h
    rwa [Nat.cast_sub hn] at hz
  linear_combination 6*h'+((n : ℤ)-3)*choose_three_scaled (by omega : 2 ≤ n)

theorem local_five {h : ℕ} (hh : 40 ≤ h) : LocalSize 5 h := by
  let x : ℤ := h
  let y := x-40
  have hx : (40 : ℤ) ≤ x := by change _ ≤ (h : ℤ); exact_mod_cast hh
  have hy : 0 ≤ y := by dsimp [y]; omega
  have hr := choose_four_scaled (n := 4+h) (by omega)
  change 24*R 5 h = ((4+h : ℕ) : ℤ)*(((4+h : ℕ) : ℤ)-1)*
    (((4+h : ℕ) : ℤ)-2)*(((4+h : ℕ) : ℤ)-3) at hr
  push_cast at hr
  change R 5 h*(x^2-x-5)>5*(x^2-1)*(4*x+1)*(4*x)
  have he : 24*(R 5 h*(x^2-x-5)-5*(x^2-1)*(4*x+1)*(4*x)) =
      y^6+249*y^5+23900*y^4+1119485*y^3+25859919*y^2+240865726*y+123398520 := by
    dsimp [y]
    linear_combination (x^2-x-5)*hr
  have hp : 0 < y^6+249*y^5+23900*y^4+1119485*y^3+25859919*y^2+240865726*y+123398520 := by positivity
  omega

private theorem right_five_bound {h : ℕ} (hh : 60 ≤ h) : 10*5^3*(h : ℤ)^2 < 9*R 5 h := by
  induction h, hh using Nat.le_induction with
  | base =>
    change 10*5^3*(60 : ℤ)^2 < 9*(capacity 4 60 : ℤ)
    rw [← replayCapacity_eq]
    decide +kernel
  | succ h hh ih =>
    let x : ℤ := h
    have hx : (60 : ℤ) ≤ x := by change _ ≤ (h : ℤ); exact_mod_cast hh
    have hx' : 0 < x+5 := by omega
    have hr : (x+1)*R 5 (h+1) = (x+5)*R 5 h := by
      have he := right_height_step (by decide : 1 ≤ 5) h
      norm_num at he
      simpa only [add_comm (5 : ℤ) (h : ℤ)] using he
    change 10*5^3*x^2 < 9*R 5 h at ih
    have hstep : (x+1)^3 ≤ (x+5)*x^2 := by
      have hp : 0 ≤ (x-2)^2 := sq_nonneg _
      nlinarith only [hp,hx]
    have h := mul_lt_mul_of_pos_left ih hx'
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ x+1 by omega)
    push_cast
    have hm := mul_le_mul_of_nonneg_left hstep (show (0 : ℤ) ≤ 10*5^3 by norm_num)
    linarith only [hr,h,hm]

private theorem right_uniform_bound {q h : ℕ} (hq : 5 ≤ q) (hh : 60 ≤ h) :
    10*(q : ℤ)^3*(h : ℤ)^2 < 9*R q h := by
  induction q, hq using Nat.le_induction with
  | base => exact right_five_bound hh
  | succ q hq ih =>
    let x : ℤ := h
    let d : ℤ := q
    have hx : (60 : ℤ) ≤ x := by change _ ≤ (h : ℤ); exact_mod_cast hh
    have hd : (5 : ℤ) ≤ d := by change _ ≤ (q : ℤ); exact_mod_cast hq
    have hs : 0 < d+x := by omega
    have hr : d*R (q+1) h = (d+x)*R q h := right_degree_step (by omega) _
    change 10*d^3*x^2 < 9*R q h at ih
    have hx' : 5 ≤ x := by omega
    have hstep : (d+1)^3 ≤ d^2*(d+x) := by
      have hm := mul_le_mul_of_nonneg_left hx' (sq_nonneg d)
      nlinarith only [hm,sq_nonneg (d-5),hd]
    have hi := mul_lt_mul_of_pos_left ih hs
    have hstep' := mul_le_mul_of_nonneg_left hstep (show 0 ≤ 10*d*x^2 by positivity)
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ d by omega)
    push_cast
    linarith only [hr,hi,hstep']

theorem local_moderate {q h : ℕ} (hq : 5 ≤ q) (hQ : q ≤ 259) (hh : 60 ≤ h) :
    LocalSize q h := by
  let x : ℤ := h
  let d : ℤ := q
  let T := (d-1)*x+1
  let Δ := x^2-x-d
  have hx : (60 : ℤ) ≤ x := by change _ ≤ (h : ℤ); exact_mod_cast hh
  have hd : (5 : ℤ) ≤ d := by change _ ≤ (q : ℤ); exact_mod_cast hq
  have hD : d ≤ 259 := by change (q : ℤ) ≤ _; exact_mod_cast hQ
  have hΔ : 9*(x^2-1)<10*Δ := by
    dsimp [Δ]
    nlinarith only [sq_nonneg (x-60),hx,hD]
  have hs : 0 < x^2-1 := by nlinarith only [sq_nonneg (x-60),hx]
  have hΔ' : 0 < Δ := by omega
  have hR : 10*d^3*x^2 < 9*R q h := right_uniform_bound hq hh
  have ha := mul_lt_mul_of_pos_right hR hΔ'
  have hb := mul_lt_mul_of_pos_right hΔ (show 0 < d^3*x^2 by positivity)
  have h1 : 0 < T := by
    have hp := mul_pos (show 0 < d-1 by omega) (show 0 < x by omega)
    dsimp [T]; omega
  have h2 : T < d*x := by dsimp [T]; linarith only [hx]
  have h4 : (d-1)*x ≤ d*x := by linarith only [hx]
  have hm := mul_lt_mul_of_lt_of_le_of_nonneg_of_pos h2 h4 h1.le (show 0 < d*x by positivity)
  have hm' := mul_lt_mul_of_pos_left hm (show 0 < 9*d*(x^2-1) by positivity)
  change R q h*Δ>d*(x^2-1)*T*((d-1)*x)
  linarith only [ha,hb,hm']

def potential (q H h : ℕ) : ℤ :=
  (q : ℤ)*((q : ℤ)-1)*((h : ℤ)*(h+1)-(H : ℤ)*(H+1))+2*R q H

def EntryPotential (q H h : ℕ) : Prop :=
  ((q : ℤ)*h+1)*potential q H h ≤ 2*(q : ℤ)*N q h

def EntryReserve (q h : ℕ) : Prop :=
  8*(q : ℤ)*((q : ℤ)-1)*(h : ℤ)*(h+1)^2 ≤ 7*N q h

theorem potential_step {q H h : ℕ} (hh : 1 ≤ h) :
    potential q H h = potential q H (h-1)+2*(q : ℤ)*((q : ℤ)-1)*h := by
  unfold potential
  rw [Nat.cast_sub hh]
  push_cast
  ring

theorem entry_propagates {q H J h : ℕ} (hq : 5 ≤ q) (hH : 4 ≤ H) (hJ : H ≤ J)
    (hs : LocalSize q H) (hj : J ≤ h)
    (hP : EntryPotential q H J) (hB : EntryReserve q J) :
    EntryPotential q H h ∧ EntryReserve q h := by
  let d : ℤ := q
  let y : ℤ := H
  let C := 2*R q H-d*(d-1)*y*(y+1)
  have hd : (5 : ℤ) ≤ d := by change _ ≤ (q : ℤ); exact_mod_cast hq
  have hy : (4 : ℤ) ≤ y := by change _ ≤ (H : ℤ); exact_mod_cast hH
  have hC : 0 ≤ C := by
    have hr : d*((d-1)*y+1)*(((d-1)*y+1)-1) < R q H :=
      (right_large hq (by omega) hs).1
    have hm := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ d-1 by omega) (show 0 ≤ y by omega)
    have h0 : 0 ≤ d-1 := by omega
    have h := mul_le_mul_of_nonneg_left (show y+1 ≤ 2*((d-1)*y+1) by linarith only [hm,hy])
      (show 0 ≤ d*(d-1)*y by positivity)
    dsimp [C]
    linarith only [hr,h]
  induction h, hj using Nat.le_induction with
  | base => exact ⟨hP,hB⟩
  | succ h hj ih =>
    let x : ℤ := h
    let t := d*x+1
    let t' := d*(x+1)+1
    let P := potential q H h
    let P' := potential q H (h+1)
    have hx : (4 : ℤ) ≤ x := by change _ ≤ (h : ℤ); exact_mod_cast (show 4 ≤ h by omega)
    have hs0 : 0 ≤ d-1 := by omega
    have hp : 0 ≤ P := by
      have he : P = d*(d-1)*x*(x+1)+C := by dsimp [P,potential,C]; ring
      rw [he]
      positivity
    have hrec : (x+1)*N q (h+1) = (d+x+1)*N q h := by
      dsimp [x,d]
      exact_mod_cast capacity_height_step q h
    have hPP : P'*x ≤ P*(x+2) := by
      have h := mul_nonneg (show (0 : ℤ) ≤ 2 by decide) hC
      dsimp [P,P',potential,C] at h ⊢
      linarith only [h]
    have hpoly : t'*(x+1)*(x+2) ≤ (d+x+1)*t*x := by
      let v := d-5
      let w := x-4
      have hv : 0 ≤ v := by dsimp [v]; omega
      have hw : 0 ≤ w := by dsimp [w]; omega
      apply sub_nonneg.mp
      calc
        _ = v^2*w^2+8*v^2*w+16*v^2+7*v*w^2+52*v*w+94*v+10*w^2+58*w+60 := by
          dsimp [v,w,t,t']; ring
        _ ≥ 0 := by positivity
    constructor
    · have h1 := mul_le_mul_of_nonneg_left hPP (show 0 ≤ t'*(x+1) by dsimp [t']; positivity)
      have h2 := mul_le_mul_of_nonneg_right hpoly hp
      have h3 : t'*(x+1)*P' ≤ (d+x+1)*t*P := by
        apply le_of_mul_le_mul_right _ (show 0 < x by omega)
        linarith only [h1,h2]
      have h4 : t*P ≤ 2*d*N q h := ih.1
      have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ d+x+1 by positivity)
      unfold EntryPotential
      push_cast
      change t'*P' ≤ 2*d*N q (h+1)
      apply le_of_mul_le_mul_left _ (show 0 < x+1 by omega)
      have hr := congrArg (fun a : ℤ => 2*d*a) hrec
      linarith only [h3,h5,hr]
    · have h1 : (x+2)^2 ≤ x*(d+x+1) := by
        have hm := mul_le_mul_of_nonneg_right (show (2 : ℤ) ≤ d-3 by omega) (show 0 ≤ x by omega)
        linarith only [hm,hx]
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 8*d*(d-1)*(x+1)^2 by positivity)
      have h3 : 8*d*(d-1)*x*(x+1)^2 ≤ 7*N q h := ih.2
      have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ d+x+1 by positivity)
      unfold EntryReserve
      push_cast
      change 8*d*(d-1)*(x+1)*(x+1+1)^2 ≤ 7*N q (h+1)
      apply le_of_mul_le_mul_left _ (show 0 < x+1 by omega)
      have hr := congrArg (fun a : ℤ => 7*a) hrec
      linarith only [hr,h2,h4]

private def entryCheck (q H J : ℕ) : Bool :=
  decide ((q*J+1)*(q*(q-1)*(J*(J+1)-H*(H+1))+2*replayCapacity (q-1) H)
      ≤ 2*q*replayCapacity q J) &&
  decide (8*q*(q-1)*J*(J+1)^2 ≤ 7*replayCapacity q J)

private theorem entryCheck_sound {q H J : ℕ} (hq : 1 ≤ q) (hh : H ≤ J)
    (h : entryCheck q H J = true) : EntryPotential q H J ∧ EntryReserve q J := by
  have he := Nat.mul_le_mul hh (by omega : H+1 ≤ J+1)
  simp only [entryCheck,Bool.and_eq_true,decide_eq_true_eq,replayCapacity_eq] at h
  obtain ⟨h1,h2⟩ := h
  have hz1 := Int.ofNat_le.mpr h1
  have hz2 := Int.ofNat_le.mpr h2
  push_cast [Nat.cast_sub he,Nat.cast_sub hq] at hz1 hz2
  exact ⟨hz1,hz2⟩

theorem entry_five : EntryPotential 5 41 64 ∧ EntryReserve 5 64 :=
  entryCheck_sound (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 1200000 in
private theorem entryChecks_moderate : ∀ i : Fin 254, entryCheck (6+i.val) 61 88 = true := by
  decide +kernel

theorem entry_common {q : ℕ} (hq : 6 ≤ q) (hQ : q ≤ 259) :
    EntryPotential q 61 88 ∧ EntryReserve q 88 := by
  let i : Fin 254 := ⟨q-6,by omega⟩
  have he : 6+i.val=q := by dsimp [i]; omega
  exact entryCheck_sound (by omega) (by decide) (he ▸ entryChecks_moderate i)

end
end BDD.GeneralDegree.UniformMixed
