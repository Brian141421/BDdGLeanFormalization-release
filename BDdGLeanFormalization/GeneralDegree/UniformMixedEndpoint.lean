module

public import BDdGLeanFormalization.GeneralDegree.UniformMixedArithmetic

/-! # The checked paired endpoint for small tangent count -/

namespace BDD.GeneralDegree.UniformMixed

@[expose] public section

theorem paired_endpoint {q h a b : ℕ} {tag : GroupTag} {dual : Bool} (hq : 5 ≤ q) (hh : 3 ≤ h) (size : LocalSize q h)
    (ha : a ≤ h+1) (bal : Balanced q h a b) :
    ∃ β m c : ℕ, Terminal.check (state q h a b tag dual) (.paired β m c) = true := by
  let x : ℤ := h
  let A : ℤ := a
  let B : ℤ := b
  let d : ℤ := q
  let T := (d-1)*x+1
  let Q := capacity q (h-1)/h
  let m := capacity q (h-1)%h
  let β : ℤ := (Q : ℤ)-A
  let c := B-β-2*m
  have hx : (3 : ℤ) ≤ x := by change _ ≤ (h : ℤ); exact_mod_cast hh
  have hd : (5 : ℤ) ≤ d := by change _ ≤ (q : ℤ); exact_mod_cast hq
  have hdp : 0 < d := by omega
  have hxp : 0 < x := by omega
  have hu : 0 < d-1 := by omega
  have hp := mul_pos hu hxp
  have ht : 0 < T := by dsimp [T]; omega
  have ha' : A ≤ x+1 := by change (a : ℤ) ≤ (h : ℤ)+1; exact_mod_cast ha
  have hm : m < h := Nat.mod_lt _ (by omega)
  have hm' : (m : ℤ) ≤ x-1 := by
    have hz : (m : ℤ) < (h : ℤ) := by exact_mod_cast hm
    omega
  have hL : (Q : ℤ)*x + m = L q h := by
    have he : Q*h+m = capacity q (h-1) := by
      dsimp [Q,m]
      rw [Nat.mul_comm _ h, Nat.add_comm]
      exact Nat.mod_add_div _ _
    dsimp [x]
    exact_mod_cast he
  obtain ⟨hNL,hLR,_,_⟩ := capacities (by omega : 1 ≤ q) (by omega : 1 ≤ h)
  change d*L q h = x*R q h at hLR
  have he : x*(R q h-d*Q) = d*m := by
    have hh := congrArg (fun v : ℤ => d*v) hL
    linarith only [hLR,hh]
  have hQ : d*(Q : ℤ) ≤ R q h := by
    have hm0 : 0 ≤ (m : ℤ) := Int.natCast_nonneg _
    apply le_of_mul_le_mul_left _ hxp
    linarith only [he,mul_nonneg hdp.le hm0]
  have hQ' : R q h < d*(Q+1 : ℤ) := by
    apply lt_of_mul_lt_mul_left _ hxp.le
    linarith only [he,mul_le_mul_of_nonneg_left hm' hdp.le,hdp]
  have hA : d*T*(T-1)<R q h := (right_large hq hh size).1
  let y := d-5
  let z := x-3
  have hy : 0 ≤ y := by dsimp [y]; omega
  have hz : 0 ≤ z := by dsimp [z]; omega
  have hgap : T*x+x+2 < T*(T-1) := by
    apply sub_pos.mp
    calc
      _ = y^2*z^2+6*y^2*z+9*y^2+7*y*z^2+43*y*z+66*y+12*z^2+74*z+112 := by
        dsimp [y,z,T]; ring
      _ > 0 := by positivity
  have hb : T*x < β := by
    apply lt_of_mul_lt_mul_left _ hdp.le
    dsimp [β]
    have hm := mul_lt_mul_of_pos_left hgap hdp
    have ha'' := mul_le_mul_of_nonneg_left ha' hdp.le
    linarith only [hm,hQ',hA,ha'']
  have hβ0 : 0 ≤ β := (mul_nonneg ht.le hxp.le).trans hb.le
  have hright : A*T+(m : ℤ)*(2*x+1)+c*(x+1)+β = R q h := by
    have hb : A*(d*x+1)+B*(x+1)=N q h := signed_balance bal
    dsimp [c,β,T]
    linarith only [hNL,hL,hb]
  have hp1 := mul_le_mul_of_nonneg_right ha' ht.le
  have hp2 := mul_le_mul_of_nonneg_right hm' (show 0 ≤ 2*x+1 by omega)
  have hc : 0 ≤ c := by
    have hβ : d*β ≤ R q h := by
      dsimp [β]
      have ha0 : 0 ≤ A := Int.natCast_nonneg _
      linarith only [hQ,mul_nonneg hdp.le ha0]
    have hz' : (x+1)*T+(x-1)*(2*x+1) < (d-1)*T*(T-1) := by
      apply sub_pos.mp
      calc
        _ = y^3*z^2+6*y^3*z+9*y^3+12*y^2*z^2+73*y^2*z+111*y^2+
            47*y*z^2+289*y*z+444*y+58*z^2+360*z+558 := by dsimp [y,z,T]; ring
        _ > 0 := by positivity
    apply nonneg_of_mul_nonneg_right _ (show 0 < x+1 by omega)
    apply le_of_mul_le_mul_left _ hdp
    have hD := congrArg (fun z : ℤ => d*z) hright
    have hR := mul_lt_mul_of_pos_left hA hu
    have hs := mul_lt_mul_of_pos_left hz' hdp
    have hp1' := mul_le_mul_of_nonneg_left hp1 hdp.le
    have hp2' := mul_le_mul_of_nonneg_left hp2 hdp.le
    linarith only [hD,hR,hs,hβ,hp1',hp2']
  have m1 : A*T+T*(T-1) < R q h := by
    have hz' : d*x+1 < d*(T-1) := by
      apply sub_pos.mp
      calc
        _ = y^2*z+3*y^2+8*y*z+24*y+15*z+44 := by dsimp [y,z,T]; ring
        _ > 0 := by positivity
    have he : A+T-1 ≤ d*x+1 := by dsimp [T]; linarith only [ha']
    have hm := mul_lt_mul_of_pos_right (he.trans_lt hz') ht
    linarith only [hm,hA]
  have m2 : A*T+m*(2*x+1)+T*(2*x) < R q h := by
    have hz' : (x-1)*(2*x+1)+T*(2*x) < T*(T-1) := by
      apply sub_pos.mp
      calc
        _ = y^2*z^2+6*y^2*z+9*y^2+6*y*z^2+37*y*z+57*y+6*z^2+39*z+64 := by
          dsimp [y,z,T]; ring
        _ > 0 := by positivity
    linarith only [m1,hp2,hz']
  have m3 : A*T+m*(2*x+1)+c*(x+1)+T*x < R q h := by linarith only [hright,hb]
  let βn := β.toNat
  let cn := c.toNat
  have hβZ : (βn : ℤ) = β := Int.toNat_of_nonneg hβ0
  have hcZ : (cn : ℤ) = c := Int.toNat_of_nonneg hc
  have hcounts : βn+2*m+cn=b := by
    have hz : (βn : ℤ)+2*(m : ℤ)+cn=B := by rw [hβZ,hcZ]; dsimp [c]; ring
    dsimp [B] at hz
    exact_mod_cast hz
  have hleft : (a+βn)*h+m=capacity q (h-1) := by
    have hz : (A+(βn : ℤ))*x+m=L q h := by rw [hβZ]; dsimp [β]; linarith only [hL]
    dsimp [A,x] at hz
    exact_mod_cast hz
  have hr : (Terminal.pairedRight (state q h a b tag dual) βn m cn).rect = true := by
    let Tn := tangentSize (q-1) h
    have hTZ : (Tn : ℤ) = T := by
      unfold Tn tangentSize
      push_cast [Nat.cast_sub (by omega : 1 ≤ q)]
      rfl
    have hbudget : a*Tn+m*(2*h+1)+cn*(h+1)+βn=capacity (q-1) h := by
      rw [← hβZ,← hcZ] at hright
      apply Int.ofNat_inj.mp
      push_cast [hTZ]
      exact hright
    have k1 : a*Tn+Tn*(Tn-1)<capacity (q-1) h := by
      have hp : 1 ≤ Tn := by unfold Tn tangentSize; omega
      apply Int.ofNat_lt.mp
      push_cast [Nat.cast_sub hp,hTZ]
      exact m1
    have k2 : a*Tn+m*(2*h+1)+Tn*((2*h+1)-1)<capacity (q-1) h := by
      rw [Nat.add_sub_cancel]
      apply Int.ofNat_lt.mp
      push_cast [hTZ]
      exact m2
    have k3 : a*Tn+m*(2*h+1)+cn*(h+1)+Tn*((h+1)-1)<capacity (q-1) h := by
      rw [Nat.add_sub_cancel]
      rw [← hcZ] at m3
      apply Int.ofNat_lt.mp
      push_cast [hTZ]
      exact m3
    have hbig : 2*h+1 < Tn := by
      unfold Tn tangentSize
      have hm := Nat.mul_le_mul_right h (show 3 ≤ q-1 by omega)
      omega
    simpa only [Terminal.pairedRight,state,replayCapacity_eq,Bool.false_eq_true,ite_false] using
      Funnel4.rect_three hbig (by omega : h+1 < 2*h+1) (by omega) hbudget k1 k2 k3 false
  exact ⟨βn,m,cn,check_paired_state (by omega) (by omega) bal hcounts hleft hr⟩

variable {K : Type*} [Field K] [Infinite K]

theorem endpoint_achieves {q h a b : ℕ} (hi : ∀ h, PureCone.Interpolates K q h)
    {tag : GroupTag} {dual : Bool} (hq : 5 ≤ q) (hh : 3 ≤ h) (size : LocalSize q h) (ha : a ≤ h+1) (bal : Balanced q h a b) :
    OrdinaryAchieves K (state q h a b tag dual) := by
  obtain ⟨β,m,c,hr⟩ := paired_endpoint (tag := tag) (dual := dual) hq hh size ha bal
  exact (Terminal.paired_fills_of_interpolates hr (hi (h-1))).achieves rfl


end
end BDD.GeneralDegree.UniformMixed
