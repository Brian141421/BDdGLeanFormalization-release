module

public import BDdGLeanFormalization.GeneralDegree.DegreeFive.TailPrefixes
public import BDdGLeanFormalization.GeneralDegree.UniformMixedLargeBase
import Mathlib.Tactic

/-! # Checked transitions for the degree-five analytic tail -/

namespace BDD.GeneralDegree.DegreeFive
open UniformRoot UnitTransfer
open UniformMixed (N L Balanced)

@[expose] public section

structure CheckedSplit (q h a b m : ℕ) (tag : GroupTag) (dual : Bool)
    (P : Projection) (e : ℤ) extends ProjectedSplit q h a b m P e where
  checked : (InternalStep.mk alpha beta 0).check (unitState q h a b m tag dual e) =
    some (projectedChild q h a m alpha beta P dual 0, projectedRight q h a b m alpha beta P e)

private theorem tCast (q h : ℕ) : (tangentSize q h : ℚ) = (q : ℚ)*h+1 := by simp [tangentSize]

set_option maxHeartbeats 1200000 in
theorem tail_left_first {d a b m : ℕ} {e : ℤ} (hd : 200 ≤ d) (F : TailMargins d)
    (I : (fiveIntervals d).Contains a b) (hm : (m : ℚ) ≤ tailBlockBound d)
    (he : -tailOffsetBound d ≤ (e : ℚ) ∧ (e : ℚ) ≤ tailOffsetBound d)
    (bal : (unitNominal 5 (d-1) a b m .enhanced : ℤ) = N 5 (d-1)+e) :
    ∃ S : CheckedSplit 5 (d-1) a b m .enhanced false (fiveEnhanced (d-1)) e,
      (tailLeft1 d).al ≤ (S.alpha : ℚ) ∧ (S.alpha : ℚ) ≤ (tailLeft1 d).au ∧
      (tailLeft1 d).bl ≤ ((a-S.alpha+S.beta : ℕ) : ℚ) := by
  let h := d-1
  let H : ℚ := (d : ℚ)-1
  let c := tailBlockBound d
  let D := tailOffsetBound d
  let lo := (-11*c-D)/((d : ℚ)+4)
  have hden : 5+H = (d : ℚ)+4 := by dsimp [H]; ring
  have dh : (h : ℚ) = H := by
    simpa [h,H] using Nat.cast_sub (R := ℚ) (show 1 ≤ d by omega)
  have hs : 0 < 5+H := by rw [← dh]; positivity
  have corr : ((m : ℚ)*(fiveEnhanced h).nominal-(e : ℚ))/(5+(h : ℚ))-(m : ℚ)*3 =
      (-11*(m : ℚ)-e)/(5+H) := by
    simp only [fiveEnhanced,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,dh]
    field_simp [hs.ne']
    ring
  have hm0 : 0 ≤ (m : ℚ) := by positivity
  obtain ⟨ha,hb,hc,hp,hp',hp''⟩ := F.left1
  change 0 < (fiveIntervals d).al*5/(5+H)-H at ha
  change 0 < tailBetaLower 5 H (fiveIntervals d) ((-11*c-D)/(5+H)) at hb
  let T := 4*H+1
  have hT : (tangentSize 4 h : ℚ) = T := by rw [tCast,dh]; rfl
  obtain ⟨S,sA,sU,sB,sβ,sv⟩ := split_in_intervals (by decide : 5 ≤ 5)
    (show 3 ≤ h by dsimp [h]; omega) (enhancedFacts (by dsimp [h]; omega))
    (l := 3) rfl bal (fiveIntervals d) lo (D/(5+H))
    I.1 I.2.1 I.2.2.1
    (by
      simp only [Nat.cast_ofNat]
      rw [corr]
      unfold lo
      rw [← hden]
      exact div_le_div_of_nonneg_right (by linarith only [hm,he.2]) hs.le)
    (by
      simp only [Nat.cast_ofNat]
      rw [corr]
      exact div_le_div_of_nonneg_right (by linarith only [hm0,he.1]) hs.le)
    (by simpa only [dh,Nat.cast_ofNat] using ha)
    (by simpa only [dh,Nat.cast_ofNat, hden] using hb)
    (by rw [dh]; norm_num only [Nat.cast_ofNat]; exact hc)
  simp only [dh,Nat.cast_ofNat] at sA sU sB sβ sv
  change (tailLeft1 d).al ≤ (S.alpha : ℚ) at sA
  change (S.alpha : ℚ) ≤ (tailLeft1 d).au at sU
  change (tailLeft1 d).bl ≤ ((a-S.alpha+S.beta : ℕ) : ℚ) at sB
  have hT0 : 0 ≤ T := by rw [← hT]; positivity
  have hv := mul_le_mul_of_nonneg_right sv hT0
  dsimp only [lo] at sβ
  rw [← hden] at sβ
  have ck := leftEnhanced_prefix S (show 198 ≤ h by dsimp [h]; omega) bal
    (by rw [hT]; change 0 < _ at hp; linarith only [hp,hv])
    (by rw [hT,dh]; linarith only [hp',he.2,sA,sβ])
    (by rw [hT]; linarith only [hp'',he.2,sβ])
  exact ⟨⟨S,ck⟩,sA,sU,sB⟩

set_option maxHeartbeats 1200000 in
theorem tail_left_second {d a b m : ℕ} (hd : 200 ≤ d) (F : TailMargins d)
    (ha' : (tailLeft1 d).al ≤ (a : ℚ)) (hau : (a : ℚ) ≤ (tailLeft1 d).au)
    (hb' : (tailLeft1 d).bl ≤ (b : ℚ)) (hm : (m : ℚ) ≤ tailBlockBound d)
    (bal : (unitNominal 5 (d-1-1) a b m .cone : ℤ) = N 5 (d-1-1)+0) :
    ∃ S : CheckedSplit 5 (d-1-1) a b m .cone false (removalProjection 5 (d-1-1) .cone) 0,
      (tailLeft2 d).al ≤ (S.alpha : ℚ) ∧ (tailLeft2 d).bl ≤ ((a-S.alpha+S.beta : ℕ) : ℚ) := by
  let h := d-1-1
  let H : ℚ := (d : ℚ)-2
  let c := tailBlockBound d
  let P := removalProjection 5 h .cone
  have dh : (h : ℚ) = H := by
    dsimp [h,H]
    rw [Nat.cast_sub (show 1 ≤ d-1 by omega),Nat.cast_sub (show 1 ≤ d by omega)]
    push_cast
    ring
  have hH : 0 ≤ H := by rw [← dh]; positivity
  have hs : 0 < 5+H := by linarith only [hH]
  have hP : (P.nominal : ℚ) = 3*(H+1) := by simp [P,removalProjection,dh]
  have hP' : (P.right : ℚ) = 3*(H+1) := hP
  have h0 : 0 ≤ 3*(H+1) := by linarith only [hH]
  have hmul := mul_le_mul_of_nonneg_right hm h0
  obtain ⟨ha,hb,hc,_,_,hp,hp',hp''⟩ := F.left2
  obtain ⟨S,sA,_,sB,sβ,sv⟩ := split_in_intervals (by decide : 5 ≤ 5)
    (show 3 ≤ h by dsimp [h]; omega) (fiveConeFacts (by dsimp [h]; omega))
    (l := 0) (by simp [removalProjection]) bal (tailLeft1 d) 0 (3*c*(H+1)/(5+H)) ha' hau hb'
    (by simp only [show ((removalProjection 5 h .cone).nominal : ℚ) = _ from hP,dh,Int.cast_zero,Nat.cast_ofNat,Nat.cast_zero,mul_zero,sub_zero]; positivity)
    (by
      simp only [show ((removalProjection 5 h .cone).nominal : ℚ) = _ from hP,dh,Int.cast_zero,Nat.cast_ofNat,Nat.cast_zero,mul_zero,sub_zero]
      exact div_le_div_of_nonneg_right (by linarith only [hmul]) hs.le)
    (by simpa only [dh,Nat.cast_ofNat] using ha)
    (by simpa only [dh,Nat.cast_ofNat,Nat.cast_zero] using hb)
    (by
      rw [dh]
      norm_num only [Nat.cast_ofNat]
      rw [sub_div] at hc
      simpa only [mul_comm (4:ℚ) _] using hc)
  simp only [dh,Nat.cast_ofNat] at sA sB sβ sv
  change (tailLeft2 d).al ≤ (S.alpha : ℚ) at sA
  change (tailLeft2 d).bl ≤ ((a-S.alpha+S.beta : ℕ) : ℚ) at sB
  let T := 4*H+1
  have hT : (tangentSize 4 h : ℚ) = T := by rw [tCast,dh]; rfl
  have hv := mul_le_mul_of_nonneg_right sv (show 0 ≤ T by rw [← hT]; positivity)
  have ck := leftCone_prefix S (show 198 ≤ h by dsimp [h]; omega) bal
    (by
      rw [hT,show ((removalProjection 5 h .cone).right : ℚ)=3*(H+1) from hP']
      rw [← show h=d-2 by dsimp [h]; omega] at hp
      linarith only [hp,hv,hmul])
    (by rw [hT,dh]; linarith only [hp',sA,sβ])
    (by rw [hT]; linarith only [hp'',sβ])
  exact ⟨⟨S,ck⟩,sA,sB⟩

set_option maxHeartbeats 1200000 in
theorem tail_right_first {d a b m : ℕ} (hd : 200 ≤ d) (F : TailMargins d)
    (I : (fiveIntervals d).swap.Contains a b) (hm : (m : ℚ) ≤ tailBlockBound d)
    (bal : (unitNominal d 4 a b m .tangent : ℤ) = N d 4+0) :
    ∃ S : CheckedSplit d 4 a b m .tangent true (removalProjection d 4 .tangent) 0,
      (tailRight1 d).al ≤ (S.alpha : ℚ) ∧ (S.alpha : ℚ) ≤ (tailRight1 d).au ∧
      (tailRight1 d).bl ≤ ((a-S.alpha+S.beta : ℕ) : ℚ) := by
  let Q : ℚ := d
  let c := tailBlockBound d
  let t := tangentSize (d-1) 4
  let P := removalProjection d 4 .tangent
  let p := P.right
  have hQ : 200 ≤ Q := by change (200 : ℚ) ≤ (d : ℚ); exact_mod_cast hd
  have hs : 0 < Q+4 := by linarith only [hQ]
  have ht : t=4*d-3 := by simp [t,tangentSize,Nat.mul_comm _ 4]; omega
  have htZ : (t : ℚ)=4*Q-3 := by
    rw [ht,Nat.cast_sub (by omega)]
    push_cast
    rfl
  have hpZ : (p : ℚ)=12*Q-10 := by
    change ((3*t-1 : ℕ) : ℚ)=_
    rw [Nat.cast_sub (by omega)]
    push_cast
    linarith only [htZ]
  have hp : t<p := by change t<3*t-1; omega
  have hnom : (P.nominal : ℚ)=12*Q+2 := by
    change ((3*tangentSize d 4-1 : ℕ) : ℚ)=_
    rw [Nat.cast_sub (by unfold tangentSize; omega)]
    push_cast
    rw [tCast]
    dsimp [Q]
    ring
  have corr : ((m : ℚ)*P.nominal-(0:ℤ))/((d : ℚ)+4)-(m : ℚ)*3 =
      (m : ℚ)*(9*Q-10)/(Q+4) := by
    rw [hnom]
    norm_num only [Int.cast_zero,sub_zero]
    change (m : ℚ)*(12*Q+2)/(Q+4)-m*3 = _
    field_simp [hs.ne']
    ring
  have hp0 : 0 ≤ (p : ℚ) := by positivity
  have ht0 : 0 ≤ (t : ℚ) := by positivity
  have hprod := mul_le_mul_of_nonneg_right hm hp0
  have h9 : 0 ≤ 9*Q-10 := by linarith only [hQ]
  obtain ⟨ha,hb,hc,hp₁,hp₂⟩ := F.right1
  obtain ⟨S,sA,sU,sB,sβ,_⟩ := split_in_intervals (by omega : 5 ≤ d)
    (by decide : 3 ≤ 4) (tangentFacts (by omega) (by decide) true)
    (l := 3) (by simp [removalProjection]) bal (fiveIntervals d).swap 0 (c*(9*Q-10)/(Q+4))
    I.1 I.2.1 I.2.2.1
    (by
      simp only [Nat.cast_ofNat]
      rw [show (removalProjection d 4 .tangent)=P from rfl,corr]
      exact div_nonneg (mul_nonneg (by positivity) h9) hs.le)
    (by
      simp only [Nat.cast_ofNat]
      rw [show (removalProjection d 4 .tangent)=P from rfl,corr]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm h9) hs.le)
    (by simpa only [Nat.cast_ofNat] using ha)
    (by simpa only [Nat.cast_ofNat] using hb)
    (by
      rw [sub_div,mul_comm ((d : ℚ)-1)] at hc
      simpa only [Nat.cast_ofNat] using hc)
  simp only [Nat.cast_ofNat] at sA sU sB sβ
  change (S.alpha : ℚ) ≤ (tailRight1 d).au at sU
  have hvo : ((a-S.alpha : ℕ) : ℚ) ≤ (fiveIntervals d).swap.au :=
    (by exact_mod_cast Nat.sub_le a S.alpha : ((a-S.alpha : ℕ) : ℚ) ≤ a).trans I.2.1
  have hv := mul_le_mul_of_nonneg_right hvo ht0
  have hu := mul_le_mul_of_nonneg_right sU (show 0 ≤ Q by positivity)
  have ck := right_prefix S (by omega) (by decide) (tangentFacts (by omega) (by decide) true) bal
    (by change d<t ∧ 5<min p d ∧ (t<p ∨ p<d); exact ⟨by omega,lt_min (by omega) (by omega),Or.inl hp⟩)
    (u := p) (max_eq_right hp.le).symm
    (by
      change ((a-S.alpha : ℕ) : ℚ)*t+(S.alpha : ℚ)*d+(m : ℚ)*p+p*((p : ℚ)-1)<_
      rw [capacity_swap (d-1) 4, htZ,hpZ]
      rw [htZ] at hv
      rw [hpZ] at hprod
      linarith only [hp₁,hv,hu,hprod])
    (by
      change (p : ℚ)*4 < S.beta
      rw [hpZ]
      linarith only [hp₂,sβ])
  exact ⟨⟨S,ck⟩,sA,sU,sB⟩

set_option maxHeartbeats 1400000 in
theorem tail_right_second {d a b m : ℕ} (hd : 200 ≤ d) (F : TailMargins d)
    (ha' : (tailRight1 d).al ≤ (a : ℚ)) (hau : (a : ℚ) ≤ (tailRight1 d).au)
    (hb' : (tailRight1 d).bl ≤ (b : ℚ)) (hm : (m : ℚ) ≤ tailBlockBound d)
    (bal : (unitNominal d 3 a b m .cone : ℤ) = N d 3+0) :
    ∃ S : CheckedSplit d 3 a b m .cone true (removalProjection d 3 .cone) 0,
      S.alpha ≤ 1 ∧ 3*(a-S.alpha+S.beta) = (d+2-2*S.alpha).choose 2 := by
  let α : ℕ := if d%3=0 then 1 else 0
  let Q : ℚ := d
  let I := tailRight1 d
  let t := tangentSize (d-1) 3
  let T := 3*Q-2
  let c := tailBlockBound d
  have ha1 : α ≤ 1 := by unfold α; split <;> omega
  have ha1Q : (α : ℚ) ≤ 1 := by exact_mod_cast ha1
  have ht : t = 3*d-2 := by simp [t,tangentSize,Nat.mul_comm _ 3]; omega
  have htQ : (t : ℚ) = T := by
    rw [ht,Nat.cast_sub (by omega)]
    push_cast
    rfl
  have ht0 : 0 ≤ T := by rw [← htQ]; positivity
  have hQ : 200 ≤ Q := by change (200 : ℚ) ≤ (d : ℚ); exact_mod_cast hd
  obtain ⟨ha,hβ₁,hβ₂,hprefix,hlast⟩ := F.right2
  have haA : α ≤ a := by
    have h : (α : ℚ) ≤ a := by linarith only [ha,ha',ha1Q]
    exact_mod_cast h
  obtain ⟨β,hβ⟩ := dvd_sub (UniformMixed.base_residue d) (dvd_mul_right (3 : ℤ) (a : ℤ))
  have hbEq : 3*β+3*(a : ℤ)+2*((d : ℤ)-1)*(α : ℤ)=L d 3 := by
    change L d 3-2*((d : ℤ)-1)*(α : ℤ)-3*(a : ℤ)=3*β at hβ
    linarith only [hβ]
  have hbEqQ : 3*(β : ℚ)+3*(a : ℚ)+2*(Q-1)*(α : ℚ)=capacity 2 d := by
    change _ = ((capacity d 2 : ℕ) : ℤ) at hbEq
    rw [capacity_swap d 2] at hbEq
    have hz := congrArg (Int.cast : ℤ → ℚ) hbEq
    push_cast at hz
    exact hz
  have haLo := mul_nonneg (show 0 ≤ 2*(Q-1) by linarith only [hQ])
    (show 0 ≤ (α : ℚ) by positivity)
  have haHi := mul_le_mul_of_nonneg_left ha1Q
    (show 0 ≤ 2*(Q-1) by linarith only [hQ])
  have hlow : ((capacity 2 d : ℚ)-3*I.au-2*(Q-1))/3 ≤ (β : ℚ) := by
    linarith only [hbEqQ,hau,haHi]
  have hβ0Q : 0 ≤ (β : ℚ) := by linarith only [hlow,hβ₁]
  have hβbQ : (β : ℚ) ≤ (b : ℚ) := by linarith only [hbEqQ,haLo,ha',hβ₂,hb']
  have hβ0 : 0 ≤ β := by exact_mod_cast hβ0Q
  let bn := β.toNat
  have hbZ : (bn : ℤ) = β := Int.toNat_of_nonneg hβ0
  have hbQ : (bn : ℚ) = β := by exact_mod_cast hbZ
  have hbn : bn ≤ b := by
    have h : (bn : ℚ) ≤ b := hbQ ▸ hβbQ
    exact_mod_cast h
  have bgt := projected_budgets (by omega : 5 ≤ d) (by decide : 3 ≤ 3)
    (coneFacts (by omega) (by decide) true) haA hbn bal (by
      rw [hbZ]
      change ((d : ℤ)-1)*(3-1)*(α : ℤ)+3*β=L d 3-(a : ℤ)*3-(m : ℤ)*0
      linarith only [hbEq])
  let S : ProjectedSplit d 3 a b m (removalProjection d 3 .cone) 0 :=
    ⟨α,bn,haA,hbn,bgt⟩
  have hv := mul_le_mul_of_nonneg_right
    ((show ((a-α : ℕ) : ℚ) ≤ a by exact_mod_cast Nat.sub_le a α).trans hau) ht0
  have hα := mul_le_mul_of_nonneg_right ha1Q (show 0 ≤ Q by positivity)
  have hm' := mul_le_mul_of_nonneg_right hm (show 0 ≤ (12:ℚ) by norm_num)
  have ht' : T*(T-1) ≤ T^2 := by nlinarith only [ht0]
  have ck := right_prefix S (by omega) (by decide) (coneFacts (by omega) (by decide) true) bal
    (by change d<t ∧ 4<min 12 d ∧ (t<12 ∨ 12<d); exact ⟨by omega,lt_min (by decide) (by omega),Or.inr (by omega)⟩)
    (u := t) (max_eq_left (show 12 ≤ t by omega)).symm
    (by
      change ((a-α : ℕ) : ℚ)*t+(α : ℚ)*d+(m : ℚ)*12+t*((t : ℚ)-1)<_
      rw [htQ,capacity_swap (d-1) 3]
      linarith only [hprefix,hv,hα,hm',ht'])
    (by
      change (t : ℚ)*3 < (bn : ℚ)
      rw [hbQ,htQ]
      linarith only [hlast,hlow])
  refine ⟨⟨S,ck⟩,ha1,?_⟩
  change 3*(a-α+bn) = (d+2-2*α).choose 2
  rcases show α=0 ∨ α=1 by omega with he|he
  · have hz := hbEq
    rw [← hbZ,he] at hz
    change 3*(a-α+bn) = _
    rw [he]
    apply Int.ofNat_inj.mp
    push_cast
    change 3*((a+bn : ℕ) : ℤ)=((d+2).choose 2 : ℤ)
    rw [Nat.cast_add,← Nat.choose_symm_add]
    change 3*((a : ℤ)+bn)=L d 3
    norm_num at hz
    linarith only [hz]
  · have hz := hbEq
    rw [← hbZ,he] at hz
    have hd' := UniformMixed.height_two_capacity d
    have hc := UniformMixed.choose_two_scaled d
    have hsub : d+2-2*α=d := by omega
    rw [hsub]
    apply Int.ofNat_inj.mp
    have hasub : 1 ≤ a := he ▸ haA
    push_cast [he,Nat.cast_sub hasub]
    norm_num at hz
    linarith only [hz,hd',hc]

end
end BDD.GeneralDegree.DegreeFive
