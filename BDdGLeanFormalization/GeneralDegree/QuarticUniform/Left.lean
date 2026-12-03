module

public import BDdGLeanFormalization.GeneralDegree.QuarticUniform.Prefixes
public import BDdGLeanFormalization.GeneralDegree.QuarticUniform.Rounding
import Mathlib.Tactic

/-! # The two checked left transitions and the quartic funnel endpoint -/

namespace BDD.GeneralDegree.QuarticUniform

open SmallBlocks UniformRoot Margins
open UniformMixed (N L R)

@[expose] public section

structure LeftEntry (d r : ℕ) (C : QuarticCounts d r) where
  first : InternalStep
  second : InternalStep
  middle : MixedState
  leaf : MixedState
  right₁ : RightSystem
  right₂ : RightSystem
  first_check : first.check (leftRoot C) = some (middle,right₁)
  second_check : second.check middle = some (leaf,right₂)
  middle_degree : middle.degree = 4
  middle_height : middle.height = d-2
  middle_tag : middle.tag = .cone
  middle_dual : middle.dual = false
  middle_blocks : middle.blocks = blocks C.u C.v
  leaf_blocks : leaf.blocks = []
  leaf_valid : leaf.validBudget [] = true
  funnel : Terminal.check leaf .funnel4 = true
  tangent_reserve : 2*(d-3)^2 ≤ leaf.tangents

private theorem left_cone_budget {h a u v α β j : ℕ}
    (hh : 1 ≤ h)
    (hL : ((HyperplaneBudgets.leftBudget 4 h a α β+j*h : ℕ) : ℤ) = L 4 h)
    (hJ : j = 3*u+4*v) :
    (nominal ⟨4,h-1,α,a-α+β,blocks u v,.cone,false,0⟩
      (projectionList u v (fun i => coneProjection i (h-1))) : ℤ) = L 4 h := by
  rw [nominal_eq]
  change ((α*tangentSize 4 (h-1)+(a-α+β)*(h-1+1)+
      u*(3*(h-1+1))+v*(4*(h-1+1)) : ℕ) : ℤ) = _
  rw [Nat.sub_add_cancel hh]
  change ((HyperplaneBudgets.leftBudget 4 h a α β+u*(3*h)+v*(4*h) : ℕ):ℤ) = _
  rw [show HyperplaneBudgets.leftBudget 4 h a α β + u*(3*h)+v*(4*h) =
    HyperplaneBudgets.leftBudget 4 h a α β+j*h by rw [hJ]; ring]
  exact hL

private theorem tangent_cast (h : ℕ) : (tangentSize 3 h : ℚ) = 3*(h : ℚ)+1 := by
  simp [tangentSize]

set_option maxHeartbeats 1500000 in
theorem left_entry {d r : ℕ} (C : QuarticCounts d r) (hd : 5000 ≤ d)
    (hr : (RootKey.mk 4 d r).critical) : Nonempty (LeftEntry d r C) := by
  let h := d-1
  let a := C.a
  let b := C.b-C.marked
  let u := C.u
  let v := C.v
  let J := C.marked
  let m := 5*u+2*v
  let e := rootOffset 4 d r
  let D : ℚ := 4*(d : ℚ)+1
  let s : ℚ := (h : ℚ)+4
  have hdq : (5000:ℚ) ≤ d := by exact_mod_cast hd
  have hh : 9 ≤ h := by dsimp [h]; omega
  have hcast : (h : ℚ) = (d : ℚ)-1 := Nat.cast_sub (by omega)
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hs' : s = (d : ℚ)+3 := by dsimp [s]; linarith
  have hd10 : (d : ℚ)-1+1 = d := by ring
  have hd11 : (d : ℚ)-1-1 = (d : ℚ)-2 := by ring
  have he : -D ≤ (e : ℚ) ∧ (e : ℚ) ≤ D := by
    have hE := critical_offset hr
    have hn : (tangentSize 4 d : ℚ) = D := by simp [D,tangentSize]
    rw [← hn]
    dsimp [e]
    exact ⟨by exact_mod_cast hE.1.le, by exact_mod_cast hE.2.le⟩
  have hJ : J ≤ 2*d := C.marked_le hd
  have hJq : (J : ℚ) ≤ 2*(d : ℚ) := by exact_mod_cast hJ
  have hmJ : 0 ≤ (3*(J : ℚ)-(m : ℚ)) ∧ 3*(J : ℚ)-(m : ℚ) ≤ 6*(d : ℚ) := by
    have hm0 : (0:ℚ) ≤ (m : ℚ) := by positivity
    constructor
    · dsimp [J,m,QuarticCounts.marked,u,v]
      push_cast
      nlinarith only [show (0:ℚ) ≤ (C.u : ℚ) by positivity, show (0:ℚ) ≤ (C.v : ℚ) by positivity]
    · linarith only [hJq,hm0]
  have hpar := leftRoot_budget C hd
  have hb : (a : ℤ)*(4*(h : ℤ)+1)+b*((h : ℤ)+1)+(J*(h+1)+m : ℕ) = N 4 h+e := by
    rw [nominal_eq] at hpar
    change ((a*tangentSize 4 h+b*(h+1)+u*(3*(h+1)+5)+v*(4*(h+1)+2) : ℕ) : ℤ) = _ at hpar
    unfold tangentSize at hpar
    dsimp [J,QuarticCounts.marked,m,u,v] at hpar ⊢
    linear_combination hpar
  have hshift : (((J*(h+1)+m : ℕ) : ℚ)-(e : ℚ))/s-(J : ℚ) =
      ((m : ℚ)-3*(J : ℚ)-(e : ℚ))/s := by
    push_cast
    field_simp [show s ≠ 0 by dsimp [s]; positivity]
    dsimp [s]
    ring
  have hlo : (-(6*(d : ℚ)+D))/s ≤ (((J*(h+1)+m : ℕ) : ℚ)-(e : ℚ))/s-J := by
    rw [hshift]
    exact div_le_div_of_nonneg_right (by linarith only [hmJ.2,he.2]) hs
  have hhi : (((J*(h+1)+m : ℕ) : ℚ)-(e : ℚ))/s-J ≤ D/s := by
    rw [hshift]
    exact div_le_div_of_nonneg_right (by linarith only [hmJ.1,he.1]) hs
  have ha₁ := left1_alpha_available_pos d hdq
  have hb₀ := left1_beta_nonnegative_pos d hdq
  have hb₁ := left1_beta_available_pos d hdq
  have hu₁ : 0 < 4*al d/s-(h : ℚ) := by
    rw [hs',hcast]
    exact ha₁
  have hv₀ : 0 < bl d*((h : ℚ)+1)/s+(-(6*(d : ℚ)+D))/s-3*((h : ℚ)-1) := by
    rw [hs',hcast,hd10,hd11,neg_div,add_div]
    unfold left1_beta_nonnegative beta1lo at hb₀
    dsimp [D]
    linarith only [hb₀]
  have hv₁ : 0 < 3*bl d/s-D/s := by
    rw [hs',← sub_div]
    exact hb₁
  obtain ⟨S,hAl,hAu,hBl,hChild,hRight⟩ :=
    split_with_bounds (shift := 0) (by omega : 1 ≤ h) hb (al d) (au d) (bl d)
      _ _ C.a_lower C.a_upper (C.ordinary_outside_lower hd) hlo hhi
      (by simpa using hu₁) (by simpa using hv₀) (by simpa using hv₁)
  have hAl' : a1lo d ≤ (S.alpha : ℚ) := by
    change al d*(h : ℚ)/s+(0 : ℚ)*(h : ℚ) ≤ (S.alpha : ℚ) at hAl
    rw [hs',hcast] at hAl
    simpa [a1lo] using hAl
  have hAu' : (S.alpha : ℚ) ≤ a1hi d := by
    change (S.alpha : ℚ) ≤ au d*(h : ℚ)/s+(0+1 : ℚ)*(h : ℚ) at hAu
    rw [hs',hcast] at hAu
    simpa [a1hi] using hAu
  have hβlo : bl d*((h : ℚ)+1)/s+(-(6*(d : ℚ)+D))/s-3*((h : ℚ)-1) = beta1lo d := by
    rw [hs',hcast,hd10,hd11,neg_div,add_div]
    unfold beta1lo D
    ring
  have hbL : beta1lo d ≤ (S.beta : ℚ) := by
    rw [← hβlo]
    simpa using hBl
  have hB' : b1lo d ≤ ((a-S.alpha+S.beta : ℕ) : ℚ) := by
    have hh' : 4*al d/s+(bl d*((h : ℚ)+1)/s+(-(6*(d : ℚ)+D))/s-3*((h : ℚ)-1))-(h : ℚ) ≤
        ((a-S.alpha+S.beta : ℕ) : ℚ) := by simpa using hChild
    rw [hβlo,hs',hcast] at hh'
    exact hh'
  change ((a-S.alpha : ℕ):ℚ) ≤ 4*au d/s at hRight
  let p := fun j => enhancedProjection j h
  have hP : ∀ j, localProjection 4 h .enhanced false j.block = some (p j) :=
    fun j => localProjection_enhanced j (by omega)
  have hSL : ((HyperplaneBudgets.leftBudget 4 h a S.alpha S.beta+u*(p .five).left+v*(p .two).left : ℕ) : ℤ)
      = L 4 h := by
    rw [show HyperplaneBudgets.leftBudget 4 h a S.alpha S.beta+u*(p .five).left+v*(p .two).left =
        HyperplaneBudgets.leftBudget 4 h a S.alpha S.beta+J*h by
      change _+u*(3*h)+v*(4*h) = _+J*h
      dsimp [J,QuarticCounts.marked,u,v]
      ring]
    exact S.left
  have hSR := split_budget (q := 4) (h := h) (u := u) (v := v) (e := e)
    (by decide) (by omega) S.alpha_le S.beta_le hP hpar hSL
  change ((HyperplaneBudgets.rightBudget 4 h a b S.alpha S.beta+u*8+v*6 : ℕ) : ℤ) = R 4 h+e at hSR
  have hrt : (capacity 3 h : ℚ) = capRleft1 d := cap_left_right₁ (by omega)
  have ht : (tangentSize 3 h : ℚ) = 3*(d : ℚ)-2 := tangent_cast h |>.trans (by rw [hcast]; ring)
  have hfirst : ((a-S.alpha : ℕ):ℚ)*(tangentSize 3 h : ℚ)+(tangentSize 3 h : ℚ)*((tangentSize 3 h : ℚ)-1) <
      capacity 3 h := by
    have h := left1_tangent_prefix_pos d hdq
    rw [ht,hrt]
    rw [hs'] at hRight
    have hp := mul_le_mul_of_nonneg_right hRight (show 0 ≤ 3*(d : ℚ)-2 by linarith)
    unfold left1_tangent_prefix at h
    linarith only [hp,h]
  have hmiddle : (e : ℚ)+(tangentSize 3 h : ℚ)*h < (S.beta : ℚ)+4*(S.alpha : ℚ) := by
    have h := left1_cone_and_constant_prefixes_pos d hdq
    rw [ht,hcast]
    unfold left1_cone_and_constant_prefixes at h
    dsimp [D] at he
    linarith only [h,he.2,hbL,hAl']
  have hlast : (e : ℚ)+3*(tangentSize 3 h : ℚ) < (S.beta : ℚ) := by
    have h := left1_final_cofactor_prefix_pos d hdq
    rw [ht]
    unfold left1_final_cofactor_prefix at h
    dsimp [D] at he
    linarith only [h,he.2,hbL]
  have hrect := left_enhanced_rect hh hSR hfirst hmiddle hlast
  let a₁ := S.alpha
  let b₁ := a-S.alpha+S.beta
  let h₂ := h-1
  let mid : MixedState := ⟨4,h₂,a₁,b₁,blocks u v,.cone,false,0⟩
  let pp := fun j => coneProjection j h₂
  have h₂d : h₂ = d-2 := by dsimp [h₂,h]; omega
  have hmP : mid.projections = some (projectionList u v pp) :=
    projections_eq rfl (fun j => localProjection_cone j (show 5 ≤ h₂ by omega))
  have hmB : (nominal mid (projectionList u v pp) : ℤ) = N 4 h₂ :=
    left_cone_budget (by omega) S.left rfl
  have hmV : mid.validBudget (projectionList u v pp) = true :=
    valid_of_budget rfl (show 2 ≤ 4 by decide) (show 2 ≤ h₂ by omega) (hmB.trans (add_zero _).symm)
  have hparV : (leftRoot C).validBudget (projectionList u v p) = true :=
    valid_of_budget rfl (show 2 ≤ 4 by decide) (show 2 ≤ h by omega) hpar
  have hc₁ := checked_split (q := 4) (u := u) (v := v) (e := e) (c := true)
    (by omega) S.alpha_le S.beta_le hP (fun _ => rfl) hparV hSL hmP hmV hrect
  have hB₂ : (a₁ : ℤ)*(4*(h₂ : ℤ)+1)+b₁*((h₂ : ℤ)+1)+(J*(h₂+1) : ℕ) = N 4 h₂+0 := by
    rw [nominal_eq] at hmB
    change ((a₁*tangentSize 4 h₂+b₁*(h₂+1)+u*(3*(h₂+1))+v*(4*(h₂+1)) : ℕ) : ℤ) = _ at hmB
    unfold tangentSize at hmB
    dsimp [J,QuarticCounts.marked,u,v]
    push_cast at hmB ⊢
    linear_combination hmB
  let s₂ : ℚ := (h₂ : ℚ)+4
  have h₂q : (h₂ : ℚ) = (d : ℚ)-2 := by rw [h₂d,Nat.cast_sub (show 2 ≤ d by omega)]; rfl
  have hd20 : (d : ℚ)-2+1 = (d : ℚ)-1 := by ring
  have hd21 : (d : ℚ)-2-1 = (d : ℚ)-3 := by ring
  have hs₂ : s₂ = (d : ℚ)+2 := by dsimp [s₂]; linarith
  have hs₂0 : 0 ≤ s₂ := by dsimp [s₂]; positivity
  have hl2 : (0:ℚ) ≤ ((((J*(h₂+1)) : ℕ) : ℚ)-(0:ℤ))/s₂-0 := by
    simp only [Int.cast_zero,sub_zero]
    positivity
  have hu2 : ((((J*(h₂+1)) : ℕ) : ℚ)-(0:ℤ))/s₂-0 ≤ 2*(d : ℚ)*((h₂ : ℚ)+1)/s₂ := by
    push_cast
    simp only [sub_zero]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hJq (show 0 ≤ (h₂ : ℚ)+1 by positivity)) hs₂0
  have hα₂ : 0 < 4*a1lo d/s₂-2*(h₂ : ℚ) := by
    rw [hs₂,h₂q]
    exact left2_alpha_available_pos d hdq
  have hβ₂ : 0 < b1lo d*((h₂ : ℚ)+1)/s₂-6*((h₂ : ℚ)-1) := by
    rw [hs₂,h₂q,hd20,hd21]
    exact left2_beta_nonnegative_pos d hdq
  have hβ₂' : 0 < 3*b1lo d/s₂-2*(d : ℚ)*((h₂ : ℚ)+1)/s₂+3*((h₂ : ℚ)-1) := by
    rw [hs₂,h₂q,hd20,hd21,← sub_div]
    exact left2_beta_available_pos d hdq
  obtain ⟨T,hA₂,_,hβT,hB₂lo,hR₂⟩ :=
    split_with_bounds (j := 0) (shift := 1) (by omega : 1 ≤ h₂) hB₂ (a1lo d) (a1hi d) (b1lo d)
      0 _ hAl' hAu' hB' hl2 hu2
      (by norm_num; linarith only [hα₂]) (by norm_num; linarith only [hβ₂])
      (by simpa using hβ₂')
  have hA₂' : a2lo d ≤ (T.alpha : ℚ) := by
    change a1lo d*(h₂ : ℚ)/s₂+(1 : ℚ)*(h₂ : ℚ) ≤ (T.alpha : ℚ) at hA₂
    rw [hs₂,h₂q] at hA₂
    simpa [a2lo] using hA₂
  have he₂ : b1lo d*((h₂ : ℚ)+1)/s₂-6*((h₂ : ℚ)-1) = beta2lo d := by
    rw [hs₂,h₂q,hd20,hd21]
    rfl
  have hβT' : beta2lo d ≤ (T.beta : ℚ) := by
    rw [← he₂]
    norm_num at hβT
    linarith only [hβT]
  have hB₂' : b2lo d ≤ ((a₁-T.alpha+T.beta : ℕ) : ℚ) := by
    have ht : 4*a1lo d/s₂+(b1lo d*((h₂ : ℚ)+1)/s₂-6*((h₂ : ℚ)-1))-2*(h₂ : ℚ) ≤
        ((a₁-T.alpha+T.beta : ℕ):ℚ) := by norm_num at hB₂lo; push_cast; linarith only [hB₂lo]
    rw [he₂,hs₂,h₂q] at ht
    exact ht
  change ((a₁-T.alpha : ℕ):ℚ) ≤ 4*a1hi d/s₂ at hR₂
  have hLP : ∀ j, localProjection 4 h₂ .cone false j.block = some (pp j) :=
    fun j => localProjection_cone j (by omega)
  have hTL : ((HyperplaneBudgets.leftBudget 4 h₂ a₁ T.alpha T.beta+u*(pp .five).left+v*(pp .two).left : ℕ) : ℤ) =
      L 4 h₂ := by simpa [pp,coneProjection] using T.left
  have hTR := split_budget (q := 4) (h := h₂) (u := u) (v := v) (e := 0) (by decide) (by omega)
    T.alpha_le T.beta_le hLP (hmB.trans (add_zero _).symm) hTL
  change ((HyperplaneBudgets.rightBudget 4 h₂ a₁ b₁ T.alpha T.beta+
    u*(3*(h₂+1))+v*(4*(h₂+1)) : ℕ) : ℤ) = R 4 h₂+0 at hTR
  have hEarly : ((a₁-T.alpha : ℕ):ℚ)*(tangentSize 3 h₂ : ℚ)+(u : ℚ)*(3*((h₂ : ℚ)+1))+
      (v : ℚ)*(4*((h₂ : ℚ)+1))+(4*((h₂ : ℚ)+1))^2 < capacity 3 h₂ := by
    have hh := left2_gadgets_and_tangent_prefixes_pos d hdq
    have hp := mul_le_mul_of_nonneg_right hR₂ (show 0 ≤ (tangentSize 3 h₂ : ℚ) by positivity)
    have hj := mul_le_mul_of_nonneg_right hJq (show 0 ≤ (h₂ : ℚ)+1 by positivity)
    dsimp [J,QuarticCounts.marked,u,v] at hj
    push_cast at hj
    rw [show (capacity 3 h₂ : ℚ) = capRleft2 d from h₂d ▸ cap_left_right₂ (by omega)]
    rw [tangent_cast,hs₂,h₂q] at hp
    rw [h₂q,hd20] at hj
    unfold left2_gadgets_and_tangent_prefixes at hh
    rw [tangent_cast,h₂q,hd20]
    dsimp [u,v]
    nlinarith only [hh,hp,hj]
  have hMid : 4*((h₂ : ℚ)+1)*h₂ < (T.beta : ℚ)+4*(T.alpha : ℚ) := by
    rw [h₂q]
    have he := left2_cone_prefix_pos d hdq
    unfold left2_cone_prefix at he
    linarith only [he,hβT',hA₂']
  have hLast : 3*(4*((h₂ : ℚ)+1)) < (T.beta : ℚ) := by
    rw [h₂q]
    have he := left2_final_cofactor_prefix_pos d hdq
    unfold left2_final_cofactor_prefix at he
    linarith only [he,hβT']
  have hrect₂ := left_cone_rect (a := a₁) (b := b₁) (u := u) (v := v) (by omega)
    (hTR.trans (add_zero _)) hEarly hMid hLast
  let leaf : MixedState := ⟨4,h₂-1,T.alpha,a₁-T.alpha+T.beta,[],.cone,false,0⟩
  have hLeafB : (nominal leaf [] : ℤ) = L 4 h₂ := by
    simpa [nominal,leaf,HyperplaneBudgets.leftBudget,tangentSize,Nat.sub_add_cancel (show 1 ≤ h₂ by omega)] using T.left
  have hLeafV : leaf.validBudget [] = true :=
    valid_of_budget (u := 0) (v := 0) rfl (show 2 ≤ 4 by decide) (show 2 ≤ h₂-1 by omega)
      (hLeafB.trans (add_zero _).symm)
  have hc₂ := checked_split (u := u) (v := v) (e := 0) (c := false) (by omega)
    T.alpha_le T.beta_le hLP (fun _ => rfl) hmV hTL (show leaf.projections = some [] from rfl) hLeafV hrect₂
  have hdleaf : h₂-1 = d-3 := by omega
  have hRes : 2*(d-3)^2 ≤ T.alpha := by
    have he := pure_left_tangent_reserve_pos d hdq
    unfold pure_left_tangent_reserve at he
    have h : 2*((d : ℚ)-3)^2 ≤ (T.alpha : ℚ) := by linarith only [he,hA₂']
    rw [← show ((d-3 : ℕ):ℚ) = (d : ℚ)-3 from Nat.cast_sub (by omega)] at h
    exact_mod_cast h
  have hF : 7*capacity 4 (h₂-1) ≤ 8*(a₁-T.alpha+T.beta)*((h₂-1)+1)^2 := by
    have hv := pure_left_cone_reserve_pos d hdq
    unfold pure_left_cone_reserve at hv
    have hp : (0:ℚ) < 8*((d : ℚ)-2)^2 :=
      mul_pos (by norm_num) (pow_pos (by linarith only [hdq]) _)
    have h : 7*capFunnel d ≤ ((a₁-T.alpha+T.beta : ℕ):ℚ)*(8*((d : ℚ)-2)^2) :=
      (div_le_iff₀ hp).mp (sub_nonneg.mp hv.le |>.trans hB₂')
    rw [← cap_funnel (by omega),← h₂q] at h
    rw [Nat.sub_add_cancel (show 1 ≤ h₂ by omega),hdleaf]
    have hh : 7*(capacity 4 (d-3) : ℚ) ≤ 8*((a₁-T.alpha+T.beta : ℕ):ℚ)*(h₂ : ℚ)^2 := by
      linarith only [h]
    exact_mod_cast hh
  have hf : Terminal.check leaf .funnel4 = true := by
    have hz : leaf.projections = some [] := rfl
    have hheight : 374 ≤ leaf.height := by change 374 ≤ h₂-1; omega
    have hj : 7*replayCapacity 4 (h₂-1) ≤ 8*(a₁-T.alpha+T.beta)*(h₂-1+1)^2 := by
      rwa [replayCapacity_eq]
    simp [Terminal.check,hz,hLeafV,leaf,show 374 ≤ h₂-1 from hheight,hj]
  exact ⟨⟨⟨S.alpha,S.beta,0⟩,⟨T.alpha,T.beta,0⟩,mid,leaf,_,_,hc₁,hc₂,
    rfl,h₂d,rfl,rfl,rfl,rfl,hLeafV,hf,hRes⟩⟩

end
end BDD.GeneralDegree.QuarticUniform
