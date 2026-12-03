module

public import BDdGLeanFormalization.GeneralDegree.UniformRootSharpBounds
public import BDdGLeanFormalization.GeneralDegree.UniformRootEntry
import Mathlib.Tactic

/-! # Sharp rounded intervals for the two small degrees -/

namespace BDD.GeneralDegree.UniformRoot

open UnitTransfer
open UniformMixed (N L R)

@[expose] public section

structure SharpSplit (q h a b m : ℕ) (tag : GroupTag) (e : ℤ)
    (I : CountIntervals) (c E : ℚ) where
  alpha : ℕ
  beta : ℕ
  alpha_le : alpha ≤ a
  beta_le : beta ≤ b
  budgets : RemovalBudgets q h a b m alpha beta tag e
  beta_lower : betaLower q h I E ≤ (beta : ℚ)
  outside_le : ((a-alpha : ℕ) : ℚ) ≤ (q : ℚ)*I.au/((q : ℚ)+h)
  next : (nextIntervals q h I c E (removalProjection q h tag).nominal (leftMultiplier tag)).Contains
    alpha (a-alpha+beta : ℕ)

set_option maxHeartbeats 1200000 in
theorem sharp_split {q h a b m : ℕ} {tag : GroupTag} {e : ℤ}
    (hq : 6 ≤ q) (hh : 4 ≤ h)
    (hbgt : (unitNominal q h a b m tag : ℤ) = N q h+e) (I : CountIntervals) (c E : ℚ)
    (hI : I.Contains a b) (hm : (m : ℚ) ≤ c) (he : -(E : ℚ) ≤ (e : ℚ) ∧ (e : ℚ) ≤ E)
    (hav : AvailabilityMargins q h I c E (removalProjection q h tag).nominal (leftMultiplier tag)) :
    Nonempty (SharpSplit q h a b m tag e I c E) := by
  obtain ⟨α,β,hr⟩ := rounded_of_balance hq hh hbgt
  let Q : ℚ := q
  let H : ℚ := h
  let S := Q+H
  let g := (Q-1)*(H-1)
  let G : ℚ := (removalProjection q h tag).nominal
  let ell : ℚ := leftMultiplier tag
  let C := G/S-ell
  let z := (α : ℚ)-(a : ℚ)*H/S
  have hpQ : 6 ≤ Q := by change (6:ℚ) ≤ q; exact_mod_cast hq
  have hpH : 4 ≤ H := by change (4:ℚ) ≤ h; exact_mod_cast hh
  have hH : 0 < H := by linarith
  have hQ : 0 < Q := by linarith
  have hS : 0 < S := add_pos hQ hH
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hC : 0 ≤ C := by
    dsimp [C]
    apply sub_nonneg.mpr
    apply (le_div_iff₀ hS).2
    rcases tag with _|_|_
    · have ht : 1 ≤ 3*tangentSize q h := by unfold tangentSize; omega
      unfold G ell
      simp only [leftMultiplier,removalProjection,Nat.cast_ofNat]
      rw [Nat.cast_sub (R := ℚ) ht]
      simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,tangentSize,Nat.cast_add]
      change 3*(Q+H) ≤ 3*(Q*H+1)-1
      nlinarith only [mul_nonneg (show 0 ≤ Q-6 by linarith) (show 0 ≤ H-4 by linarith),hpQ,hpH]
    · change (0:ℚ)*S ≤ G
      simpa using hG
    · change (0:ℚ)*S ≤ G
      simpa using hG
  have hz0 : 0 ≤ z := hr.lower
  have hzH : z < H := hr.upper
  have hg : 0 ≤ g := mul_nonneg (by linarith) (by linarith)
  have hg0 : 0 ≤ g/H*z := mul_nonneg (div_nonneg hg hH.le) hz0
  have hg1 : g/H*z ≤ g := by
    have hv := mul_le_mul_of_nonneg_left hzH.le (div_nonneg hg hH.le)
    rwa [div_mul_cancel₀ _ hH.ne'] at hv
  have hm0 := mul_nonneg (show 0 ≤ (m : ℚ) by positivity) hC
  have hm1 := mul_le_mul_of_nonneg_right hm hC
  have he0 := div_le_div_of_nonneg_right he.1 hS.le
  have he1 := div_le_div_of_nonneg_right he.2 hS.le
  have hy : (β : ℚ) = (b : ℚ)*(H+1)/S-(e : ℚ)/S-g/H*z+m*C := by
    have hh : (β : ℚ) = (b : ℚ)*(H+1)/S+((m : ℚ)*G-e)/S-g/H*z-(m : ℚ)*ell := hr.cone
    rw [hh]
    dsimp [C]
    ring
  have hb0 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hI.2.2.1 (by linarith : 0 ≤ H+1)) hS.le
  have hb1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hI.2.2.2 (by linarith : 0 ≤ H+1)) hS.le
  have hB : betaLower q h I E ≤ (β : ℚ) := by
    change I.bl*(H+1)/S-E/S-g ≤ (β : ℚ)
    rw [neg_div] at he0
    linarith only [hy,hb0,he1,hg1,hm0]
  have hBU : (β : ℚ) ≤ (b : ℚ)*(H+1)/S+E/S+c*C := by
    rw [neg_div] at he0
    linarith only [hy,he0,hg0,hm1]
  have hBY : (β : ℚ) ≤ b := by
    have hm := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hI.2.2.1
      (by linarith : 0 ≤ Q-1)) hS.le
    have h := hav.beta
    change 0 < I.bl*(Q-1)/S-E/S-c*C at h
    have he : (b : ℚ)*(H+1)/S+(b : ℚ)*(Q-1)/S = b := by field_simp [hS.ne']; dsimp [S]; ring
    linarith only [hm,h,hBU,he]
  have hAQl := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hI.1 hQ.le) hS.le
  have hAQu := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hI.2.1 hQ.le) hS.le
  have ha_eq : (a : ℚ)-(α : ℚ) = (a : ℚ)*Q/S-z := by
    have he : (a : ℚ)*H/S+(a : ℚ)*Q/S = a := by field_simp [hS.ne']; dsimp [S]; ring
    dsimp [z]
    linarith only [he]
  have hAx : (α : ℚ) ≤ a := by
    have h := hav.alpha
    change 0 < I.al*Q/S-H at h
    linarith only [h,hAQl,ha_eq,hzH]
  have hAx0 : 0 ≤ (α : ℚ) := by
    dsimp [z] at hz0
    linarith only [hz0,div_nonneg (mul_nonneg (show 0 ≤ (a : ℚ) by positivity) hH.le) hS.le]
  have hBx0 : 0 ≤ (β : ℚ) := hav.betaNonnegative.le.trans hB
  have hA : 0 ≤ α ∧ α ≤ a := ⟨by exact_mod_cast hAx0,by exact_mod_cast hAx⟩
  have hB' : 0 ≤ β ∧ β ≤ b := ⟨by exact_mod_cast hBx0,by exact_mod_cast hBY⟩
  obtain ⟨u,v,hu,hv,hua,hvb,F⟩ := naturals_of_rounded hq hh hbgt hr hA hB'
  have hu' : (u : ℚ) = (α : ℚ) := by exact_mod_cast hu
  have hv' : (v : ℚ) = (β : ℚ) := by exact_mod_cast hv
  have hzL := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hI.1 hH.le) hS.le
  have hzU := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hI.2.1 hH.le) hS.le
  have hev : ((a-u : ℕ) : ℚ) = (a : ℚ)-(α : ℚ) := by rw [Nat.cast_sub hua,hu']
  refine ⟨⟨u,v,hua,hvb,F,?_,?_,?_⟩⟩
  · rw [hv']; exact hB
  · rw [hev]
    change _ ≤ Q*I.au/S
    rw [mul_comm Q I.au]
    linarith only [ha_eq,hAQu,hz0]
  · unfold CountIntervals.Contains
    dsimp only [nextIntervals]
    rw [Nat.cast_add,hev,hu',hv']
    rw [neg_div] at he0
    constructor
    · change I.al*H/S ≤ (α : ℚ)
      dsimp [z] at hz0
      linarith only [hz0,hzL]
    · refine ⟨?_,?_,?_⟩
      · change (α : ℚ) ≤ I.au*H/S+H
        dsimp [z] at hzH
        linarith only [hzH,hzU]
      · change I.al*Q/S+I.bl*(H+1)/S-E/S-(H+g) ≤ (a : ℚ)-α+β
        change I.bl*(H+1)/S-E/S-g ≤ (β : ℚ) at hB
        linarith only [ha_eq,hAQl,hB,hzH]
      · change (a : ℚ)-α+β ≤ I.au*Q/S+I.bu*(H+1)/S+E/S+c*C
        linarith only [ha_eq,hAQu,hBU,hb1,hz0]

theorem SharpSplit.checked_of_prefixes {q h a b m : ℕ} {tag : GroupTag} {dual : Bool}
    {e : ℤ} {I : CountIntervals} {c E : ℚ} (S : SharpSplit q h a b m tag e I c E)
    (hq : 6 ≤ q) (hh : 4 ≤ h) (hbgt : (unitNominal q h a b m tag : ℤ) = N q h+e)
    {pieces : List (ℕ × ℕ)} {u : ℕ}
    (hperm : [(a-S.alpha,tangentSize (q-1) h),(S.alpha,q),(b-S.beta,h+1),
        (m,(removalProjection q h tag).right)].Perm pieces)
    (hs : pieces.Pairwise (fun x y => y.2 < x.2))
    (hu : ∀ x ∈ pieces, x.2 ≤ u) (hprefix : prefixMargins (capacity (q-1) h) u 0 pieces = true) :
    (InternalStep.mk S.alpha S.beta 0).check (unitState q h a b m tag dual e) =
      some (removalChild q h a m S.alpha S.beta tag dual 0,
        removalRight q h a b m S.alpha S.beta tag e) := by
  let R := removalRight q h a b m S.alpha S.beta tag e
  have hamb : R.ambient = capacity (q-1) h := replayCapacity_eq _ _
  have hR : R.rect = true := by
    apply rect_of_sorted_prefixes (s := R) (u := u) (pieces := pieces)
    · have hp : 0 < (removalProjection q h tag).right := (projection_dimensions hq hh tag).2.2.1
      have ht : 0 < tangentSize (q-1) h := Nat.succ_pos _
      by_cases hm : m = 0 <;> simp [R,removalRight,hm] <;> omega
    · rw [hamb]
      exact S.budgets.right
    · have hp := hperm.filter (fun x : ℕ × ℕ => x.1 != 0)
      by_cases hm : m = 0
      · have he : ([(a-S.alpha,tangentSize (q-1) h),(S.alpha,q),(b-S.beta,h+1),
            (m,(removalProjection q h tag).right)].filter (fun x => x.1 != 0)) =
            (R.pieces.filter (fun x => x.1 != 0)) := by
          simp [R,removalRight,hm,List.filter_cons]
        rwa [he] at hp
      · simpa [R,removalRight,hm] using hp
    · exact hs
    · exact hu
    · rwa [hamb]
  exact removal_checked hq hh S.alpha_le S.beta_le hbgt S.budgets hR

theorem SharpSplit.reserve {q h a b m : ℕ} {tag : GroupTag} {e : ℤ} {I : CountIntervals} {c E : ℚ}
    (S : SharpSplit q h a b m tag e I c E) (hh : 4 ≤ h)
    (ht : 2*((h : ℚ)-1)^2 ≤ ((nextIntervals q h I c E
      (removalProjection q h tag).nominal (leftMultiplier tag)).al))
    (hb : 7*(capacity q (h-1) : ℚ)/(8*(h : ℚ)^2) ≤ ((nextIntervals q h I c E
      (removalProjection q h tag).nominal (leftMultiplier tag)).bl)) :
    2*(h-1)^2 ≤ S.alpha ∧ UniformMixed.Reserve q (h-1) (a-S.alpha+S.beta) := by
  have hh1 : ((h-1 : ℕ) : ℚ) = (h : ℚ)-1 := by
    simpa using (Nat.cast_sub (R := ℚ) (show 1 ≤ h by omega))
  have htan := ht.trans S.next.1
  rw [← hh1] at htan
  have hcone := hb.trans S.next.2.2.1
  have hp := (div_le_iff₀ (by positivity : (0:ℚ) < 8*(h : ℚ)^2)).mp hcone
  constructor
  · exact_mod_cast htan
  · rw [UniformMixed.Reserve,show h-1+1=h by omega]
    have he : 7*(capacity q (h-1) : ℚ) ≤ 8*((a-S.alpha+S.beta : ℕ) : ℚ)*(h : ℚ)^2 := by
      nlinarith only [hp]
    exact_mod_cast he

theorem SharpSplit.nonradial {q h a b m : ℕ} {tag : GroupTag} {e : ℤ} {I : CountIntervals} {c E : ℚ}
    (S : SharpSplit q h a b m tag e I c E) :
    let p := (removalProjection q h tag).right
    let t := tangentSize (q-1) h
    ((a-S.alpha : ℕ) : ℚ)*t + (S.alpha : ℚ)*q +
      ((b-S.beta : ℕ) : ℚ)*(h+1)+(m : ℚ)*p =
      (capacity (q-1) h : ℚ)+(e : ℚ)-(S.beta : ℚ) := by
  have hbudget := S.budgets.right
  rw [nominal_removalRight] at hbudget
  dsimp only
  have h' : (((a-S.alpha)*tangentSize (q-1) h+S.alpha*q+(b-S.beta)*(h+1)+
    m*(removalProjection q h tag).right+S.beta : ℕ) : ℚ) =
      (capacity (q-1) h : ℚ)+(e : ℚ)  := by exact_mod_cast hbudget
  push_cast at h'
  linarith only [h']

theorem prefix_four {n u a b c d s t v w : ℕ}
    (hs : 1 ≤ s) (ht : 1 ≤ t) (hv : 1 ≤ v) (hw : 1 ≤ w)
    (h1 : (a : ℚ)*s+u*((s : ℚ)-1) < n)
    (h2 : (a : ℚ)*s+b*t+u*((t : ℚ)-1) < n)
    (h3 : (a : ℚ)*s+b*t+c*v+u*((v : ℚ)-1) < n)
    (h4 : (a : ℚ)*s+b*t+c*v+d*w+u*((w : ℚ)-1) < n) :
    prefixMargins n u 0 [(a,s),(b,t),(c,v),(d,w)] = true := by
  have h (z : ℕ) (hz : 1 ≤ z) : ((z-1 : ℕ) : ℚ) = (z : ℚ)-1 := by
    simpa using (Nat.cast_sub (R := ℚ) hz)
  rw [← h s hs] at h1
  rw [← h t ht] at h2
  rw [← h v hv] at h3
  rw [← h w hw] at h4
  simp only [prefixMargins,zero_add,Bool.and_eq_true,decide_eq_true_eq,and_true]
  exact ⟨by exact_mod_cast h1,by exact_mod_cast h2,by exact_mod_cast h3,by exact_mod_cast h4⟩

theorem strict_order4 {a b c d s t v w : ℕ}
    (hst : t < s) (htv : v < t) (hvw : w < v) :
    [(a,s),(b,t),(c,v),(d,w)].Pairwise (fun x y => y.2 < x.2) := by
  simp [List.pairwise_cons]
  omega

theorem sizes4 {a b c d s t v w : ℕ} (hs : t < s) (ht : v < t) (hv : w < v) :
    ∀ p ∈ [(a,s),(b,t),(c,v),(d,w)], p.2 ≤ s := by
  simp
  omega

theorem move_last_second {T : Type*} (a b c d : T) :
    [a,b,c,d].Perm [a,d,c,b] :=
  (List.Perm.swap d c []).cons b |>.cons a |>.trans
    ((List.Perm.swap d b [c]).cons a |>.trans ((List.Perm.swap c b []).cons d |>.cons a))

theorem move_last_first {T : Type*} (a b c d : T) :
    [a,b,c,d].Perm [d,a,b,c] :=
  List.perm_middle (l₁ := [a,b,c]) (l₂ := [])

theorem move_last_third {T : Type*} (a b c d : T) :
    [a,b,c,d].Perm [a,b,d,c] :=
  (List.Perm.swap d c []).cons b |>.cons a

theorem SharpSplit.left_checked {q h a b m : ℕ} {e : ℤ} {I : CountIntervals} {c E : ℚ}
    (F : SharpSplit q h a b m .enhanced e I c E)
    (hq : 6 ≤ q) (hh : 4 ≤ h) (hm : (m : ℚ) ≤ c) (he : (e : ℚ) ≤ E)
    (hbgt : (unitNominal q h a b m .enhanced : ℤ) = N q h+e)
    (hsmall : q < h+1)
    (hearly : let t : ℚ := tangentSize (q-1) h
      let p : ℚ := (removalProjection q h .enhanced).right
      (q : ℚ)*I.au/((q : ℚ)+h)*t+c*p+t*(t-1) < (capacity (q-1) h : ℚ))
    (hthird : E+(tangentSize (q-1) h : ℚ)*h <
      betaLower q h I E+(q : ℚ)*(nextIntervals q h I c E
        (removalProjection q h .enhanced).nominal (leftMultiplier .enhanced)).al)
    (hlast : E+(tangentSize (q-1) h : ℚ)*((q : ℚ)-1) < betaLower q h I E) :
    (InternalStep.mk F.alpha F.beta 0).check (unitState q h a b m .enhanced false e) =
      some (removalChild q h a m F.alpha F.beta .enhanced false 0,
        removalRight q h a b m F.alpha F.beta .enhanced e) := by
  let t := tangentSize (q-1) h
  let p := (removalProjection q h .enhanced).right
  let v := a-F.alpha
  let w := b-F.beta
  let R : ℚ := capacity (q-1) h
  have hpt : p < t := by
    have he := Nat.mul_le_mul_right h (show 5 ≤ q-1 by omega)
    simp [p,t,removalProjection,tangentSize]
    omega
  have hpA : h+1 < p := by simp [p,removalProjection]
  have hp' : (p : ℚ) < t := by exact_mod_cast hpt
  have hT : 0 ≤ (t : ℚ) := by positivity
  have hm' := mul_le_mul_of_nonneg_right hm (show 0 ≤ (p : ℚ) by positivity)
  have hv := mul_le_mul_of_nonneg_right F.outside_le hT
  have h₁ : (v : ℚ)*t+m*p+t*((t : ℚ)-1) < R := by
    change (q : ℚ)*I.au/((q : ℚ)+h)*t+c*p+t*((t : ℚ)-1) < R at hearly
    change (v : ℚ)*t ≤ _ at hv
    linarith only [hearly,hm',hv]
  have h₂ : (v : ℚ)*t+m*p+t*((p : ℚ)-1) < R := by
    nlinarith only [h₁,mul_le_mul_of_nonneg_left hp'.le hT]
  have hnom := F.nonradial
  change (v : ℚ)*t+(F.alpha : ℚ)*q+(w : ℚ)*(h+1)+(m : ℚ)*p=R+e-F.beta at hnom
  have hα := mul_le_mul_of_nonneg_left F.next.1 (show 0 ≤ (q : ℚ) by positivity)
  have h₃ : (v : ℚ)*t+m*p+(w : ℚ)*(h+1)+t*(((h+1 : ℕ) : ℚ)-1) < R := by
    push_cast
    norm_num
    linarith only [hthird,hα,F.beta_lower,he,hnom]
  have h₄ : (v : ℚ)*t+m*p+(w : ℚ)*(h+1)+(F.alpha : ℚ)*q+t*((q : ℚ)-1) < R := by
    linarith only [hlast,F.beta_lower,he,hnom]
  exact F.checked_of_prefixes hq hh hbgt (move_last_second _ _ _ _)
    (strict_order4 hpt hpA hsmall) (sizes4 hpt hpA hsmall)
    (prefix_four (by omega) (by omega) (by omega) (by omega)
      (by linarith only [h₁,mul_nonneg (show 0 ≤ (m : ℚ) by positivity) (show 0 ≤ (p : ℚ) by positivity)])
      h₂ (by simpa only [Nat.cast_add,Nat.cast_one] using h₃)
      (by simpa only [Nat.cast_add,Nat.cast_one] using h₄))

theorem SharpSplit.right_checked {q h a b m : ℕ} {tag : GroupTag} {I : CountIntervals} {c : ℚ}
    (F : SharpSplit q h a b m tag 0 I c 0)
    (hq : 6 ≤ q) (hh : 4 ≤ h) (hm : (m : ℚ) ≤ c)
    (hbgt : (unitNominal q h a b m tag : ℤ) = N q h)
    (hu : let t := tangentSize (q-1) h
      let p := (removalProjection q h tag).right
      q < t ∧ h+1 < min p q ∧ (t < p ∨ p < q))
    {u : ℕ} (hu₁ : let t := tangentSize (q-1) h
      let p := (removalProjection q h tag).right
      u = max t p)
    (hearly : let t : ℚ := tangentSize (q-1) h
      let p : ℚ := (removalProjection q h tag).right
      (q : ℚ)*I.au/((q : ℚ)+h)*t+
        (nextIntervals q h I c 0 (removalProjection q h tag).nominal (leftMultiplier tag)).au*q+
        c*p+u*((u : ℚ)-1) < (capacity (q-1) h : ℚ))
    (hlast : (u : ℚ)*h < betaLower q h I 0) :
    (InternalStep.mk F.alpha F.beta 0).check (unitState q h a b m tag true 0) =
      some (removalChild q h a m F.alpha F.beta tag true 0,
        removalRight q h a b m F.alpha F.beta tag 0) := by
  let t := tangentSize (q-1) h
  let p := (removalProjection q h tag).right
  let v := a-F.alpha
  let w := b-F.beta
  let R : ℚ := capacity (q-1) h
  have hqT : q < t := hu.1
  have hhp : h+1 < p := (lt_min_iff.mp hu.2.1).1
  have hhq : h+1 < q := (lt_min_iff.mp hu.2.1).2
  have hup : p ≤ u := by rw [hu₁]; exact le_max_right _ _
  have hut : t ≤ u := by rw [hu₁]; exact le_max_left _ _
  have hrN : (unitNominal q h a b m tag : ℤ) = N q h+0 := by rw [add_zero]; exact hbgt
  have hnom := F.nonradial
  change (v : ℚ)*t+(F.alpha : ℚ)*q+(w : ℚ)*(h+1)+(m : ℚ)*p=R+((0:ℤ):ℚ)-F.beta at hnom
  have hv := mul_le_mul_of_nonneg_right F.outside_le (show 0 ≤ (t : ℚ) by positivity)
  have hα := mul_le_mul_of_nonneg_right F.next.2.1 (show 0 ≤ (q : ℚ) by positivity)
  have hm' := mul_le_mul_of_nonneg_right hm (show 0 ≤ (p : ℚ) by positivity)
  have hbase : (v : ℚ)*t+F.alpha*q+m*p+u*((u : ℚ)-1) < R := by
    dsimp only at hearly
    change (v : ℚ)*t ≤ _ at hv
    change (m : ℚ)*p ≤ _ at hm'
    linarith only [hearly,hv,hα,hm']
  have hAll : (v : ℚ)*t+F.alpha*q+m*p+w*(h+1)+(u : ℚ)*h < R := by
    norm_num at hnom
    linarith only [hnom,hlast,F.beta_lower]
  have hcor (z : ℕ) (hz : z ≤ u) : (u : ℚ)*((z : ℚ)-1) ≤ u*((u : ℚ)-1) := by
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (by exact_mod_cast hz) _) (by positivity)
  have ht0 : 0 ≤ (v : ℚ)*t := by positivity
  have hp0 : 0 ≤ (m : ℚ)*p := by positivity
  have hq0 : 0 ≤ (F.alpha : ℚ)*q := by positivity
  rcases hu.2.2 with hpbig | hpsmall
  · have h1 : (m : ℚ)*p+u*((p : ℚ)-1) < R := by linarith only [hbase,hcor p hup,ht0,hq0]
    have h2 : (m : ℚ)*p+v*t+u*((t : ℚ)-1) < R := by linarith only [hbase,hcor t hut,hq0]
    have h3 : (m : ℚ)*p+v*t+F.alpha*q+u*((q : ℚ)-1) < R := by
      linarith only [hbase,hcor q (hqT.le.trans hut)]
    have h4 : (m : ℚ)*p+v*t+F.alpha*q+w*((h+1 : ℕ) : ℚ)+u*((h+1 : ℕ):ℚ)-u < R := by
      push_cast
      nlinarith only [hAll]
    refine F.checked_of_prefixes hq hh hrN (move_last_first _ _ _ _)
      (strict_order4 hpbig hqT hhq) (fun z hz => (sizes4 hpbig hqT hhq z hz).trans hup) ?_
    exact prefix_four (by omega) (by omega) (by omega) (by omega) h1 h2 h3 (by nlinarith only [h4])
  · have h1 : (v : ℚ)*t+u*((t : ℚ)-1) < R := by linarith only [hbase,hcor t hut,hp0,hq0]
    have h2 : (v : ℚ)*t+F.alpha*q+u*((q : ℚ)-1) < R := by
      linarith only [hbase,hcor q (hqT.le.trans hut),hp0]
    have h3 : (v : ℚ)*t+F.alpha*q+m*p+u*((p : ℚ)-1) < R := by linarith only [hbase,hcor p hup]
    have h4 : (v : ℚ)*t+F.alpha*q+m*p+w*((h+1 : ℕ) : ℚ)+u*((h+1 : ℕ):ℚ)-u < R := by
      push_cast
      nlinarith only [hAll]
    refine F.checked_of_prefixes hq hh hrN (move_last_third _ _ _ _)
      (strict_order4 hqT hpsmall hhp) (fun z hz => (sizes4 hqT hpsmall hhp z hz).trans hut) ?_
    exact prefix_four (by omega) (by omega) (by omega) (by omega) h1 h2 h3 (by nlinarith only [h4])

end
end BDD.GeneralDegree.UniformRoot
