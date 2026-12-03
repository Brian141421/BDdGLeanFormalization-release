module

public import BDdGLeanFormalization.GeneralDegree.UniformMixedLargeBase

/-! # Reserve-preserving descent in large exterior degree -/

namespace BDD.GeneralDegree.UniformMixed

@[expose] public section

/-- The signed cone count formula, cleared of positive denominators. -/
theorem large_cone_count {q h a b : ℕ} (hq : 1 ≤ q) (hh : 1 ≤ h)
    (bal : Balanced q h a b) {α β : ℤ}
    (eqn : ((q : ℤ)-1)*((h : ℤ)-1)*α+(h : ℤ)*β = L q h-(a : ℤ)*h) :
    ((q : ℤ)+h)*(h : ℤ)*β =
      (h : ℤ)*b*((h : ℤ)+1)-
        (((q : ℤ)-1)*((h : ℤ)-1))*(((q : ℤ)+h)*α-(a : ℤ)*h) := by
  have h1 := congrArg (fun z : ℤ => ((q : ℤ)+h)*z) eqn
  have h2 := congrArg (fun z : ℤ => (h : ℤ)*z) (signed_balance bal)
  have he := (capacities hq hh).2.2.2
  linarith only [h1,h2,he]

set_option maxHeartbeats 1000000 in
theorem large_step {q h a b : ℕ} {tag : GroupTag} {dual : Bool}
    (hq : 260 ≤ q) (hh : 4 ≤ h) (bal : Balanced q h a b)
    (ha : 2*h^2 ≤ a) (res : Reserve q h b) :
    ∃ α β : ℕ, Balanced q (h-1) α (a-α+β) ∧ 2*(h-1)^2 ≤ α ∧
      Reserve q (h-1) (a-α+β) ∧
      (let step : InternalStep := ⟨α,β,0⟩
       step.check (state q h a b tag dual) = some (state q (h-1) α (a-α+β) .cone dual,
         step.ordinaryRight (state q h a b tag dual))) := by
  let x : ℤ := h
  let d : ℤ := q
  let A : ℤ := a
  let B : ℤ := b
  let s := d+x
  let t := d*x+1
  let T := (d-1)*x+1
  let g := (d-1)*(x-1)
  let f := 2*(x-1)^2
  have hx : (4 : ℤ) ≤ x := by change _ ≤ (h : ℤ); exact_mod_cast hh
  have hd : (260 : ℤ) ≤ d := by change _ ≤ (q : ℤ); exact_mod_cast hq
  have hx0 : 0 < x := by omega
  have hd0 : 0 < d := by omega
  have hg : 0 < g := mul_pos (by omega) (by omega)
  have hs : 0 < s := by dsimp [s]; omega
  have ht : 0 < t := by dsimp [t]; positivity
  have hT : 0 < T := by
    have hm := mul_pos (show 0 < d-1 by omega) hx0
    dsimp [T]
    omega
  have hfd : 0 ≤ f := by dsimp [f]; positivity
  have hA : 2*x^2 ≤ A := by dsimp [x,A]; exact_mod_cast ha
  have hB : 0 ≤ B := Int.natCast_nonneg _
  have hA0 : 0 ≤ A := Int.natCast_nonneg _
  let X := max (A*x) (s*f)
  obtain ⟨α,β,hlo,hhi,heq⟩ := rounded_split (a := a) (q := q) (h := h)
    (by omega) (by omega) X s hs
  have hf : f ≤ α :=
    le_of_mul_le_mul_left ((le_max_right (A*x) (s*f)).trans hlo) hs
  have hα0 : 0 ≤ α := hfd.trans hf
  have hAe : X ≤ s*(A-x) := by
    apply max_le
    · have hm := mul_le_mul_of_nonneg_right hA hd0.le
      have hd2 : s ≤ 2*x*d := by
        have h1 := mul_le_mul_of_nonneg_right hx hd0.le
        have h2 := mul_le_mul_of_nonneg_left (show 1 ≤ d by omega) hx0.le
        dsimp [s]
        linarith only [h1,h2,hd]
      have h3 := mul_le_mul_of_nonneg_left hd2 hx0.le
      dsimp [s] at h3 ⊢
      linarith only [hm,h3]
    · apply mul_le_mul_of_nonneg_left _ hs.le
      dsimp [f]
      linarith only [hA,hx]
  have hav : α ≤ A := by
    apply le_of_mul_le_mul_left _ hs
    linarith only [hhi,hAe]
  let δ := s*α-A*x
  have hδ : 0 ≤ δ := by dsimp [δ]; exact sub_nonneg.mpr ((le_max_left _ _).trans hlo)
  have hδbig : δ < s*(2*x^2) := by
    have haux : s*(f+x) < s*(2*x^2) := by
      apply mul_lt_mul_of_pos_left _ hs
      dsimp [f]
      linarith only [hx]
    rcases le_total (A*x) (s*f) with h | h
    · rw [show X = s*f from max_eq_right h] at hhi
      have hm : 0 ≤ A*x := mul_nonneg hA0 hx0.le
      dsimp [δ]
      linarith only [hhi,haux,hm]
    · rw [show X = A*x from max_eq_left h] at hhi
      have hm := mul_le_mul_of_nonneg_left (show x ≤ f+x by linarith only [hfd]) hs.le
      dsimp [δ]
      linarith only [hhi,haux,hm]
  have heβ : s*x*β = x*B*(x+1)-g*δ := large_cone_count (by omega) (by omega) bal heq
  have hβHi : β ≤ B := by
    apply le_of_mul_le_mul_left _ (mul_pos hs hx0)
    have h1 := mul_le_mul_of_nonneg_left (show x+1 ≤ s by dsimp [s]; omega)
      (show 0 ≤ x*B by positivity)
    linarith only [heβ,h1,mul_nonneg hg.le hδ]
  have hcap : 32*s*(x+1)*x*t ≤ N q h := large_capacity hq hh
  have hres : 7*N q h ≤ 8*B*(x+1)^2 := by
    unfold Reserve at res
    dsimp [B,x]
    exact_mod_cast res
  have hBb : 28*s*x*t ≤ B*(x+1) := by
    apply le_of_mul_le_mul_right _ (show 0 < x+1 by omega)
    linarith only [hcap,hres]
  have htT : T < t := by dsimp [t,T]; linarith only [hx]
  have hgt : g < t := by
    have hm := mul_le_mul_of_nonneg_right (show d-1 ≤ d by omega) hx0.le
    dsimp [g,t]
    linarith only [hm,hd]
  have hβLow : x*T < β := by
    have h1 := mul_lt_mul_of_pos_left hδbig hg
    have h2 := mul_le_mul_of_nonneg_left hBb hx0.le
    have h3 : T+2*g ≤ 28*t := by linarith only [htT,hgt,ht]
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ s*x^2 by positivity)
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ s*x by positivity)
    linarith only [h1,h2,h4,heβ]
  have hv0 : 0 ≤ A-α := sub_nonneg.mpr hav
  have hc0 : 0 ≤ B-β := sub_nonneg.mpr hβHi
  have hb0 : 0 ≤ β := (mul_nonneg hx0.le hT.le).trans hβLow.le
  let αn := α.toNat
  let βn := β.toNat
  have haZ : (αn : ℤ) = α := Int.toNat_of_nonneg hα0
  have hbZ : (βn : ℤ) = β := Int.toNat_of_nonneg hb0
  have han : αn ≤ a := by apply Int.ofNat_le.mp; rw [haZ]; exact hav
  have hbn : βn ≤ b := by apply Int.ofNat_le.mp; rw [hbZ]; exact hβHi
  have hvZ : ((a-αn : ℕ) : ℤ) = A-α := by rw [Nat.cast_sub han,haZ]
  have hcZ : ((b-βn : ℕ) : ℤ) = B-β := by rw [Nat.cast_sub hbn,hbZ]
  have hchild : Balanced q (h-1) αn (a-αn+βn) := by
    apply balanced_child_of_equation (by omega) han
    rw [haZ,hbZ]
    exact heq
  have htan : 2*(h-1)^2 ≤ αn := by
    apply Int.ofNat_le.mp
    push_cast [Nat.cast_sub (by omega : 1 ≤ h),haZ]
    exact hf
  obtain ⟨_,_,hNR,hNL⟩ := capacities (by omega : 1 ≤ q) (by omega : 1 ≤ h)
  change d*N q h = s*R q h at hNR
  change x*N q h = s*L q h at hNL
  have hbal : A*t+B*(x+1)=N q h := signed_balance bal
  have hCone : Reserve q (h-1) (a-αn+βn) := by
    let W := d*A+B*(x+1)
    let b' := A-α+β
    have he : s*x*b'=x*W-(x+g)*δ := by
      dsimp [b',W,δ,s]
      linarith only [heβ]
    have hsg : x+g ≤ d*x := by dsimp [g]; linarith only [hd]
    have hδp := mul_le_mul_of_nonneg_right hsg hδ
    have hδb := mul_lt_mul_of_pos_left hδbig (show 0 < d*x by positivity)
    have h1 : W-2*s*x*t ≤ s*b' := by
      have hmul := mul_le_mul_of_nonneg_left (show d*x ≤ t by dsimp [t]; omega)
        (show 0 ≤ 2*s*x^2 by positivity)
      apply le_of_mul_le_mul_left _ hx0
      linarith only [he,hδp,hδb,hmul]
    have ht0 : d ≤ t := by
      have hm := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ x by omega) hd0.le
      dsimp [t]
      linarith only [hm]
    have hW : d*N q h ≤ t*W := by
      have hm := mul_le_mul_of_nonneg_left ht0 (show 0 ≤ B*(x+1) by positivity)
      have hf := congrArg (fun z : ℤ => d*z) hbal
      dsimp [W]
      linarith only [hm,hf]
    have h2 : 31*N q h ≤ 32*x*W := by
      have hm := mul_le_mul_of_nonneg_right (show 31*t ≤ 32*d*x by
        have h1 := mul_le_mul_of_nonneg_left hx hd0.le
        dsimp [t]
        linarith only [h1,hd]) (show 0 ≤ N q h by positivity)
      have hn := mul_le_mul_of_nonneg_left hW (show 0 ≤ 32*x by positivity)
      apply le_of_mul_le_mul_left _ ht
      linarith only [hm,hn]
    have h3 : 64*s*x^2*t ≤ 3*N q h := by
      have hm := mul_le_mul_of_nonneg_right (show 64*x ≤ 96*(x+1) by omega)
        (show 0 ≤ s*x*t by positivity)
      linarith only [hm,hcap]
    have h4 : 7*N q h ≤ 8*s*x*b' := by
      have hm := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 32*x by positivity)
      linarith only [hm,h2,h3]
    have h5 := mul_le_mul_of_nonneg_left h4 hx0.le
    have hr : 7*L q h ≤ 8*b'*x^2 := by
      apply le_of_mul_le_mul_left _ hs
      linarith only [hNL,h5]
    unfold Reserve
    rw [show h-1+1=h by omega]
    apply Int.ofNat_le.mp
    push_cast [hvZ,hbZ]
    exact hr
  have hbudget := right_budget (by omega : 1 ≤ q) (by omega : 1 ≤ h) han hbn bal hchild
  have hqZ : ((q-1 : ℕ) : ℤ) = d-1 := by rw [Nat.cast_sub (by omega : 1 ≤ q)]; norm_num [d]
  have hTZ : (tangentSize (q-1) h : ℤ) = T := by
    unfold tangentSize
    push_cast [hqZ]
    rfl
  let P := (A-α)*T+α*d
  have hbud := congrArg Int.ofNat hbudget
  simp only [Int.ofNat_eq_natCast] at hbud
  push_cast [hvZ,hcZ,haZ,hbZ,hTZ] at hbud
  change P+(B-β)*(x+1)+β=R q h at hbud
  have hCo : T*(T-1)<R q h-P := by
    have he : s*(R q h-P)=d*B*(x+1)+g*δ := by
      have hh := congrArg (fun z : ℤ => d*z) hbal
      dsimp [P,T,g,δ,s,t] at hh hNR ⊢
      linarith only [hNR,hh]
    have hl := mul_le_mul_of_nonneg_left hBb hd0.le
    have haux : T*(T-1)<28*d*x*t := by
      have hm : 0 ≤ T-1 := by
        have he := mul_nonneg (show 0 ≤ d-1 by omega) hx0.le
        dsimp [T]
        omega
      have hp := mul_lt_mul_of_lt_of_le_of_nonneg_of_pos htT
        (show T-1 ≤ d*x by dsimp [T]; linarith only [hx]) hT.le (show 0<d*x by positivity)
      linarith only [hp,show 0 ≤ d*x*t by positivity]
    have hlt := mul_lt_mul_of_pos_left haux hs
    apply lt_of_mul_lt_mul_left _ hs.le
    linarith only [he,hl,hlt,mul_nonneg hg.le hδ]
  have m1 : (a-αn)*tangentSize (q-1) h+tangentSize (q-1) h*(tangentSize (q-1) h-1)<capacity (q-1) h := by
    have he : 1 ≤ tangentSize (q-1) h := by unfold tangentSize; omega
    apply Int.ofNat_lt.mp
    push_cast [hvZ,Nat.cast_sub he,hTZ]
    dsimp [P] at hCo
    linarith only [hCo,mul_nonneg hα0 hd0.le]
  have m2 : (a-αn)*tangentSize (q-1) h+(b-βn)*(h+1)+tangentSize (q-1) h*h<capacity (q-1) h := by
    apply Int.ofNat_lt.mp
    push_cast [hvZ,hcZ,hTZ]
    dsimp [P] at hbud
    linarith only [hbud,hβLow,mul_nonneg hα0 hd0.le]
  have m3 : (a-αn)*tangentSize (q-1) h+αn*q+tangentSize (q-1) h*(q-1)<capacity (q-1) h := by
    apply Int.ofNat_lt.mp
    push_cast [hvZ,haZ,hqZ,hTZ]
    have hm := mul_le_mul_of_nonneg_left
      (show d-1 ≤ T-1 by
        have he := mul_le_mul_of_nonneg_left (show 1 ≤ x by omega) (show 0 ≤ d-1 by omega)
        dsimp [T]
        linarith only [he]) hT.le
    dsimp [P] at hCo
    linarith only [hCo,hm]
  have m4 : (a-αn)*tangentSize (q-1) h+αn*q+(b-βn)*(h+1)+
      tangentSize (q-1) h*min h (q-1)<capacity (q-1) h := by
    apply Int.ofNat_lt.mp
    push_cast [hvZ,hcZ,haZ,hqZ,hTZ]
    have hm := mul_le_mul_of_nonneg_left (min_le_left x (d-1)) hT.le
    dsimp [P] at hbud
    linarith only [hbud,hβLow,hm]
  have hc := ordinary_rect (tag := tag) (dual := dual) (by omega : 4 ≤ q) (by omega)
    hbudget m1 (fun _ => m2) (fun _ => m3) m4
  exact ⟨αn,βn,hchild,htan,hCone,check_internal_of_rect (by omega) (by omega) han hbn bal hchild hc⟩

theorem large_achieves {K : Type*} [Field K] [Infinite K] {q : ℕ} (hq : 260 ≤ q) :
    ∀ h a b (tag : GroupTag) (dual : Bool), 3 ≤ h → Balanced q h a b → 2*h^2 ≤ a → Reserve q h b →
      OrdinaryAchieves K (state q h a b tag dual) := by
  intro h
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    intro a b tag dual hh bal ha res
    by_cases h3 : h=3
    · subst h
      exact large_base_achieves hq bal ha res
    · obtain ⟨α,β,hbal,hta,hres,checked⟩ := large_step (tag := tag) (dual := dual)
        hq (by omega) bal ha res
      exact InternalStep.sound_ordinary rfl checked
        (ih (h-1) (by omega) α (a-α+β) .cone dual (by omega) hbal hta hres)

end
end BDD.GeneralDegree.UniformMixed
