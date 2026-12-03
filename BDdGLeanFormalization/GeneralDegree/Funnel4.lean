module

public import BDdGLeanFormalization.GeneralDegree.FunnelChecks
public import BDdGLeanFormalization.GeneralDegree.OrdinaryClosedReplay

/-! # Unbounded continuation for balanced degree-four mixed states -/

namespace BDD.GeneralDegree.Funnel4

@[expose] public section

theorem paired_endpoint {h a b : ℕ} {tag : GroupTag} {dual : Bool} (hh : 212 ≤ h)
    (ha : a ≤ h+1) (bal : Balanced h a b) :
    ∃ β m c : ℕ, Terminal.check (state h a b tag dual) (.paired β m c) = true := by
  let x : ℤ := h
  let A : ℤ := a
  let B : ℤ := b
  let T := 3*x+1
  let Q := capacity 4 (h-1)/h
  let m := capacity 4 (h-1)%h
  let β : ℤ := (Q : ℤ)-A
  let c := B-β-2*m
  have hx : (212 : ℤ) ≤ x := by change _ ≤ (h : ℤ); exact_mod_cast hh
  have hxp : 0 < x := by omega
  have ht : 0 < T := by dsimp [T]; omega
  have ha' : A ≤ x+1 := by change (a : ℤ) ≤ (h : ℤ)+1; exact_mod_cast ha
  have hm : m < h := Nat.mod_lt _ (by omega)
  have hm' : (m : ℤ) ≤ x-1 := by
    have hz : (m : ℤ) < (h : ℤ) := by exact_mod_cast hm
    omega
  have hL : (Q : ℤ)*x + m = L h := by
    have he : Q*h+m = capacity 4 (h-1) := by
      dsimp [Q,m]
      rw [Nat.mul_comm _ h, Nat.add_comm]
      exact Nat.mod_add_div _ _
    dsimp [x]
    exact_mod_cast he
  obtain ⟨hNL,hLR,_,_,_⟩ := capacities (by omega : 1 ≤ h)
  change 4*L h = x*R h at hLR
  have he : x*(R h-4*Q) = 4*m := by linarith only [hLR,hL]
  have hQ : 4*(Q : ℤ) ≤ R h := by
    have hm0 : 0 ≤ (m : ℤ) := Int.natCast_nonneg _
    apply le_of_mul_le_mul_left _ hxp
    linarith only [he,hm0]
  have hQ' : R h < 4*(Q+1 : ℤ) := by
    apply lt_of_mul_lt_mul_left _ hxp.le
    linarith only [he,hm']
  have hA := (right_large (h := h) hh).1
  change 4*(3*x+1)*(3*x) < R h at hA
  have hA' : 4*T*(T-1) < R h := by dsimp [T]; linarith only [hA]
  have hb : T*x < β := by
    have he : T*x+x+2 < T*(T-1) := by dsimp [T]; nlinarith
    dsimp [β]
    linarith only [he,hQ',hA',ha']
  have hβ0 : 0 ≤ β := (mul_nonneg ht.le hxp.le).trans hb.le
  have hright : A*T+(m : ℤ)*(2*x+1)+c*(x+1)+β = R h := by
    have hb : A*(4*x+1)+B*(x+1)=N h := bal
    dsimp [c,β,T]
    linarith only [hNL,hL,hb]
  have hp1 := mul_le_mul_of_nonneg_right ha' ht.le
  have hp2 := mul_le_mul_of_nonneg_right hm' (show 0 ≤ 2*x+1 by omega)
  have hc : 0 ≤ c := by
    have hβ : 4*β ≤ R h := by
      dsimp [β]
      have ha0 : 0 ≤ A := Int.natCast_nonneg _
      linarith only [hQ,ha0]
    have hz : (x+1)*T+(x-1)*(2*x+1) < 3*T*(T-1) := by dsimp [T]; nlinarith
    apply nonneg_of_mul_nonneg_right _ (show 0 < x+1 by omega)
    linarith only [hright,hβ,hA',hp1,hp2,hz]
  have m1 : A*T+T*(T-1) < R h := by
    have hz : (x+1)*T+T*(T-1) ≤ 4*T*(T-1) := by dsimp [T]; nlinarith
    linarith only [hp1,hz,hA']
  have m2 : A*T+m*(2*x+1)+T*(2*x) < R h := by
    have hz : (x-1)*(2*x+1)+T*(2*x) ≤ T*(T-1) := by dsimp [T]; nlinarith
    linarith only [m1,hp2,hz]
  have m3 : A*T+m*(2*x+1)+c*(x+1)+T*x < R h := by linarith only [hright,hb]
  let βn := β.toNat
  let cn := c.toNat
  have hβZ : (βn : ℤ) = β := Int.toNat_of_nonneg hβ0
  have hcZ : (cn : ℤ) = c := Int.toNat_of_nonneg hc
  have hcounts : βn+2*m+cn=b := by
    have hz : (βn : ℤ)+2*(m : ℤ)+cn=B := by rw [hβZ,hcZ]; dsimp [c]; ring
    dsimp [B] at hz
    exact_mod_cast hz
  have hleft : (a+βn)*h+m=capacity 4 (h-1) := by
    have hz : (A+(βn : ℤ))*x+m=L h := by rw [hβZ]; dsimp [β]; linarith only [hL]
    dsimp [A,x] at hz
    exact_mod_cast hz
  have hr : (Terminal.pairedRight (state h a b tag dual) βn m cn).rect = true := by
    have hbudget : a*(3*h+1)+m*(2*h+1)+cn*(h+1)+βn=capacity 3 h := by
      rw [← hβZ,← hcZ] at hright
      dsimp [A,T,x] at hright
      exact_mod_cast hright
    have k1 : a*(3*h+1)+(3*h+1)*((3*h+1)-1)<capacity 3 h := by
      rw [Nat.add_sub_cancel]
      have hz : A*T+T*(3*x)<R h := by dsimp [T] at m1 ⊢; linarith only [m1]
      dsimp [A,x,T] at hz
      exact_mod_cast hz
    have k2 : a*(3*h+1)+m*(2*h+1)+(3*h+1)*((2*h+1)-1)<capacity 3 h := by
      rw [Nat.add_sub_cancel]
      dsimp [A,T,x] at m2
      exact_mod_cast m2
    have k3 : a*(3*h+1)+m*(2*h+1)+cn*(h+1)+(3*h+1)*((h+1)-1)<capacity 3 h := by
      rw [Nat.add_sub_cancel]
      rw [← hcZ] at m3
      dsimp [A,T,x] at m3
      exact_mod_cast m3
    simpa only [Terminal.pairedRight,state,show 4-1=3 by decide,replayCapacity_eq,tangentSize,
      Bool.false_eq_true,ite_false] using rect_three (by omega : 2*h+1 < 3*h+1)
        (by omega : h+1 < 2*h+1) (by omega) hbudget k1 k2 k3 false
  exact ⟨βn,m,cn,check_paired_state (by omega) bal hcounts hleft hr⟩

variable {K : Type*} [Field K] [Infinite K]

theorem endpoint_achieves (hi : ∀ h, PureCone.Interpolates K 4 h) {h a b : ℕ}
    {tag : GroupTag} {dual : Bool} (hh : 212 ≤ h) (ha : a ≤ h+1) (bal : Balanced h a b) :
    OrdinaryAchieves K (state h a b tag dual) := by
  obtain ⟨β,m,c,hr⟩ := paired_endpoint (tag := tag) (dual := dual) hh ha bal
  exact (Terminal.paired_fills_of_interpolates hr (hi (h-1))).achieves rfl

private theorem potential_step {h : ℕ} (hh : 1 ≤ h) :
    potential h = potential (h-1)+24*(h : ℤ) := by
  unfold potential
  rw [Nat.cast_sub hh]
  push_cast
  ring

theorem achieves_of_invariant (hi : ∀ h, PureCone.Interpolates K 4 h) :
    ∀ h a b (tag : GroupTag) (dual : Bool), 213 ≤ h → Balanced h a b →
      12*h ≤ b → potential h ≤ 8*((a : ℤ)+b) → OrdinaryAchieves K (state h a b tag dual) := by
  intro h
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    intro a b tag dual hh hbal hreserve hpot
    by_cases ha : a ≤ h+1
    · exact endpoint_achieves hi (by omega) ha hbal
    obtain ⟨α,β,hα,hβ,hchild,m1,m2,m3,hreg,hboundary⟩ := split_estimates hh (by omega) hbal
      (fun _ => hreserve)
    have hcheck := check_internal (tag := tag) (dual := dual) (by omega : 4 ≤ h)
      hα hβ hbal hchild m1 m2 m3
    apply InternalStep.sound_ordinary rfl hcheck
    by_cases hslack : 0 < slack h a b
    · have hne : h ≠ 213 := by
        intro he
        subst h
        have hl : 4*L 213 = (213 : ℤ)*R 213 := (capacities (by decide : 1 ≤ 213)).2.1
        have hs : R 213 = 1656360 := by rw [show R 213 = (replayCapacity 3 213 : ℤ) by rw [replayCapacity_eq]]; decide +kernel
        change 0 < L 213-213*((a : ℤ)+b) at hslack
        change 2*1656360 ≤ 8*((a : ℤ)+b) at hpot
        omega
      obtain ⟨hg,hc⟩ := hreg hslack
      have hpot' : potential (h-1) ≤ 8*((α : ℤ)+(a-α+β : ℕ)) := by
        have hcZ : ((b-β : ℕ) : ℤ) < 3*(h : ℤ) := by exact_mod_cast hc
        rw [Nat.cast_sub hβ] at hcZ
        push_cast [Nat.cast_sub hα]
        have hp := potential_step (by omega : 1 ≤ h)
        linarith only [hp,hpot,hcZ]
      exact ih (h-1) (by omega) α (a-α+β) .cone dual (by omega) hchild (by omega) hpot'
    · exact endpoint_achieves hi (by omega) (by have := hboundary (by omega); omega) hchild

theorem funnel4_achieves_of_interpolates (hi : ∀ h, PureCone.Interpolates K 4 h)
    {h a b : ℕ} {tag : GroupTag} {dual : Bool} (hh : 374 ≤ h)
    (bal : Balanced h a b) (reserve : 7*capacity 4 h ≤ 8*b*(h+1)^2) :
    OrdinaryAchieves K (state h a b tag dual) := by
  obtain ⟨hP,hB⟩ := initial_bounds hh
  have hres : (7 : ℤ)*N h ≤ 8*(b : ℤ)*((h : ℤ)+1)^2 := by exact_mod_cast reserve
  have hp : (0 : ℤ) < ((h : ℤ)+1)^2 := by positivity
  have hnb : (12 : ℤ)*(h : ℤ) ≤ (b : ℤ) := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [hres,hB]
  let x : ℤ := h
  let t := 4*x+1
  have hx : 0 ≤ x := Int.natCast_nonneg _
  have ht : 0 < t := by dsimp [t]; positivity
  have hbp : N h ≤ t*((a : ℤ)+b) := by
    have hm := mul_le_mul_of_nonneg_left (show x+1 ≤ t by dsimp [t]; omega)
      (show 0 ≤ (b : ℤ) by positivity)
    have hb : (a : ℤ)*t+b*(x+1)=N h := bal
    linarith only [hm,hb]
  have hpot : potential h ≤ 8*((a : ℤ)+b) := by
    apply le_of_mul_le_mul_left _ ht
    change t*potential h ≤ 8*N h at hP
    linarith only [hP,hbp]
  exact achieves_of_invariant hi h a b tag dual (by omega) bal (by exact_mod_cast hnb) hpot

end
end BDD.GeneralDegree.Funnel4
