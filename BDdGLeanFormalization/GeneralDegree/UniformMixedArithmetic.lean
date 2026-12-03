module

public import BDdGLeanFormalization.GeneralDegree.UniformMixedChecks

/-! # Signed arithmetic for ordinary mixed continuation -/

namespace BDD.GeneralDegree.UniformMixed

@[expose] public section

abbrev N (q h : ℕ) : ℤ := capacity q h
abbrev L (q h : ℕ) : ℤ := capacity q (h-1)
abbrev R (q h : ℕ) : ℤ := capacity (q-1) h

theorem capacities {q h : ℕ} (hq : 1 ≤ q) (hh : 1 ≤ h) :
    N q h = L q h+R q h ∧ (q : ℤ)*L q h = (h : ℤ)*R q h ∧
    (q : ℤ)*N q h = ((q : ℤ)+h)*R q h ∧
    (h : ℤ)*N q h = ((q : ℤ)+h)*L q h := by
  have H := Nat.choose_succ_right_eq (q+h-1) (q-1)
  rw [show q-1+1=q by omega, show q+h-1-(q-1)=h by omega] at H
  have he : capacity q (h-1)*q = capacity (q-1) h*h := by
    unfold capacity
    rwa [show q+(h-1)=q+h-1 by omega,show q-1+h=q+h-1 by omega]
  have hz : L q h*(q : ℤ) = R q h*(h : ℤ) := by exact_mod_cast he
  have hs : L q h+R q h = N q h := by exact_mod_cast capacity_split hq hh
  exact ⟨hs.symm,by linear_combination hz,by linear_combination hz-(q : ℤ)*hs,
    by linear_combination -hz-(h : ℤ)*hs⟩

theorem signed_balance {q h a b : ℕ} (hbal : Balanced q h a b) :
    (a : ℤ)*((q : ℤ)*h+1)+(b : ℤ)*((h : ℤ)+1) = N q h := by
  unfold Balanced tangentSize at hbal
  exact_mod_cast hbal

def LocalSize (q h : ℕ) : Prop :=
  R q h*((h : ℤ)^2-h-q) >
    (q : ℤ)*((h : ℤ)^2-1)*(((q : ℤ)-1)*h+1)*(((q : ℤ)-1)*h)

theorem right_large {q h : ℕ} (hq : 5 ≤ q) (hh : 3 ≤ h) (hs : LocalSize q h) :
    let x : ℤ := h
    let d : ℤ := q
    let T := (d-1)*x+1
    d*T*(T-1) < R q h ∧ (d*x+1)*(d*x+1-d) < R q h := by
  intro x d T
  have hx : (3 : ℤ) ≤ x := by change _ ≤ (h : ℤ); exact_mod_cast hh
  have hd : (5 : ℤ) ≤ d := by change _ ≤ (q : ℤ); exact_mod_cast hq
  have hxp : 0 < x := by omega
  have hdp : 0 < d := by omega
  have hu : 0 < (d-1)*x := mul_pos (by omega) hxp
  have hw : 0 < x^2-1 := by nlinarith
  have hT : 0 < T := by dsimp [T]; omega
  have hfac : 0 < d*(x^2-1)*T*((d-1)*x) := by positivity
  have hR : (0 : ℤ) ≤ R q h := Int.natCast_nonneg _
  change R q h*(x^2-x-d) > d*(x^2-1)*T*((d-1)*x) at hs
  have hp : 0 < x^2-x-d := pos_of_mul_pos_right (hfac.trans hs) hR
  have H : d*T*(T-1) < R q h := by
    by_contra! hn
    have hm := mul_le_mul_of_nonneg_right hn hp.le
    have hl := mul_le_mul_of_nonneg_left (show x^2-x-d ≤ x^2-1 by linarith)
      (show 0 ≤ d*T*(T-1) by
        have h1 : 0 ≤ T-1 := by dsimp [T]; omega
        positivity)
    have he : T-1 = (d-1)*x := by dsimp [T]; ring
    rw [he] at hm hl
    linarith only [hm,hl,hs]
  refine ⟨H,?_⟩
  have hp1 : 0 < d^2-3*d+1 := by nlinarith [sq_nonneg (d-5)]
  have hp2 : 0 < 2*d-3 := by omega
  have hp3 : 0 < d-1 := by omega
  have he : (d*x+1)*(d*x+1-d) < d*T*(T-1) := by
    apply sub_pos.mp
    calc
      _ = d*(d^2-3*d+1)*x^2+d*(2*d-3)*x+(d-1) := by dsimp [T]; ring
      _ > 0 := by positivity
  exact he.trans H

/-- All comparisons in the funnel take place over the integers before casting counts. -/
theorem select_counts {q h a b : ℕ} (hq : 2 ≤ q) (hh : 1 < h) :
    let x : ℤ := h
    let g := ((q : ℤ)-1)*(x-1)
    let C := L q h-x*((a : ℤ)+b)
    ∃ α β : ℤ, 0 ≤ α ∧ C ≤ g*α ∧
      (0 < C → g*α < C+g*x) ∧ (C ≤ 0 → α < x) ∧
      g*α+x*β = L q h-(a : ℤ)*x := by
  intro x g C
  have hx : (1 : ℤ) < x := by change _ < (h : ℤ); exact_mod_cast hh
  have hqZ : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
  have hg : 0 < g := mul_pos (by omega) (by omega)
  let lo := if 0 < C then (C+g-1)/g else 0
  obtain ⟨α,β,hlo,hα,he⟩ := balanced_split_exact_residue (q := q) (h := h) (a := a)
    (by omega) (by omega) lo
  have hg' : (((q-1)*(h-1) : ℕ) : ℤ) = g := by
    dsimp [g,x]
    rw [Nat.cast_sub (by omega : 1 ≤ h), Nat.cast_sub (by omega : 1 ≤ q)]
    norm_num
  rw [hg'] at he
  have hp : (h : ℤ)/Nat.gcd (q-1) h ≤ x := by
    apply Int.ediv_le_self
    exact_mod_cast Nat.zero_le h
  have hb : α < lo+x := hα.trans_le (by omega)
  refine ⟨α,β,?_,?_,?_,?_,he⟩
  · apply le_trans _ hlo
    unfold lo
    split
    · exact Int.ediv_nonneg (by omega) hg.le
    · exact le_rfl
  · by_cases hc : 0 < C
    · have hl : lo = (C+g-1)/g := ite_eq_left hc
      have hr := Int.emod_add_mul_ediv (C+g-1) g
      have hm := Int.emod_lt_of_pos (C+g-1) hg
      rw [← hl] at hr
      exact (by omega : C ≤ g*lo).trans (mul_le_mul_of_nonneg_left hlo hg.le)
    · have hl : lo = 0 := ite_eq_right hc
      rw [hl] at hlo
      exact (le_of_not_gt hc).trans (mul_nonneg hg.le hlo)
  · intro hc
    have hl : lo = (C+g-1)/g := ite_eq_left hc
    have hr := Int.emod_add_mul_ediv (C+g-1) g
    have hm := Int.emod_nonneg (C+g-1) (ne_of_gt hg)
    rw [← hl] at hr
    have hu : g*lo ≤ C+g-1 := by omega
    have hv := mul_le_mul_of_nonneg_left (show α ≤ lo+x-1 by omega) hg.le
    linarith
  · intro hc
    rw [show lo = 0 from ite_eq_right (not_lt_of_ge hc),zero_add] at hb
    exact hb




abbrev slack (q h a b : ℕ) : ℤ := L q h-(h : ℤ)*((a : ℤ)+b)

theorem balanced_child_of_equation {q h a α β : ℕ} (hh : 1 ≤ h)
    (ha : α ≤ a)
    (eqn : ((q : ℤ)-1)*((h : ℤ)-1)*α+(h : ℤ)*β = L q h-(a : ℤ)*h) :
    Balanced q (h-1) α (a-α+β) := by
  unfold Balanced tangentSize
  have he : h-1+1 = h := Nat.sub_add_cancel hh
  rw [he]
  apply Int.ofNat_inj.mp
  push_cast [Nat.cast_sub ha, Nat.cast_sub hh]
  linarith only [eqn]

set_option maxHeartbeats 950000 in
theorem moderate_split {q h a b : ℕ} {tag : GroupTag} {dual : Bool}
    (hq : 5 ≤ q) (hh : 3 ≤ h) (ha : h+1 < a) (size : LocalSize q h)
    (bal : Balanced q h a b) (reserve : 0 < slack q h a b → q*(q-1)*h ≤ b) :
    ∃ α β : ℕ,
      (let step : InternalStep := ⟨α,β,0⟩
       step.check (state q h a b tag dual) = some (state q (h-1) α (a-α+β) .cone dual,
         step.ordinaryRight (state q h a b tag dual))) ∧
      Balanced q (h-1) α (a-α+β) ∧
      (0 < slack q h a b → b < a-α+β ∧ a+b < α+(a-α+β)+(q-1)*h) ∧
      (slack q h a b ≤ 0 → α < h) := by
  let x : ℤ := h
  let d : ℤ := q
  let A : ℤ := a
  let B : ℤ := b
  let C := slack q h a b
  let g := (d-1)*(x-1)
  let T := (d-1)*x+1
  let t := d*x+1
  let z := R q h-d*A-B
  have hx : (3 : ℤ) ≤ x := by change _ ≤ (h : ℤ); exact_mod_cast hh
  have hd : (5 : ℤ) ≤ d := by change _ ≤ (q : ℤ); exact_mod_cast hq
  have hx0 : 0 < x := by omega
  have hd0 : 0 < d := by omega
  have hg : 0 < g := mul_pos (by omega) (by omega)
  have ht : 0 < t := by dsimp [t]; positivity
  have hT : 0 < T := by
    have := mul_pos (show 0 < d-1 by omega) hx0
    dsimp [T]; omega
  have hB : 0 ≤ B := Int.natCast_nonneg _
  have hA : 0 ≤ A := Int.natCast_nonneg _
  have hA' : x+1 < A := by change (h : ℤ)+1 < (a : ℤ); exact_mod_cast ha
  obtain ⟨α,β,ha0,hlower,hupper,hend,hS⟩ := select_counts (a := a) (b := b) (by omega : 2 ≤ q) (by omega : 1 < h)
  change C ≤ g*α at hlower
  change (0 < C → g*α < C+g*x) at hupper
  change (C ≤ 0 → α < x) at hend
  change g*α+x*β = L q h-A*x at hS
  let v := A-α
  let c := B-β
  obtain ⟨hNL,hLR,hNR,_⟩ := capacities (by omega : 1 ≤ q) (by omega : 1 ≤ h)
  change d*L q h = x*R q h at hLR
  change d*N q h = (d+x)*R q h at hNR
  have hb : A*t+B*(x+1) = N q h := signed_balance bal
  have hcEq : x*c = g*α-C := by
    change x*(B-β) = g*α-(L q h-x*(A+B))
    linarith only [hS]
  have hc0 : 0 ≤ c := nonneg_of_mul_nonneg_right (by rw [hcEq]; omega) hx0
  have hez : z = g*A-C := by
    change R q h-d*A-B = (d-1)*(x-1)*A-(L q h-x*(A+B))
    dsimp [t] at hb
    linarith only [hb,hNL]
  have hsmall : t ≤ d*(x+1) := by dsimp [t]; linarith
  have hz1 : g*R q h ≤ t*z := by
    have he : t*(d*A+B) ≤ d*N q h := by
      have hm := mul_le_mul_of_nonneg_left hsmall hB
      have h := congrArg (fun z : ℤ => d*z) hb
      linarith only [hm,h]
    dsimp [g,t,z] at he ⊢
    linarith only [he,hNR]
  have hz2 : d*(x+1)*z ≤ (d-1)*x*R q h := by
    have he : N q h ≤ (x+1)*(d*A+B) := by
      have hm := mul_le_mul_of_nonneg_left hsmall hA
      linarith only [hm,hb]
    have hdhe := mul_le_mul_of_nonneg_left he hd0.le
    dsimp [z]
    linarith only [hdhe,hNR]
  have hXX : 0 < x^2-1 := by nlinarith
  have hV : d*(x^2-1)*v ≤ x*R q h := by
    have he : g*v ≤ z := by dsimp [v]; linarith only [hez,hlower]
    have hm := mul_le_mul_of_nonneg_left he (show 0 ≤ d*(x+1) by positivity)
    apply le_of_mul_le_mul_left _ (show 0 < d-1 by omega)
    dsimp [g] at hm
    linarith only [hm,hz2]
  have hM1 : v*T+T*(T-1) < R q h := by
    have hm := mul_le_mul_of_nonneg_right hV hT.le
    change R q h*(x^2-x-d)>d*(x^2-1)*T*((d-1)*x) at size
    apply lt_of_mul_lt_mul_left _ (mul_nonneg hd0.le hXX.le)
    dsimp [T] at hm size ⊢
    linarith only [hm,size]
  obtain ⟨hlarge,hlarge'⟩ := right_large hq hh size
  change d*T*(T-1) < R q h at hlarge
  have hRbig : t*(x+g) < R q h := by
    have he : x+g = t-d := by dsimp [g,t]; ring
    rw [he]
    exact hlarge'
  have hbudget : v*T+c*(x+1)+α*d+β = R q h := by
    dsimp [v,c,T]
    dsimp [t] at hb
    dsimp [g] at hS
    linarith only [hb,hS,hNL]
  have hu : 0 < d-1 := by omega
  have hcases :
      (0 < C ∧ g < v ∧ c < g ∧ T*(d-1) < β) ∨
      (C ≤ 0 ∧ 0 < v ∧ T*x < β ∧ T*(d-1) < β) := by
    by_cases hpos : 0 < C
    · left
      have hlow : g*(x+g) < z := by
        have hp := mul_lt_mul_of_pos_left hRbig hg
        apply lt_of_mul_lt_mul_left _ ht.le
        linarith only [hp,hz1]
      have hv : g < v := by
        apply lt_of_mul_lt_mul_left _ hg.le
        have hm := hupper hpos
        dsimp [v]
        linarith only [hm,hlow,hez]
      have hclt : c < g := by
        apply lt_of_mul_lt_mul_left _ hx0.le
        linarith only [hcEq,hupper hpos]
      have hr : d*(d-1)*x ≤ B := by
        have z := reserve hpos
        dsimp [d,x,B]
        have hz : (q : ℤ)*((q-1 : ℕ) : ℤ)*(h : ℤ) ≤ (b : ℤ) := by exact_mod_cast z
        rwa [Nat.cast_sub (by omega : 1 ≤ q)] at hz
      refine ⟨hpos,hv,hclt,?_⟩
      dsimp [c,g,T] at hclt ⊢
      linarith only [hr,hclt]
    · right
      have hC : C ≤ 0 := le_of_not_gt hpos
      have haH := hend hC
      have hp : R q h ≤ d*(A+B) := by
        apply le_of_mul_le_mul_left _ hx0
        have hm := mul_le_mul_of_nonneg_left hC hd0.le
        change d*(L q h-x*(A+B)) ≤ d*0 at hm
        linarith only [hLR,hm]
      have hm := mul_le_mul_of_nonneg_left hp (show 0 ≤ x+1 by omega)
      have hbnd : d*x*A ≤ R q h := by
        apply le_of_mul_le_mul_left _ hu
        dsimp [t] at hb
        have hb' := congrArg (fun z : ℤ => d*z) hb
        linarith only [hm,hNR,hb']
      have hal := mul_lt_mul_of_pos_left haH hg
      have hdhal := mul_lt_mul_of_pos_left hal hd0
      have hds := congrArg (fun z : ℤ => d*z) hS
      have hbl : (x-1)*R q h-d*g*x < d*x*β := by
        linarith only [hLR,hds,hbnd,hdhal]
      have hl := mul_lt_mul_of_pos_left hlarge (show 0 < x-1 by omega)
      have hbet : (d-1)^2*x*(x-1) < β := by
        apply lt_of_mul_lt_mul_left _ (mul_nonneg hd0.le hx0.le)
        dsimp [g,T] at hl ⊢
        dsimp [g] at hbl
        linarith only [hl,hbl]
      have hxterm : 0 < (d-1)*x := mul_pos hu hx0
      have hx2 : 0 < x-2 := by omega
      have hd2 : 0 < d-2 := by omega
      have hgap1 : 0 < (d-1)*((d-2)*x-(d-1))-1 := by
        have he : 2 ≤ (d-2)*x-(d-1) := by
          have hm := mul_le_mul_of_nonneg_left hx hd2.le
          linarith only [hm,hd]
        have hm := mul_le_mul_of_nonneg_left he hu.le
        linarith only [hm,hd]
      have hgap2 : 0 < (d-1)*x*(x-2)-1 := by
        have hm := mul_le_mul_of_nonneg_left (show 1 ≤ x-2 by omega) hxterm.le
        linarith only [hm, mul_le_mul_of_nonneg_left hx hu.le,hd]
      have h1 : T*x < (d-1)^2*x*(x-1) := by
        apply sub_pos.mp
        calc
          _ = x*((d-1)*((d-2)*x-(d-1))-1) := by dsimp [T]; ring
          _ > 0 := mul_pos hx0 hgap1
      have h2 : T*(d-1) < (d-1)^2*x*(x-1) := by
        apply sub_pos.mp
        calc
          _ = (d-1)*((d-1)*x*(x-2)-1) := by dsimp [T]; ring
          _ > 0 := mul_pos hu hgap2
      exact ⟨hC,by dsimp [v]; omega,h1.trans hbet,h2.trans hbet⟩
  have hv : 0 ≤ v := by rcases hcases with h | h; exacts [(hg.trans h.2.1).le,h.2.1.le]
  have hβ : T*(d-1) < β := by rcases hcases with h | h; exacts [h.2.2.2,h.2.2.2]
  have hβ0 : 0 ≤ β := (mul_nonneg hT.le hu.le).trans hβ.le
  have hM2 : d < x+1 → v*T+c*(x+1)+T*x < R q h := by
    intro _
    rcases hcases with h | h
    · have hm := mul_lt_mul_of_pos_right h.2.2.1 (show 0 < x+1 by omega)
      have hdp : 0 < d-3 := by omega
      have hdp' : 0 < d-2 := by omega
      have hd' : g*(x+1)+T*x ≤ T*(T-1) := by
        apply sub_nonneg.mp
        calc
          _ = (d-1)*(d-3)*x^2+(d-2)*x+(d-1) := by dsimp [g,T]; ring
          _ ≥ 0 := by positivity
      linarith only [hm,hd',hM1]
    · have hm : 0 ≤ α*d := by positivity
      linarith only [hbudget,h.2.2.1,hm]
  have hM3 : v*T+α*d+T*(d-1) < R q h := by
    have hm : 0 ≤ c*(x+1) := by positivity
    linarith only [hbudget,hβ,hm]
  have hM4 : v*T+α*d+c*(x+1)+T*(min x (d-1)) < R q h := by
    have hle := mul_le_mul_of_nonneg_left (min_le_right x (d-1)) hT.le
    linarith only [hbudget,hβ,hle]
  let αn := α.toNat
  let βn := β.toNat
  have haZ : (αn : ℤ) = α := Int.toNat_of_nonneg ha0
  have hbZ : (βn : ℤ) = β := Int.toNat_of_nonneg hβ0
  have han : αn ≤ a := by exact_mod_cast (show (αn : ℤ) ≤ (a : ℤ) by rw [haZ]; dsimp [v,A] at hv; omega)
  have hbn : βn ≤ b := by exact_mod_cast (show (βn : ℤ) ≤ (b : ℤ) by rw [hbZ]; dsimp [c,B] at hc0; omega)
  have hvZ : ((a-αn : ℕ) : ℤ) = v := by rw [Nat.cast_sub han,haZ]
  have hcZ : ((b-βn : ℕ) : ℤ) = c := by rw [Nat.cast_sub hbn,hbZ]
  have hchild : Balanced q (h-1) αn (a-αn+βn) := by
    apply balanced_child_of_equation (by omega) han
    rw [haZ,hbZ]
    exact hS
  have hdZ : ((q-1 : ℕ) : ℤ) = d-1 := Nat.cast_sub (by omega : 1 ≤ q)
  have hTZ : (tangentSize (q-1) h : ℤ) = T := by
    unfold tangentSize
    push_cast [hdZ]
    rfl
  have hTZ1 : ((tangentSize (q-1) h-1 : ℕ) : ℤ) = T-1 := by
    rw [Nat.cast_sub (by unfold tangentSize; omega),hTZ]
    norm_num
  have H1 : (a-αn)*tangentSize (q-1) h+tangentSize (q-1) h*(tangentSize (q-1) h-1) < capacity (q-1) h := by
    apply Int.ofNat_lt.mp
    push_cast [hvZ,hTZ1,hTZ]
    exact hM1
  have H2 (hh : q < h+1) : (a-αn)*tangentSize (q-1) h+(b-βn)*(h+1)+tangentSize (q-1) h*h < capacity (q-1) h := by
    apply Int.ofNat_lt.mp
    push_cast [hvZ,hcZ,hTZ]
    exact hM2 (by dsimp [d,x]; exact_mod_cast hh)
  have H3 : (a-αn)*tangentSize (q-1) h+αn*q+tangentSize (q-1) h*(q-1) < capacity (q-1) h := by
    apply Int.ofNat_lt.mp
    push_cast [hvZ,haZ,hdZ,hTZ]
    exact hM3
  have H4 : (a-αn)*tangentSize (q-1) h+αn*q+(b-βn)*(h+1)+tangentSize (q-1) h*min h (q-1) < capacity (q-1) h := by
    apply Int.ofNat_lt.mp
    push_cast [hvZ,hcZ,haZ,hdZ,hTZ]
    exact hM4
  have hrect := ordinary_rect (tag := tag) (dual := dual) (by omega : 4 ≤ q) hh
    (right_budget (by omega) (by omega) han hbn bal hchild) H1 H2 (fun _ => H3) H4
  refine ⟨αn,βn,check_internal_of_rect (by omega) hh han hbn bal hchild hrect,hchild,?_,?_⟩
  · intro hpos
    rcases hcases with data | data
    · have h1 : (b : ℤ) < ((a-αn+βn : ℕ) : ℤ) := by
        rw [Nat.cast_add,hvZ,hbZ]
        dsimp [c,B] at data
        linarith only [data.2.1,data.2.2.1]
      have h2 : ((a+b : ℕ) : ℤ) < ((αn+(a-αn+βn)+(q-1)*h : ℕ) : ℤ) := by
        push_cast [haZ,hvZ,hbZ,hdZ]
        dsimp [c,g,v,A,B,x] at data ⊢
        linarith only [data.2.2.1,hd]
      exact ⟨by exact_mod_cast h1,by exact_mod_cast h2⟩
    · exact (not_lt_of_ge data.1 hpos).elim
  · intro he
    have hZ : (αn : ℤ) < (h : ℤ) := haZ.symm ▸ hend he
    exact_mod_cast hZ

end
end BDD.GeneralDegree.UniformMixed
