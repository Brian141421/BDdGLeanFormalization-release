module

public import BDdGLeanFormalization.GeneralDegree.BalancedResidue
public import BDdGLeanFormalization.GeneralDegree.OrdinaryChecks
import Mathlib.Data.List.Sort
import Mathlib.Tactic

/-! # Integer estimates for the degree-four ordinary funnel -/

namespace BDD.GeneralDegree.Funnel4

@[expose] public section

abbrev N (h : ℕ) : ℤ := capacity 4 h
abbrev L (h : ℕ) : ℤ := capacity 4 (h-1)
abbrev R (h : ℕ) : ℤ := capacity 3 h

def Balanced (h a b : ℕ) : Prop :=
  (a : ℤ)*(4*(h : ℤ)+1)+b*((h : ℤ)+1) = N h

def potential (h : ℕ) : ℤ := 12*((h : ℤ)*(h+1)-213*214)+2*1656360

theorem capacities {h : ℕ} (hh : 1 ≤ h) :
    N h = L h+R h ∧ 4*L h = (h : ℤ)*R h ∧
    4*N h = ((h : ℤ)+4)*R h ∧
    6*R h = ((h : ℤ)+1)*(h+2)*(h+3) ∧
    24*N h = ((h : ℤ)+1)*(h+2)*(h+3)*(h+4) := by
  have hs : capacity 4 (h-1)+capacity 3 h = capacity 4 h := by
    unfold capacity
    rw [show 4+(h-1)=4+h-1 by omega,show 3+h=4+h-1 by omega]
    exact HyperplaneBudgets.capacity_sum 4 h (by decide)
  have h4 := Nat.choose_succ_right_eq (3+h) 3
  rw [show 3+h-3=h by omega] at h4
  have h4' : capacity 4 (h-1)*4 = capacity 3 h*h := by
    unfold capacity
    rwa [show 4+(h-1)=3+h by omega]
  have h3 := Nat.choose_succ_right_eq (3+h) 2
  have h2 := Nat.choose_succ_right_eq (3+h) 1
  rw [Nat.choose_one_right, show 3+h-1=h+2 by omega] at h2
  rw [show 3+h-2=h+1 by omega] at h3
  have z2 : ((3+h).choose 2 : ℤ)*2 = (3+(h : ℤ))*(h+2) := by exact_mod_cast h2
  have z3 : R h*3 = ((3+h).choose 2 : ℤ)*(h+1) := by exact_mod_cast h3
  have z4 : L h*4 = R h*(h : ℤ) := by exact_mod_cast h4'
  have z0 : L h+R h = N h := by exact_mod_cast hs
  have zr : 6*R h = ((h : ℤ)+1)*(h+2)*(h+3) := by
    linear_combination 2*z3 + ((h : ℤ)+1)*z2
  have zn : 4*N h = ((h : ℤ)+4)*R h := by linear_combination z4-4*z0
  refine ⟨z0.symm,by linear_combination z4,zn,zr,?_⟩
  linear_combination 6*zn+((h : ℤ)+4)*zr

theorem local_size {h : ℕ} (hh : 212 ≤ h) :
    let x : ℤ := h
    R h*(x^2-x-4) > 4*(x^2-1)*(3*x+1)*(3*x) := by
  intro x
  have hx : (212 : ℤ) ≤ x := by change _ ≤ (h : ℤ); exact_mod_cast hh
  let y := x-212
  have hy : 0 ≤ y := by dsimp [y]; omega
  have he : 6*(R h*(x^2-x-4)-4*(x^2-1)*(3*x+1)*(3*x)) =
      1351875216+2048581886*y+38337207*y^2+270441*y^3+849*y^4+y^5 := by
    have hz : 6*R h = (x+1)*(x+2)*(x+3) := (capacities (by omega : 1 ≤ h)).2.2.2.1
    dsimp [y]
    linear_combination (x^2-x-4)*hz
  have hp : 0 < 1351875216+2048581886*y+38337207*y^2+270441*y^3+849*y^4+y^5 := by positivity
  omega

theorem right_large {h : ℕ} (hh : 212 ≤ h) :
    let x : ℤ := h
    4*(3*x+1)*(3*x) < R h ∧ (4*x+1)*(4*x-3) < R h := by
  intro x
  have hx : (212 : ℤ) ≤ x := by change _ ≤ (h : ℤ); exact_mod_cast hh
  have hp : 0 < x^2-x-4 := by nlinarith
  have H : 4*(3*x+1)*(3*x) < R h := by
    by_contra! hn
    have hm := mul_le_mul_of_nonneg_right hn hp.le
    have hlt : 4*(3*x+1)*(3*x)*(x^2-x-4) ≤ 4*(3*x+1)*(3*x)*(x^2-1) := by
      apply mul_le_mul_of_nonneg_left (by linarith)
      positivity
    have ha : R h*(x^2-x-4) > 4*(x^2-1)*(3*x+1)*(3*x) := local_size hh
    linarith only [hm,hlt,ha]
  exact ⟨H, (show (4*x+1)*(4*x-3) < 4*(3*x+1)*(3*x) by nlinarith).trans H⟩

theorem initial_bounds {h : ℕ} (hh : 374 ≤ h) :
    (4*(h : ℤ)+1)*potential h ≤ 8*N h ∧ 96*(h : ℤ)*(h+1)^2 ≤ 7*N h := by
  let x : ℤ := h
  let y := x-374
  have hy : 0 ≤ y := by dsimp [y,x]; exact sub_nonneg.mpr (by exact_mod_cast hh)
  have hz : 24*N h = (x+1)*(x+2)*(x+3)*(x+4) := (capacities (by omega : 1 ≤ h)).2.2.2.2
  change (4*x+1)*potential h ≤ 8*N h ∧ 96*x*(x+1)^2 ≤ 7*N h
  have h1 : 24*(8*N h-(4*x+1)*potential h) =
      912580992+957816528*y+5510104*y^2+10896*y^3+8*y^4 := by
    change 24*(8*N h-(4*x+1)*(12*(x*(x+1)-213*214)+2*1656360)) = _
    dsimp [y]
    linear_combination 8*hz
  have h2 : 24*(7*N h-96*x*(x+1)^2) =
      19477422000+524067042*y+3363881*y^2+8238*y^3+7*y^4 := by
    dsimp [y]
    linear_combination 7*hz
  have hp : 0 ≤ 912580992+957816528*y+5510104*y^2+10896*y^3+8*y^4 := by positivity
  have hb : 0 ≤ 19477422000+524067042*y+3363881*y^2+8238*y^3+7*y^4 := by positivity
  exact ⟨by omega, by omega⟩

/-- All comparisons in the funnel take place over the integers before casting counts. -/
theorem select_counts {h a b : ℕ} (hh : 213 ≤ h) :
    let x : ℤ := h
    let g := 3*(x-1)
    let C := L h-x*((a : ℤ)+b)
    ∃ α β : ℤ, 0 ≤ α ∧ C ≤ g*α ∧
      (0 < C → g*α < C+g*x) ∧ (C ≤ 0 → α < x) ∧
      g*α+x*β = L h-(a : ℤ)*x := by
  intro x g C
  have hx : (213 : ℤ) ≤ x := by change _ ≤ (h : ℤ); exact_mod_cast hh
  have hg : 0 < g := by dsimp [g]; omega
  let lo := if 0 < C then (C+g-1)/g else 0
  obtain ⟨α,β,hlo,hα,he⟩ := balanced_split_exact_residue (q := 4) (h := h) (a := a)
    (by decide) (by omega) lo
  have hg' : (((4-1)*(h-1) : ℕ) : ℤ) = g := by
    dsimp [g,x]
    rw [Nat.cast_sub (by omega : 1 ≤ h)]
    norm_num
  rw [hg'] at he
  have hp : (h : ℤ)/Nat.gcd (4-1) h ≤ x := by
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


/-- Signed slack at the starting configuration. -/
abbrev slack (h a b : ℕ) : ℤ := L h-(h : ℤ)*((a : ℤ)+b)

set_option maxHeartbeats 850000 in
theorem split_estimates {h a b : ℕ} (hh : 213 ≤ h) (ha : h+1 < a)
    (bal : Balanced h a b) (reserve : 0 < slack h a b → 12*h ≤ b) :
    ∃ α β : ℕ, α ≤ a ∧ β ≤ b ∧ Balanced (h-1) α (a-α+β) ∧
      (a-α)*(3*h+1)+(3*h+1)*(3*h) < capacity 3 h ∧
      (a-α)*(3*h+1)+(b-β)*(h+1)+(3*h+1)*h < capacity 3 h ∧
      (a-α)*(3*h+1)+(b-β)*(h+1)+α*4+(3*h+1)*3 < capacity 3 h ∧
      (0 < slack h a b → b < a-α+β ∧ (b-β : ℕ) < 3*h) ∧
      (slack h a b ≤ 0 → α < h) := by
  let x : ℤ := h
  let A : ℤ := a
  let B : ℤ := b
  let C := slack h a b
  let g := 3*(x-1)
  let T := 3*x+1
  let t := 4*x+1
  let z := R h-4*A-B
  have hx : (213 : ℤ) ≤ x := by change _ ≤ (h : ℤ); exact_mod_cast hh
  have hx0 : 0 < x := by omega
  have hg : 0 < g := by dsimp [g]; omega
  have ht : 0 < t := by dsimp [t]; omega
  have hT : 0 < T := by dsimp [T]; omega
  have hB : 0 ≤ B := Int.natCast_nonneg _
  have hA : 0 ≤ A := Int.natCast_nonneg _
  have hA' : x+1 < A := by change (h : ℤ)+1 < (a : ℤ); exact_mod_cast ha
  obtain ⟨α,β,ha0,hlower,hupper,hend,hS⟩ := select_counts (a := a) (b := b) hh
  change C ≤ g*α at hlower
  change (0 < C → g*α < C+g*x) at hupper
  change (C ≤ 0 → α < x) at hend
  change g*α+x*β = L h-A*x at hS
  let v := A-α
  let c := B-β
  obtain ⟨hNL,hLR,hNR,_,_⟩ := capacities (by omega : 1 ≤ h)
  change 4*L h = x*R h at hLR
  change 4*N h = (x+4)*R h at hNR
  have hb : A*t+B*(x+1) = N h := bal
  have hcEq : x*c = g*α-C := by
    change g*α+x*β = L h-A*x at hS
    dsimp [c,C,slack,x,A,B]
    linarith only [hS]
  have hc0 : 0 ≤ c := nonneg_of_mul_nonneg_right (by rw [hcEq]; omega) hx0
  have hez : z = g*A-C := by
    dsimp [z,g,C,slack]
    dsimp [t] at hb
    linarith only [hb,hNL]
  have hz1 : g*R h ≤ t*z := by
    have he : t*(4*A+B) ≤ 4*N h := by
      have hm := mul_le_mul_of_nonneg_left (show t ≤ 4*(x+1) by dsimp [t]; omega) hB
      linarith only [hm,hb]
    dsimp [g,t,z]
    linarith only [he,hNR]
  have hz2 : 4*(x+1)*z ≤ 3*x*R h := by
    have he : N h ≤ (x+1)*(4*A+B) := by
      have hm := mul_le_mul_of_nonneg_left (show t ≤ 4*(x+1) by dsimp [t]; omega) hA
      linarith only [hm,hb]
    dsimp [z]
    linarith only [he,hNR]
  have hV : 4*(x^2-1)*v ≤ x*R h := by
    have he : g*v ≤ z := by dsimp [v]; linarith only [hez,hlower]
    have hm := mul_le_mul_of_nonneg_left he (show 0 ≤ 4*(x+1) by positivity)
    dsimp [g] at hm
    linarith only [hm,hz2]
  have hM1 : v*T+T*(T-1) < R h := by
    have hm := mul_le_mul_of_nonneg_right hV hT.le
    have hs := local_size (h := h) (by omega : 212 ≤ h)
    change R h*(x^2-x-4) > 4*(x^2-1)*(3*x+1)*(3*x) at hs
    have hn : 0 < 4*(x^2-1) := by nlinarith
    apply lt_of_mul_lt_mul_left _ hn.le
    dsimp [T] at hm ⊢
    linarith only [hm,hs]
  obtain ⟨hlarge,hlarge'⟩ := right_large (h := h) (by omega : 212 ≤ h)
  have hlargeT : 4*T*(T-1) < R h := by dsimp [T,x]; linarith only [hlarge]
  have hRbig : t*(x+g) < R h := by simpa [t,g,show x+3*(x-1)=4*x-3 by ring] using hlarge'
  have hbudget : v*T+c*(x+1)+α*4+β = R h := by
    dsimp [v,c,T]
    dsimp [t] at hb
    dsimp [g] at hS
    linarith only [hb,hS,hNL]
  have hcases :
      (0 < C ∧ g < v ∧ c < g ∧ 3*T < β) ∨
      (C ≤ 0 ∧ 0 < v ∧ x*T < β) := by
    by_cases hpos : 0 < C
    · left
      have hlow : g*(x+g) < z := by
        have hh := mul_lt_mul_of_pos_left hRbig hg
        apply lt_of_mul_lt_mul_left _ ht.le
        linarith only [hh,hz1]
      have hv : g < v := by
        apply lt_of_mul_lt_mul_left _ hg.le
        have hm := hupper hpos
        dsimp [v]
        linarith only [hm,hlow,hez]
      have hclt : c < g := by
        apply lt_of_mul_lt_mul_left _ hx0.le
        linarith only [hcEq,hupper hpos]
      have hr : 12*x ≤ B := by
        change (12 : ℤ)*(h : ℤ) ≤ (b : ℤ)
        exact_mod_cast reserve hpos
      exact ⟨hpos,hv,hclt,by dsimp [c,g,T] at *; linarith only [hr,hclt]⟩
    · right
      have hC : C ≤ 0 := le_of_not_gt hpos
      have haH := hend hC
      have hp : R h ≤ 4*(A+B) := by
        apply le_of_mul_le_mul_left _ hx0
        change L h-x*(A+B) ≤ 0 at hC
        linarith only [hLR,hC]
      have hm := mul_le_mul_of_nonneg_left hp (show 0 ≤ x+1 by omega)
      have hbnd : 4*x*A ≤ R h := by
        dsimp [t] at hb
        linarith only [hm,hNR,hb]
      have hal := mul_lt_mul_of_pos_left haH hg
      have hl := mul_lt_mul_of_pos_left hlargeT (show 0 < x-1 by omega)
      have hbet : 9*x*(x-1) < β := by
        apply lt_of_mul_lt_mul_left _ (show 0 ≤ 4*x by positivity)
        dsimp [T,g] at hal hl hS ⊢
        linarith only [hLR,hS,hbnd,hal,hl]
      refine ⟨hC,by dsimp [v]; omega, ?_⟩
      exact (show x*T < 9*x*(x-1) by dsimp [T]; nlinarith [sq_nonneg (x-213)]).trans hbet
  have hv : 0 ≤ v := by rcases hcases with h | h; exacts [(hg.trans h.2.1).le,h.2.1.le]
  have hβ : 3*T < β := by
    rcases hcases with h | h
    · exact h.2.2.2
    · exact (mul_le_mul_of_nonneg_right (show (3 : ℤ) ≤ x by omega) hT.le).trans_lt h.2.2
  have hM2 : v*T+c*(x+1)+T*x < R h := by
    rcases hcases with h | h
    · have hm := mul_lt_mul_of_pos_right h.2.2.1 (show 0 < x+1 by omega)
      have hd : g*(x+1)+T*x ≤ T*(T-1) := by dsimp [g,T]; nlinarith
      linarith only [hm,hd,hM1]
    · have hm : 0 ≤ α*4 := by positivity
      linarith only [hbudget,h.2.2,hm]
  have hM3 : v*T+c*(x+1)+α*4+T*3 < R h := by linarith only [hbudget,hβ]
  let αn := α.toNat
  let βn := β.toNat
  have haZ : (αn : ℤ) = α := Int.toNat_of_nonneg ha0
  have hbZ : (βn : ℤ) = β := Int.toNat_of_nonneg (by nlinarith [hT])
  have han : αn ≤ a := by exact_mod_cast (show (αn : ℤ) ≤ (a : ℤ) by rw [haZ]; dsimp [v,A] at hv; omega)
  have hbn : βn ≤ b := by exact_mod_cast (show (βn : ℤ) ≤ (b : ℤ) by rw [hbZ]; dsimp [c,B] at hc0; omega)
  have hvZ : ((a-αn : ℕ) : ℤ) = v := by rw [Nat.cast_sub han,haZ]
  have hcZ : ((b-βn : ℕ) : ℤ) = c := by rw [Nat.cast_sub hbn,hbZ]
  have hstep : Balanced (h-1) αn (a-αn+βn) := by
    unfold Balanced
    push_cast [Nat.cast_sub (by omega : 1 ≤ h),haZ,hbZ,hvZ]
    change α*(4*(x-1)+1)+(v+β)*(x-1+1) = L h
    dsimp [g] at hS
    dsimp [v]
    linarith only [hS]
  have m1 : ((a-αn : ℕ) : ℤ)*(3*(h : ℤ)+1)+(3*(h : ℤ)+1)*(3*(h : ℤ)) < R h := by
    rw [hvZ]
    change v*T+T*(3*x) < R h
    linarith only [hM1,show T-1=3*x by dsimp [T]; ring]
  have m2 : ((a-αn : ℕ) : ℤ)*(3*(h : ℤ)+1)+((b-βn : ℕ) : ℤ)*((h : ℤ)+1)+
      (3*(h : ℤ)+1)*(h : ℤ) < R h := by rw [hvZ,hcZ]; exact hM2
  have m3 : ((a-αn : ℕ) : ℤ)*(3*(h : ℤ)+1)+((b-βn : ℕ) : ℤ)*((h : ℤ)+1)+
      (αn : ℤ)*4+(3*(h : ℤ)+1)*3 < R h := by rw [hvZ,hcZ,haZ]; exact hM3
  refine ⟨αn,βn,han,hbn,hstep,by exact_mod_cast m1,by exact_mod_cast m2,by exact_mod_cast m3,?_,?_⟩
  · intro hpos
    rcases hcases with data | data
    · have h1 : (b : ℤ) < ((a-αn+βn : ℕ) : ℤ) := by
        rw [Nat.cast_add,hvZ,hbZ]
        dsimp [c,B] at data
        linarith only [data.2.1,data.2.2.1]
      have h2 : ((b-βn : ℕ) : ℤ) < 3*(h : ℤ) := by
        rw [hcZ]
        dsimp [g,x] at data
        linarith only [data.2.2.1]
      exact ⟨by exact_mod_cast h1,by exact_mod_cast h2⟩
    · exact (not_lt_of_ge data.1 hpos).elim
  · intro he
    have hZ : (αn : ℤ) < (h : ℤ) := haZ.symm ▸ hend he
    exact_mod_cast hZ

end
end BDD.GeneralDegree.Funnel4
