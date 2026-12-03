module

public import BDdGLeanFormalization.GeneralDegree.UniformMixedLargeArithmetic
public import BDdGLeanFormalization.GeneralDegree.OrdinarySoundness
import Mathlib.Data.ZMod.Basic

/-! # The large-degree square endpoint at height three -/

namespace BDD.GeneralDegree.UniformMixed

@[expose] public section

theorem height_two_capacity (q : ℕ) : 2*L q 3 = ((q : ℤ)+2)*((q : ℤ)+1) := by
  have he := choose_two_scaled (q+2)
  rw [← Nat.choose_symm_add] at he
  change 2*((capacity q 2 : ℕ) : ℤ) = _ at he
  push_cast at he
  linarith only [he]

theorem base_residue (q : ℕ) :
    (3 : ℤ) ∣ L q 3-2*((q : ℤ)-1)*(((if q%3=0 then 1 else 0) : ℕ) : ℤ) := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
  have hz := congrArg (Int.cast : ℤ → ZMod 3) (height_two_capacity q)
  push_cast at hz ⊢
  have he : ((q : ZMod 3) = 0) ↔ q%3=0 := by
    rw [ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero]
  have hc : (if q%3=0 then (1 : ZMod 3) else 0) =
      (if (q : ZMod 3)=0 then 1 else 0) := by
    by_cases h : q%3=0
    · simp [h,he.mpr h]
    · have hq : (q : ZMod 3) ≠ 0 := fun z => h (he.mp z)
      simp [h,hq]
  rw [hc]
  have hf : ∀ x y : ZMod 3, 2*y=(x+2)*(x+1) →
      y-2*(x-1)*(if x=0 then 1 else 0)=0 := by decide +kernel
  exact hf _ _ hz

set_option maxHeartbeats 600000 in
theorem large_base_split {q a b : ℕ} {tag : GroupTag} {dual : Bool}
    (hq : 260 ≤ q) (bal : Balanced q 3 a b) (ha : 18 ≤ a) (res : Reserve q 3 b) :
    ∃ α β : ℕ, α ≤ 1 ∧ 3*(a-α+β) = (q+2-2*α).choose 2 ∧
      (let step : InternalStep := ⟨α,β,0⟩
       step.check (state q 3 a b tag dual) = some (state q 2 α (a-α+β) .cone dual,
         step.ordinaryRight (state q 3 a b tag dual))) := by
  let d : ℤ := q
  let A : ℤ := a
  let B : ℤ := b
  let t := 3*d+1
  let T := 3*d-2
  let α : ℕ := if q%3=0 then 1 else 0
  have ha1 : α ≤ 1 := by unfold α; split <;> omega
  have haA : α ≤ a := by omega
  have haZ : (α : ℤ) ≤ 1 := by exact_mod_cast ha1
  have ha0 : (0 : ℤ) ≤ α := Int.natCast_nonneg _
  have hd : (260 : ℤ) ≤ d := by change _ ≤ (q : ℤ); exact_mod_cast hq
  have hd0 : 0 < d := by omega
  have ht : 0 < t := by dsimp [t]; omega
  have hT : 0 < T := by dsimp [T]; omega
  obtain ⟨hNL,_,_,hNR⟩ := capacities (by omega : 1 ≤ q) (by decide : 1 ≤ 3)
  change 3*N q 3 = (d+3)*L q 3 at hNR
  have hL : 2*L q 3 = (d+2)*(d+1) := height_two_capacity q
  have hb : A*t+4*B=N q 3 := by
    have he := signed_balance bal
    dsimp [t,d,A,B]
    norm_num at he
    linarith only [he]
  have hres : 7*N q 3 ≤ 128*B := by
    unfold Reserve at res
    have he := Int.ofNat_le.mpr res
    push_cast at he
    linarith only [he]
  have hdiv := base_residue q
  change (3 : ℤ) ∣ L q 3-2*(d-1)*(α : ℤ) at hdiv
  obtain ⟨β,hβ⟩ := dvd_sub hdiv (dvd_mul_right (3 : ℤ) A)
  have hbEq : 3*β+3*A+2*(d-1)*(α : ℤ)=L q 3 := by linarith only [hβ]
  have haBound : A*t ≤ N q 3 := by linarith only [hb,Int.natCast_nonneg b]
  have haBound' := mul_le_mul_of_nonneg_left haZ (show 0 ≤ 2*(d-1) by omega)
  have hbLow : d^2 ≤ 18*β := by
    have h1 := congrArg (fun v : ℤ => t*v) hbEq
    have h2 := mul_le_mul_of_nonneg_right haBound' ht.le
    have h3 : 3*t*β ≥ (d-1)*d*(d-3) := by
      have hcalc := congrArg (fun v : ℤ => (d-1)*v) hL
      dsimp [t] at h1 h2 haBound ⊢
      linarith only [h1,h2,haBound,hNR,hcalc]
    have hp : d*(3*d+1) ≤ 6*(d-1)*(d-3) := by nlinarith only [sq_nonneg (d-260),hd]
    have hp' := mul_le_mul_of_nonneg_left hp hd0.le
    apply le_of_mul_le_mul_right _ ht
    dsimp [t] at h3 ⊢
    linarith only [h3,hp']
  have hb0 : 0 ≤ β := by nlinarith only [sq_nonneg d,hbLow]
  have hbHi : β ≤ B := by
    have h1 : 3*β ≤ L q 3 := by
      have he := mul_nonneg (show 0 ≤ 2*(d-1) by omega) ha0
      linarith only [hbEq,he,Int.natCast_nonneg a]
    have h2 := mul_le_mul_of_nonneg_right (show (256 : ℤ) ≤ 7*(d+3) by omega)
      (show 0 ≤ L q 3 by positivity)
    linarith only [h1,h2,hNR,hres,Int.natCast_nonneg b]
  let βn := β.toNat
  have hβZ : (βn : ℤ) = β := Int.toNat_of_nonneg hb0
  have hbN : βn ≤ b := by
    apply Int.ofNat_le.mp
    rw [hβZ]
    exact hbHi
  have child : Balanced q 2 α (a-α+βn) := by
    apply balanced_child_of_equation (h := 3) (by decide) haA
    rw [hβZ]
    change (d-1)*(3-1)*(α : ℤ)+3*β = L q 3-A*3
    linarith only [hbEq]
  have budget := right_budget (by omega : 1 ≤ q) (by decide : 1 ≤ 3) haA hbN bal child
  have hTv : (tangentSize (q-1) 3 : ℤ)=T := by
    unfold tangentSize
    push_cast [Nat.cast_sub (by omega : 1 ≤ q)]
    dsimp [T,d]
    ring
  let v := A-(α : ℤ)
  let c := B-β
  have hv : ((a-α : ℕ) : ℤ) = v := Nat.cast_sub haA
  have hc : ((b-βn : ℕ) : ℤ) = c := by rw [Nat.cast_sub hbN,hβZ]
  have hbud := congrArg (Int.ofNat) budget
  simp only [Int.ofNat_eq_natCast] at hbud
  push_cast [hv,hc,hTv,hβZ] at hbud
  change v*T+(α : ℤ)*d+c*4+β=R q 3 at hbud
  have hCo : 9*d^2 < 4*c+β := by
    have h1 : 3*β ≤ L q 3 := by
      have he := mul_nonneg (show 0 ≤ 2*(d-1) by omega) ha0
      linarith only [hbEq,he,Int.natCast_nonneg a]
    have h2 : d^2 < 2*L q 3 := by nlinarith only [hL,hd]
    have hm := mul_lt_mul_of_pos_right (show (1728 : ℤ) < 7*d-75 by omega)
      (show 0 < L q 3 by nlinarith only [h2,sq_nonneg d])
    dsimp [c]
    linarith only [h1,h2,hm,hres,hNR]
  have hT2 : T*(T-1)<9*d^2 := by dsimp [T]; nlinarith only [hd]
  have hLast : T*3<β := by
    have hp : 54*T < d^2 := by dsimp [T]; nlinarith only [sq_nonneg (d-260),hd]
    linarith only [hp,hbLow]
  have h1 : v*T+T*(T-1)<R q 3 := by
    linarith only [hbud,hCo,hT2,mul_nonneg ha0 hd0.le]
  have h3 : v*T+(α : ℤ)*d+T*(d-1)<R q 3 := by
    have hm : T*(d-1) ≤ T*(T-1) := mul_le_mul_of_nonneg_left (by dsimp [T]; omega) hT.le
    linarith only [hm,hT2,hCo,hbud]
  have h4 : v*T+(α : ℤ)*d+c*4+T*3<R q 3 := by linarith only [hLast,hbud]
  have m1 : (a-α)*tangentSize (q-1) 3+tangentSize (q-1) 3*(tangentSize (q-1) 3-1)<capacity (q-1) 3 := by
    apply Int.ofNat_lt.mp
    push_cast [hv,Nat.cast_sub (by unfold tangentSize; omega : 1 ≤ tangentSize (q-1) 3),hTv]
    exact h1
  have m3 : (a-α)*tangentSize (q-1) 3+α*q+tangentSize (q-1) 3*(q-1)<capacity (q-1) 3 := by
    apply Int.ofNat_lt.mp
    push_cast [hv,Nat.cast_sub (by omega : 1 ≤ q),hTv]
    exact h3
  have m4 : (a-α)*tangentSize (q-1) 3+α*q+(b-βn)*4+tangentSize (q-1) 3*min 3 (q-1)<capacity (q-1) 3 := by
    rw [min_eq_left (by omega)]
    apply Int.ofNat_lt.mp
    push_cast [hv,hc,hTv]
    exact h4
  have hr := ordinary_rect (tag := tag) (dual := dual) (by omega : 4 ≤ q) (by decide : 3 ≤ 3)
    budget m1 (by omega) (fun _ => m3) m4
  refine ⟨α,βn,ha1,?_,check_internal_of_rect (by omega) (by decide) haA hbN bal child hr⟩
  have e : α = 0 ∨ α = 1 := by omega
  rcases e with e|e
  · have he := child
    simp only [Balanced,e,zero_mul,zero_add,Nat.sub_zero] at he ⊢
    rw [capacity,Nat.choose_symm_add] at he
    simpa only [Nat.mul_comm,zero_mul,Nat.sub_zero] using he
  · have he := signed_balance child
    rw [e] at he
    push_cast at he
    have hz := choose_two_scaled q
    have htgt : (q+2-2*α)=q := by omega
    rw [htgt]
    apply Int.ofNat_inj.mp
    push_cast [e]
    change 3*((a-1+βn : ℕ) : ℤ) = (q.choose 2 : ℤ)
    push_cast
    linarith only [he,hL,hz]

theorem large_base_achieves {K : Type*} [Field K] [Infinite K]
    {q a b : ℕ} {tag : GroupTag} {dual : Bool} (hq : 260 ≤ q)
    (bal : Balanced q 3 a b) (ha : 18 ≤ a) (res : Reserve q 3 b) :
    OrdinaryAchieves K (state q 3 a b tag dual) := by
  obtain ⟨α,β,hα,hb,checked⟩ := large_base_split (tag := tag) (dual := dual) hq bal ha res
  apply InternalStep.sound_ordinary rfl checked
  exact (ordinary_square_fills (K := K) (V := ExteriorSquare.Coord K (q+2))
    (by omega : 0 < q) (ExteriorSquare.finrank_coord _ _).symm hα
    (by omega) (by omega) hb).achieves rfl

end
end BDD.GeneralDegree.UniformMixed
