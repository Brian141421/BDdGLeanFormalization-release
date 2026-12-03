module

public import BDdGLeanFormalization.GeneralDegree.QuarticUniform.Prefixes
import Mathlib.Tactic

/-! # The dual tangent split and its two-layer grouped-square endpoint -/

namespace BDD.GeneralDegree.QuarticUniform

open SmallBlocks UniformRoot Margins
open UniformMixed (N L R)

@[expose] public section

theorem dual_right_sizes {d : ℕ} (hd : 8 ≤ d) :
    tangentSize (d-1) 3 = 3*d-2 ∧
      (tangentProjection .five d).right = 9*d-11 ∧
      (tangentProjection .two d).right = 12*d-10 := by
  change (d-1)*3+1 = 3*d-2 ∧ 3*((d-1)*3+1)-5 = 9*d-11 ∧
    4*((d-1)*3+1)-2 = 12*d-10
  omega

set_option maxHeartbeats 1200000 in
theorem right_dual_rect {d a b α β u v : ℕ} (hd : 8 ≤ d)
    (hbudget : ((HyperplaneBudgets.rightBudget d 3 a b α β+
      u*(9*d-11)+v*(12*d-10) : ℕ) : ℤ) = R d 3)
    (hearly : let t := tangentSize (d-1) 3
      let w := 9*d-11
      let p := 12*d-10
      ((a-α : ℕ):ℚ)*t+(α : ℚ)*d+u*w+v*p+(p : ℚ)^2 < capacity (d-1) 3)
    (hlast : 3*((12*d-10 : ℕ):ℚ) < (β : ℚ)) :
    (routedRight ⟨d,3,a,b,blocks u v,.tangent,true,0⟩ ⟨α,β,0⟩ u v
      (fun j => tangentProjection j d)).rect = true := by
  let t := tangentSize (d-1) 3
  let w := 9*d-11
  let p := 12*d-10
  have ⟨ht,hw,hp⟩ := dual_right_sizes hd
  have h1 : d < t := by change d < tangentSize (d-1) 3; omega
  have h2 : t < w := by change tangentSize (d-1) 3 < 9*d-11; omega
  have h3 : w < p := by dsimp [w,p]; omega
  have hn : (((a-α : ℕ):ℚ)*t+(α : ℚ)*d+((b-β : ℕ):ℚ)*4+u*w+v*p) =
      (capacity (d-1) 3 : ℚ)-β := by
    have he : ((HyperplaneBudgets.rightBudget d 3 a b α β+u*w+v*p : ℕ) : ℚ) =
        (capacity (d-1) 3 : ℚ) := by exact_mod_cast hbudget
    unfold HyperplaneBudgets.rightBudget at he
    change (((a-α)*t+α*d+(b-β)*4+β+u*w+v*p : ℕ):ℚ) = _ at he
    push_cast at he
    linarith only [he]
  have hU : 0 ≤ (u : ℚ)*w := by positivity
  have hT : 0 ≤ ((a-α : ℕ):ℚ)*t := by positivity
  have hA : 0 ≤ (α : ℚ)*d := by positivity
  have hcmp {z : ℕ} (hz : z ≤ p) : (p : ℚ)*((z : ℚ)-1) ≤ (p : ℚ)^2 := by
    have he : (z : ℚ) ≤ p := by exact_mod_cast hz
    have h := mul_le_mul_of_nonneg_left (show (z : ℚ)-1 ≤ p by linarith) (show 0 ≤ (p : ℚ) by positivity)
    simpa only [pow_two] using h
  change ((a-α : ℕ):ℚ)*t+(α : ℚ)*d+u*w+v*p+(p : ℚ)^2 < _ at hearly
  refine split_rect (P := fun j => tangentProjection j d) (p := p)
    (pieces := [(v,p),(u,w),(a-α,t),(α,d),(b-β,4)])
    (by omega) (by rw [hw]; omega) (by rw [hp]; omega) ?_ ?_ ?_ ?_ ?_
  · rw [hw,hp,add_zero]
    exact hbudget
  · change [(a-α,t),(α,d),(b-β,4),(u,(tangentProjection .five d).right),
      (v,(tangentProjection .two d).right)].Perm _
    rw [hw,hp]
    exact (List.perm_middle (l₁ := [_,_,_,_]) (l₂ := [])).trans
      ((List.perm_middle (l₁ := [_,_,_]) (l₂ := [])).cons _)
  · simp [List.pairwise_cons]; omega
  · simp; omega
  · apply prefix_five (by omega) (by omega) (by omega) (by omega) (by decide)
    · linarith only [hearly,hcmp (z := p) le_rfl,hU,hT,hA]
    · linarith only [hearly,hcmp h3.le,hT,hA]
    · linarith only [hearly,hcmp (h2.trans h3).le,hA]
    · linarith only [hearly,hcmp ((h1.trans h2).trans h3).le]
    · norm_num only [Nat.cast_ofNat]
      change 3*(p : ℚ) < (β : ℚ) at hlast
      linarith only [hn,hlast]

structure RightEntry (d r : ℕ) (C : QuarticCounts d r) where
  step : InternalStep
  leaf : MixedState
  system : RightSystem
  allocation : List ℕ
  checked : step.check (rightRoot C) = some (leaf,system)
  leaf_degree : leaf.degree = d
  leaf_blocks : leaf.blocks = blocks C.u C.v
  terminal : Terminal.check leaf (.groupedSquare allocation) = true

set_option maxHeartbeats 1500000 in
theorem right_entry {d r : ℕ} (C : QuarticCounts d r) (hd : 5000 ≤ d) :
    Nonempty (RightEntry d r C) := by
  let α : ℕ := if d%3=0 then 1 else 0
  let a := C.b-C.marked
  let b := C.a
  let u := C.u
  let v := C.v
  let J := C.marked
  have hdq : (5000:ℚ) ≤ d := by exact_mod_cast hd
  have ha₁ : α ≤ 1 := by dsimp [α]; split <;> omega
  have haQ : (α : ℚ) ≤ 1 := by exact_mod_cast ha₁
  have ha : α ≤ a := by
    have h := right_terminal_epsilon_available_pos d hdq
    have hl := C.ordinary_outside_lower hd
    change 0 < bl d-1 at h
    change bl d ≤ (a : ℚ) at hl
    have h' : (α : ℚ) ≤ (a : ℚ) := by linarith only [h,hl,haQ]
    exact_mod_cast h'
  obtain ⟨β,hβ⟩ := dvd_sub (UniformMixed.base_residue d) (dvd_mul_right (3 : ℤ) (C.b : ℤ))
  have he : 3*β+3*(C.b : ℤ)+2*((d : ℤ)-1)*(α : ℤ) = L d 3 := by
    change L d 3-2*((d : ℤ)-1)*(α : ℤ)-3*(C.b : ℤ)=3*β at hβ
    linarith only [hβ]
  have heQ : 3*(β : ℚ)+3*(C.b : ℚ)+2*((d : ℚ)-1)*(α : ℚ) = capSquare d := by
    rw [← cap_square, capacity_swap 2 d]
    exact_mod_cast he
  have haLo := mul_nonneg (show 0 ≤ 2*((d : ℚ)-1) by linarith only [hdq]) (show 0 ≤ (α : ℚ) by positivity)
  have haHi := mul_le_mul_of_nonneg_left haQ (show 0 ≤ 2*((d : ℚ)-1) by linarith only [hdq])
  have hLo : gammaLo d ≤ (β : ℚ) := by unfold gammaLo; linarith only [heQ,C.b_upper,haHi]
  have hHi : (β : ℚ) ≤ gammaHi d := by unfold gammaHi; linarith only [heQ,C.b_lower,haLo]
  have hβ0 : 0 ≤ (β : ℚ) := (right_terminal_beta_nonnegative_pos d hdq).le.trans hLo
  have hβ1 : (β : ℚ) ≤ (b : ℚ) := by
    have h := right_terminal_beta_available_pos d hdq
    unfold right_terminal_beta_available at h
    dsimp [b]
    linarith only [h,hHi,C.a_lower]
  obtain ⟨hβN,eqZ,eqQ⟩ := signed_to_natural hβ0 hβ1
  let bn := β.toNat
  let p := fun j => tangentProjection j d
  have hP : ∀ j, localProjection d 3 .tangent true j.block = some (p j) :=
    fun j => localProjection_dual_tangent j (by omega)
  have hpar := rightRoot_budget C hd
  have hLB : ((HyperplaneBudgets.leftBudget d 3 a α bn+u*(p .five).left+v*(p .two).left : ℕ) : ℤ) =
      L d 3 := by
    rw [HyperplaneBudgets.leftBudget_eq _ _ _ _ _ (by omega) (by decide) ha]
    change ((a*3+α*((d-1)*2)+bn*3+u*9+v*12 : ℕ):ℤ) = _
    have ea : (a : ℤ) = (C.b : ℤ)-(J : ℤ) := Nat.cast_sub C.available
    push_cast [Nat.cast_sub (show 1 ≤ d by omega),show (bn : ℤ) = β from eqZ,ea]
    dsimp [J,QuarticCounts.marked,u,v]
    linear_combination he
  have hRB := split_budget (e := 0) (q := d) (h := 3) (u := u) (v := v)
    (by omega) (by decide) ha hβN hP (hpar.trans (add_zero _).symm) hLB
  obtain ⟨ht,hw,hp⟩ := dual_right_sizes (show 8 ≤ d by omega)
  rw [show (p .five).right = 9*d-11 from hw,show (p .two).right = 12*d-10 from hp,add_zero] at hRB
  have htq : (tangentSize (d-1) 3 : ℚ) = 3*(d : ℚ)-2 := by
    rw [ht,Nat.cast_sub (show 2 ≤ 3*d by omega)]
    push_cast
    rfl
  have hwq : ((9*d-11 : ℕ):ℚ) = 9*(d : ℚ)-11 := by
    rw [Nat.cast_sub (show 11 ≤ 9*d by omega)]
    push_cast
    rfl
  have hpq : ((12*d-10 : ℕ):ℚ) = 12*(d : ℚ)-10 := by
    rw [Nat.cast_sub (show 10 ≤ 12*d by omega)]
    push_cast
    rfl
  have hEarly : (((a-α : ℕ):ℚ)*tangentSize (d-1) 3+(α : ℚ)*d+
      u*(9*d-11 : ℕ)+v*(12*d-10 : ℕ)+((12*d-10 : ℕ):ℚ)^2) < capacity (d-1) 3 := by
    have hau : ((a-α : ℕ):ℚ) ≤ bprehi d := by
      have hh : a-α ≤ C.b := (Nat.sub_le ..).trans (Nat.sub_le ..)
      exact (show ((a-α : ℕ):ℚ) ≤ (C.b : ℚ) by exact_mod_cast hh).trans C.b_upper
    have hU : (u : ℚ) ≤ 3*(d : ℚ)/5 := by
      have hu : 5*u ≤ 3*d := by have := C.loss_bound; dsimp [u]; omega
      have hh : 5*(u : ℚ) ≤ 3*(d : ℚ) := by exact_mod_cast hu
      linarith only [hh]
    have hV : (v : ℚ) ≤ 4 := by dsimp [v]; exact_mod_cast C.two_bound
    have ha' := mul_le_mul_of_nonneg_right hau (show 0 ≤ 3*(d : ℚ)-2 by linarith only [hdq])
    have hu' := mul_le_mul_of_nonneg_right hU (show 0 ≤ 9*(d : ℚ)-11 by linarith only [hdq])
    have hv' := mul_le_mul_of_nonneg_right hV (show 0 ≤ 12*(d : ℚ)-10 by linarith only [hdq])
    have hz := mul_le_mul_of_nonneg_right haQ (show 0 ≤ (d:ℚ) by positivity)
    have h := right_terminal_all_early_prefixes_pos d hdq
    unfold right_terminal_all_early_prefixes at h
    rw [htq,hwq,hpq,capacity_swap (d-1) 3,cap_left_right₁ (by omega)]
    linarith only [h,ha',hu',hv',hz]
  have hLast : 3*((12*d-10 : ℕ):ℚ) < (bn : ℚ) := by
    rw [hpq,show (bn : ℚ) = (β : ℚ) from eqQ]
    have h := right_terminal_final_cone_prefix_pos d hdq
    unfold right_terminal_final_cone_prefix at h
    linarith only [h,hLo]
  have hrect := right_dual_rect (a := a) (b := b) (u := u) (v := v) (by omega) hRB hEarly hLast
  let leaf : MixedState := ⟨d,2,α,a-α+bn,blocks u v,.cone,true,0⟩
  let pp := projectionList u v (fun j => coneProjection j 2)
  have hpL : leaf.projections = some pp :=
    projections_eq rfl (fun j => localProjection_dual_cone j (show 8 ≤ d by omega))
  have hvL : leaf.validBudget pp = true := by
    apply valid_of_budget rfl (show 2 ≤ d by omega) (show 2 ≤ 2 by decide)
    rw [nominal_eq]
    change ((HyperplaneBudgets.leftBudget d 3 a α bn+u*9+v*12 : ℕ):ℤ) = L d 3+0
    exact hLB.trans (add_zero _).symm
  have hv : (rightRoot C).validBudget (projectionList u v p) = true :=
    valid_of_budget rfl (show 2 ≤ d by omega) (show 2 ≤ 3 by decide) (hpar.trans (add_zero _).symm)
  have hcheck := checked_split (q := d) (u := u) (v := v) (e := 0) (c := true)
    (show 3 ≤ 3 by decide) ha hβN hP (fun _ => rfl) hv hLB hpL hvL hrect
  let n := d+2-2*α
  have hn : d ≤ n := by dsimp [n]; omega
  have hsum : 3*(a-α+bn+J) = n.choose 2 := by
    have ea : a+J = C.b := Nat.sub_add_cancel C.available
    have ea' := congrArg (fun z : ℕ => (z : ℤ)) ea
    push_cast at ea'
    have hsumZ : ((3*(a-α+bn+J) : ℕ):ℤ) = L d 3-(2*(d : ℤ)+1)*(α : ℤ) := by
      push_cast [Nat.cast_sub ha,show (bn : ℤ) = β from eqZ]
      linear_combination he + 3*ea'
    apply Int.ofNat_inj.mp
    rw [hsumZ]
    rcases show α=0 ∨ α=1 by omega with h|h
    · have hn' : n=d+2 := by dsimp [n]; omega
      rw [hn',h,← Nat.choose_symm_add]
      simp [L,capacity]
    · have hn' : n=d := by dsimp [n]; omega
      rw [hn',h]
      have hd₀ := UniformMixed.height_two_capacity d
      have hD := UniformMixed.choose_two_scaled d
      norm_num
      nlinarith only [hd₀,hD]
  have hload : 3*u+4*v+17 ≤ n+n := by
    have hh := C.marked_bound
    dsimp [QuarticCounts.marked] at hh
    dsimp [u,v]
    omega
  obtain ⟨allocation,hpack⟩ := packing_of_load (u := u) (v := v) (by omega : 5000 ≤ n) C.two_bound hload
  have hgood : (blocks u v).all (fun x => x.block.groupedSquareSupported) = true := by
    by_cases hu : u = 0 <;> by_cases hv : v = 0 <;>
      simp [blocks,hu,hv,LocalBlock.groupedSquareSupported]
  have htL : Terminal.check leaf (.groupedSquare allocation) = true := by
    have hs : 3*(a-α+bn+(3*u+4*v)) = Nat.fast_choose n 2 := by
      rw [← Nat.choose_eq_fast_choose]
      exact hsum
    simp [Terminal.check,hpL,hvL,leaf,blocks_plane_count,hgood,ha₁,hs,hpack,show d+2-2*α=n from rfl]
  exact ⟨⟨⟨α,bn,0⟩,leaf,_,allocation,hcheck,rfl,rfl,htL⟩⟩

end
end BDD.GeneralDegree.QuarticUniform
