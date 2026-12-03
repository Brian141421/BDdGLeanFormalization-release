module

public import BDdGLeanFormalization.GeneralDegree.UniformRootCoarse
import Mathlib.Tactic

/-! # Initial reserves from the signed root count intervals -/

namespace BDD.GeneralDegree.UniformRoot

open UnitTransfer
open UniformMixed (L R capacities)

@[expose] public section

set_option maxHeartbeats 600000 in
private theorem initial_reserves {q h : ℕ} (hq : 6 ≤ q) (hh : 5 ≤ h) (hg : G1 q h)
    (C A B M : ℚ)
    (hC : C*((h : ℚ)+1) = (q : ℚ)*capacity q h)
    (hm : M ≤ (q : ℚ)*(h+1)+1)
    (ha : (capacity q h : ℚ)/((q : ℚ)*(h+1)+1)-4-3*M ≤ A)
    (hb : C/((q : ℚ)*(h+1)+1)-4-3*M ≤ B) :
    (capacity q h : ℚ) ≤ 2*(tangentSize q h : ℚ)*A ∧
      (capacity q h : ℚ) ≤ 2*B*((h : ℚ)+1)^2 := by
  let Q : ℚ := q
  let H : ℚ := h
  let t := Q*H+1
  let D := Q*(H+1)+1
  let S := Q+H
  let N : ℚ := capacity q h
  have hq' : 6 ≤ Q := by change (6:ℚ) ≤ q; exact_mod_cast hq
  have hh' : 5 ≤ H := by change (5:ℚ) ≤ h; exact_mod_cast hh
  have hQ : 0 < Q := by linarith
  have hH : 0 < H := by linarith
  have hH1 : 0 < H+1 := by linarith
  have ht : 0 < t := by dsimp [t]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hS : 0 < S := add_pos hQ hH
  have hp : 30 ≤ Q*H := by
    have hp := mul_le_mul hq' hh' (by norm_num) hQ.le
    norm_num at hp
    exact hp
  have ht31 : 31 ≤ t := by dsimp [t]; linarith
  have hD4 : 4 ≤ D := by
    dsimp [D]
    nlinarith only [hp,hq']
  have hDt : 3*D ≤ 4*t := by
    dsimp [D,t]
    nlinarith only [mul_nonneg hQ.le (show 0 ≤ H-3 by linarith)]
  have ht' : (tangentSize q h : ℚ) = t := by simp [tangentSize,t,Q,H]
  have hG : 2*S*(H+1)*(9*t^2+21*t) < N := by
    rw [← ht']
    dsimp [S,Q,H,N]
    exact_mod_cast hg
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have h20t : 20*t^2 < N := by
    have hs : 11 ≤ S := by dsimp [S]; linarith
    have h₁ := mul_le_mul (show 22 ≤ 2*S by linarith) (show 6 ≤ H+1 by linarith)
      (by norm_num) (show 0 ≤ 2*S by positivity)
    have h₂ := mul_le_mul_of_nonneg_right (show 20 ≤ 2*S*(H+1)*9 by nlinarith only [h₁])
      (sq_nonneg t)
    nlinarith only [hG,h₂,mul_nonneg (show 0 ≤ 2*S*(H+1) by positivity) (show 0 ≤ 21*t by positivity)]
  have h20H : 20*t*(H+1)^2 < N := by
    have hs : H+1 ≤ S := by dsimp [S]; linarith
    have h₂ : 20*(H+1) ≤ 18*S*t := by
      have hv := mul_le_mul (show 20 ≤ 18*t by linarith) hs hH1.le (by positivity)
      nlinarith only [hv]
    have h₃ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ t*(H+1) by positivity)
    nlinarith only [hG,h₃,mul_nonneg (show 0 ≤ 2*S*(H+1) by positivity) (show 0 ≤ 21*t by positivity)]
  change N/D-4-3*M ≤ A at ha
  change C/D-4-3*M ≤ B at hb
  change M ≤ D at hm
  change C*(H+1) = Q*N at hC
  have hA : 3*N/(4*t) ≤ N/D := by
    apply (div_le_div_iff₀ (by positivity : 0 < 4*t) hD).2
    nlinarith only [mul_le_mul_of_nonneg_right hDt hN]
  have hB : 3*N/(4*(H+1)^2) ≤ C/D := by
    apply (div_le_div_iff₀ (by positivity : 0 < 4*(H+1)^2) hD).2
    have h : 3*D ≤ 4*(D-1) := by linarith
    have h' := mul_le_mul_of_nonneg_right h hN
    have he : C*(H+1)^2 = (D-1)*N := by
      dsimp [D]
      linear_combination (H+1)*hC
    nlinarith only [h',he]
  have hM : 4+3*M ≤ 5*t := by linarith only [hm,hDt,ht31]
  have hAl : 3*N/(4*t)-5*t ≤ A := by linarith only [hA,hM,ha]
  have hBl : 3*N/(4*(H+1)^2)-5*t ≤ B := by linarith only [hB,hM,hb]
  rw [ht']
  constructor
  · have h₁ := mul_le_mul_of_nonneg_right hAl (show 0 ≤ 4*t by positivity)
    have he : (3*N/(4*t))*(4*t) = 3*N := div_mul_cancel₀ _ (by positivity)
    nlinarith only [h₁,he,h20t]
  · have h₁ := mul_le_mul_of_nonneg_right hBl (show 0 ≤ 4*(H+1)^2 by positivity)
    have he : (3*N/(4*(H+1)^2))*(4*(H+1)^2) = 3*N := div_mul_cancel₀ _ (by positivity)
    nlinarith only [h₁,he,h20H]

structure CoarseRootCounts (k d r : ℕ) where
  counts : RootCounts k d r
  left : CoarseInput k (d-1) counts.inside (counts.outside-3*counts.units)
    counts.units .enhanced (rootOffset k d r)
  right : CoarseInput d (k-1) (counts.outside-3*counts.units) counts.inside
    counts.units .tangent 0
  rightTangent : capacity d (k-1) ≤ 2*tangentSize d (k-1)*(counts.outside-3*counts.units)
  rightBlocks : counts.units ≤ 2*tangentSize d (k-1)

set_option maxHeartbeats 1000000 in
theorem coarse_root_counts {k d r : ℕ} (hk : 8 ≤ k) (hkd : k ≤ d) (hd : 260 ≤ d)
    (hr : (RootKey.mk k d r).critical) : Nonempty (CoarseRootCounts k d r) := by
  let D := tangentSize k d
  let a : ℚ := (rootInside k d r : ℤ)
  let b : ℚ := (r : ℚ)-a
  let m : ℚ := (rootUnits k d r : ℤ)
  let l := capacity k (d-1)
  let v := capacity (k-1) d
  have hkq : (8:ℚ) ≤ k := by exact_mod_cast hk
  have hdq : (260:ℚ) ≤ d := by exact_mod_cast hd
  have hK : ((k-1 : ℕ) : ℚ) = (k : ℚ)-1 := by simp [Nat.cast_sub (show 1 ≤ k by omega)]
  have hD : ((d-1 : ℕ) : ℚ) = (d : ℚ)-1 := by simp [Nat.cast_sub (show 1 ≤ d by omega)]
  have hm : 0 ≤ m ∧ m < ((k : ℚ)-1)*(d-1) := by
    dsimp [m]
    exact_mod_cast rootUnits_bounds (q := k) (h := d) (r := r) (by omega) (by omega)
  have hDm : m ≤ (D : ℚ) := by
    have he : (D : ℚ) = (k : ℚ)*d+1 := by simp [D,tangentSize]
    nlinarith only [hm.2,he,hkq,hdq]
  have hs : (v : ℚ)*d = (k : ℚ)*l := by
    dsimp [l,v]
    have he := (capacities (q := k) (h := d) (by omega) (by omega)).2.1
    rw [mul_comm (capacity (k-1) d : ℚ)]
    exact_mod_cast he.symm
  have ht : (l : ℚ)*k = (d : ℚ)*v := by linear_combination -hs
  obtain ⟨g₁,g₂,_⟩ := root_coarse_sizes hk hkd hd
  have hI := root_intervals (by omega) hkd hr
  change (l : ℚ)/D-4 ≤ a ∧ a ≤ (l : ℚ)/D+4 ∧ (v : ℚ)/D-4 ≤ b ∧
    b ≤ (v : ℚ)/D+4 ∧ _ at hI
  have hl := initial_reserves (q := k) (h := d-1) (by omega) (by omega) g₁.1 v a (b-3*m) m
    (by rw [hD,sub_add_cancel]; exact hs)
    (by rw [hD]; simpa [D,tangentSize] using hDm)
    (by rw [hD]; have h : (l : ℚ)/D-4-3*m ≤ a := by linarith only [hI.1,hm.1]
        simpa [D,tangentSize] using h)
    (by rw [hD]; have h : (v : ℚ)/D-4-3*m ≤ b-3*m := by linarith only [hI.2.2.1]
        simpa [D,tangentSize] using h)
  have hswap : capacity d (k-1) = v := capacity_swap _ _
  have hv := initial_reserves (q := d) (h := k-1) (by omega) (by omega) g₂.1 l (b-3*m) a m
    (by rw [hK,hswap,sub_add_cancel]; exact ht)
    (by rw [hK]; simpa [D,tangentSize,mul_comm] using hDm)
    (by rw [hK,hswap]; have h : (v : ℚ)/D-4-3*m ≤ b-3*m := by linarith only [hI.2.2.1]
        simpa [D,tangentSize,mul_comm] using h)
    (by rw [hK]; have h : (l : ℚ)/D-4-3*m ≤ a := by linarith only [hI.1,hm.1]
        simpa [D,tangentSize,mul_comm] using h)
  have hpos (n : ℕ) (hx : 0 < n) (X : ℚ) (h : (n : ℚ) ≤ X) : 0 ≤ X := by
    have hp : (0:ℚ) < n := by exact_mod_cast hx
    linarith only [h,hp]
  have hap : 0 ≤ a := by
    have hh := hpos l (Nat.zero_lt_of_lt g₁.1) _ hl.1
    exact nonneg_of_mul_nonneg_right hh (by simp [tangentSize]; positivity : (0:ℚ) < 2*tangentSize k (d-1))
  have hbp : 0 ≤ b-3*m := by
    have hh := hpos _ (Nat.zero_lt_of_lt g₂.1) _ hv.1
    exact nonneg_of_mul_nonneg_right hh (by simp [tangentSize]; positivity : (0:ℚ) < 2*tangentSize d (k-1))
  have haz : 0 ≤ rootInside k d r := by dsimp [a] at hap; exact_mod_cast hap
  have hbz : 3*rootUnits k d r ≤ (r : ℤ)-rootInside k d r := by
    have he : 3*m ≤ b := by linarith only [hbp]
    dsimp [m,b,a] at he
    exact_mod_cast he
  obtain ⟨F⟩ := rootCounts_of_available (by omega) hkd hr haz hbz
  have hFa : (F.inside : ℚ) = a := by dsimp [a]; exact_mod_cast F.inside_eq
  have hFm : (F.units : ℚ) = m := by dsimp [m]; exact_mod_cast F.units_eq
  have hFb : (F.outside : ℚ) = b := by dsimp [b,a]; exact_mod_cast F.outside_eq
  have hFb' : ((F.outside-3*F.units : ℕ) : ℚ) = b-3*m := by
    rw [Nat.cast_sub F.enough]
    push_cast
    rw [hFb,hFm]
  rw [← hFa, ← hFb'] at hl
  rw [← hFa, ← hFb'] at hv
  have hlT : l ≤ 2*tangentSize k (d-1)*F.inside := by dsimp [l]; exact_mod_cast hl.1
  have hlB : l ≤ 2*(F.outside-3*F.units)*(d-1+1)^2 := by exact_mod_cast hl.2
  have hrT : capacity d (k-1) ≤ 2*tangentSize d (k-1)*(F.outside-3*F.units) := by exact_mod_cast hv.1
  have hrB : capacity d (k-1) ≤ 2*F.inside*(k-1+1)^2 := by exact_mod_cast hv.2
  have hbound (q h : ℕ) (hq : 1 ≤ q) (hh : 1 ≤ h) :
      tangentSize q (h+1) ≤ 2*tangentSize q h := by
    have he := Nat.mul_le_mul_left q hh
    unfold tangentSize
    rw [Nat.mul_succ]
    omega
  have hleftD : D ≤ 2*tangentSize k (d-1) := by
    have he := hbound k (d-1) (by omega) (by omega)
    rwa [show d-1+1=d by omega] at he
  have hrightD : D ≤ 2*tangentSize d (k-1) := by
    have he := hbound d (k-1) (by omega) (by omega)
    rw [show k-1+1=k by omega,tangentSize,Nat.mul_comm d k] at he
    exact he
  have hmD : F.units ≤ D := by rw [← hFm] at hDm; exact_mod_cast hDm
  have hE : |rootOffset k d r| ≤ (D : ℤ) := by
    have he := critical_offset hr
    exact abs_le.mpr ⟨he.1.le,he.2.le⟩
  have hleftE : |rootOffset k d r| ≤ 4*(tangentSize k (d-1) : ℤ) := by
    have he : (D : ℤ) ≤ 2*(tangentSize k (d-1) : ℤ) := by exact_mod_cast hleftD
    omega
  have FF := rootFacts (key := ⟨k,d,r⟩)
    (step := ⟨false,F.inside,F.outside,unitBlocks F.units,rootOffset k d r,0⟩) (show 5 ≤ k by omega) (show 5 ≤ d by omega) rfl F.checked
  refine ⟨⟨F,⟨FF.left_balance,?_,hlB,by omega,hleftE⟩,⟨?_,?_,hrB,by omega,by simp⟩,
    hrT,hmD.trans hrightD⟩⟩
  · exact hlT.trans (Nat.mul_le_mul_right _ (by omega))
  · simpa only [RootStep.orientedDegree,RootStep.orientedHeight,Bool.false_eq_true,ite_false,add_zero]
      using FF.right_balance
  · exact hrT.trans (Nat.mul_le_mul_right _ (by omega))

end
end BDD.GeneralDegree.UniformRoot
