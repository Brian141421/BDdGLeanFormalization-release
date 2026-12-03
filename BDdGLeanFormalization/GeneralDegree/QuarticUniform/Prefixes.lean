module

public import BDdGLeanFormalization.GeneralDegree.QuarticUniform.Checks
import Mathlib.Tactic

/-! # Strict rectangular prefixes for the three quartic splits -/

namespace BDD.GeneralDegree.QuarticUniform

open SmallBlocks UniformRoot
open UniformMixed (R)

@[expose] public section

theorem prefix_five {n p a b c d e x y z w t : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (hw : 1 ≤ w) (ht : 1 ≤ t)
    (h₁ : (a : ℚ)*x+p*((x : ℚ)-1)<n)
    (h₂ : (a : ℚ)*x+b*y+p*((y : ℚ)-1)<n)
    (h₃ : (a : ℚ)*x+b*y+c*z+p*((z : ℚ)-1)<n)
    (h₄ : (a : ℚ)*x+b*y+c*z+d*w+p*((w : ℚ)-1)<n)
    (h₅ : (a : ℚ)*x+b*y+c*z+d*w+e*t+p*((t : ℚ)-1)<n) :
    prefixMargins n p 0 [(a,x),(b,y),(c,z),(d,w),(e,t)] = true := by
  have hc (v : ℕ) (hv : 1 ≤ v) : ((v-1 : ℕ) : ℚ) = (v : ℚ)-1 := by
    simpa using (Nat.cast_sub (R := ℚ) hv)
  rw [← hc x hx] at h₁
  rw [← hc y hy] at h₂
  rw [← hc z hz] at h₃
  rw [← hc w hw] at h₄
  rw [← hc t ht] at h₅
  simp only [prefixMargins,zero_add,Bool.and_eq_true,decide_eq_true_eq,and_true]
  exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂, by exact_mod_cast h₃,
    by exact_mod_cast h₄, by exact_mod_cast h₅⟩

theorem left_enhanced_rect {h a b α β u v : ℕ} {e : ℤ} (hh : 9 ≤ h)
    (hbudget : ((HyperplaneBudgets.rightBudget 4 h a b α β+u*8+v*6 : ℕ) : ℤ) = R 4 h+e)
    (hfirst : ((a-α : ℕ):ℚ)*(tangentSize 3 h : ℚ)+(tangentSize 3 h : ℚ)*((tangentSize 3 h : ℚ)-1) <
      capacity 3 h)
    (hmiddle : (e : ℚ)+(tangentSize 3 h : ℚ)*h < (β : ℚ)+4*(α : ℚ))
    (hlast : (e : ℚ)+3*(tangentSize 3 h : ℚ) < (β : ℚ)) :
    (routedRight ⟨4,h,a,b,blocks u v,.enhanced,false,e⟩ ⟨α,β,0⟩ u v
      (fun j => enhancedProjection j h)).rect = true := by
  let t := tangentSize 3 h
  have ht : h+1 < t := by dsimp [t,tangentSize]; omega
  have hn : ( (a-α : ℕ) : ℚ)*t+(α : ℚ)*4+((b-β : ℕ):ℚ)*((h : ℚ)+1)+u*8+v*6 =
      (capacity 3 h : ℚ)+(e : ℚ)-β := by
    have he : (((HyperplaneBudgets.rightBudget 4 h a b α β+u*8+v*6 : ℕ) : ℚ)) =
        (capacity 3 h : ℚ)+(e : ℚ) := by exact_mod_cast hbudget
    unfold HyperplaneBudgets.rightBudget at he
    push_cast at he
    have htq : (t : ℚ) = 3*(h : ℚ)+1 := by simp [t,tangentSize]
    rw [htq]
    linarith only [he]
  have hU : 0 ≤ (u : ℚ)*8 := by positivity
  have hV : 0 ≤ (v : ℚ)*6 := by positivity
  have h7 : (7:ℚ) ≤ h := by exact_mod_cast (show 7 ≤ h by omega)
  have h5 : (5:ℚ) ≤ h := by exact_mod_cast (show 5 ≤ h by omega)
  have h8 := mul_le_mul_of_nonneg_left (show (8:ℚ)-1 ≤ (h : ℚ) by linarith only [h7])
    (show 0 ≤ (t : ℚ) by positivity)
  have h6 := mul_le_mul_of_nonneg_left (show (6:ℚ)-1 ≤ (h : ℚ) by linarith only [h5])
    (show 0 ≤ (t : ℚ) by positivity)
  refine split_rect (P := fun j => enhancedProjection j h) (p := t)
    (pieces := [(a-α,t),(b-β,h+1),(u,8),(v,6),(α,4)])
    (by decide) (show 0 < 8 by decide) (show 0 < 6 by decide) hbudget ?_ ?_ ?_ ?_
  · exact (List.perm_middle (l₁ := [(b-β,h+1),(u,8),(v,6)]) (l₂ := [])).symm.cons _
  · simp [List.pairwise_cons]; omega
  · simp; omega
  · apply prefix_five (by omega) (by omega) (by decide) (by decide) (by decide)
    · exact hfirst
    · push_cast
      linarith only [hn,hmiddle,hU,hV]
    · push_cast
      linarith only [hn,hmiddle,hV,h8]
    · push_cast
      linarith only [hn,hmiddle,h6]
    · push_cast
      linarith only [hn,hlast]

theorem left_cone_rect {h a b α β u v : ℕ} (hh : 9 ≤ h)
    (hbudget : ((HyperplaneBudgets.rightBudget 4 h a b α β+u*(3*(h+1))+v*(4*(h+1)) : ℕ) : ℤ) = R 4 h)
    (hearly : ( (a-α : ℕ) : ℚ)*(tangentSize 3 h : ℚ)+(u : ℚ)*(3*((h : ℚ)+1))+
      (v : ℚ)*(4*((h : ℚ)+1))+(4*((h : ℚ)+1))^2 < capacity 3 h)
    (hmiddle : 4*((h : ℚ)+1)*h < (β : ℚ)+4*(α : ℚ))
    (hlast : 3*(4*((h : ℚ)+1)) < (β : ℚ)) :
    (routedRight ⟨4,h,a,b,blocks u v,.cone,false,0⟩ ⟨α,β,0⟩ u v
      (fun j => coneProjection j h)).rect = true := by
  let t := tangentSize 3 h
  let w := 3*(h+1)
  let p := 4*(h+1)
  have ht : h+1 < t := by dsimp [t,tangentSize]; omega
  have hw : t < w := by dsimp [t,tangentSize,w]; omega
  have hp : w < p := by dsimp [w,p]; omega
  have hpc : (p : ℚ) = 4*((h : ℚ)+1) := by dsimp [p]; push_cast; rfl
  have hwc : (w : ℚ) = 3*((h : ℚ)+1) := by dsimp [w]; push_cast; rfl
  have hn : (((a-α : ℕ) : ℚ)*t+(α : ℚ)*4+((b-β : ℕ):ℚ)*((h : ℚ)+1)+u*w+v*p) =
      (capacity 3 h : ℚ)-β := by
    have he : ((HyperplaneBudgets.rightBudget 4 h a b α β+u*w+v*p : ℕ) : ℚ) =
        (capacity 3 h : ℚ) := by exact_mod_cast hbudget
    unfold HyperplaneBudgets.rightBudget at he
    push_cast at he
    have htq : (t : ℚ) = 3*(h : ℚ)+1 := by simp [t,tangentSize]
    rw [htq]
    linarith only [he]
  rw [← hpc, ← hwc] at hearly
  rw [← hpc] at hmiddle hlast
  have hu : 0 ≤ (u : ℚ)*w := by positivity
  have ht' : 0 ≤ ((a-α : ℕ):ℚ)*t := by positivity
  have hcmp {z : ℕ} (hz : z ≤ p) : (p : ℚ)*((z : ℚ)-1) ≤ (p : ℚ)^2 := by
    have he : (z : ℚ) ≤ p := by exact_mod_cast hz
    have h := mul_le_mul_of_nonneg_left (show (z : ℚ)-1 ≤ p by linarith) (show 0 ≤ (p : ℚ) by positivity)
    simpa only [pow_two] using h
  refine split_rect (P := fun j => coneProjection j h) (p := p)
    (pieces := [(v,p),(u,w),(a-α,t),(b-β,h+1),(α,4)])
    (by decide) (show 0 < w by omega) (show 0 < p by omega) (by rw [add_zero]; exact hbudget) ?_ ?_ ?_ ?_
  · exact (List.perm_middle (l₁ := [_,_,_,_]) (l₂ := [])).trans
      ((List.perm_middle (l₁ := [_,_,_]) (l₂ := [])).cons _ |>.trans
        (((List.Perm.swap _ _ []).cons _).cons _ |>.cons _))
  · simp [List.pairwise_cons]; omega
  · simp; omega
  · apply prefix_five (by omega) (by omega) (by omega) (by omega) (by decide)
    · linarith only [hearly,hcmp (z := p) le_rfl,hu,ht']
    · linarith only [hearly,hcmp hp.le,ht']
    · linarith only [hearly,hcmp (hw.trans hp).le]
    · push_cast
      linarith only [hn,hmiddle]
    · push_cast
      linarith only [hn,hlast]

end
end BDD.GeneralDegree.QuarticUniform
