module

public import BDdGLeanFormalization.GeneralDegree.DegreeFive.TailRounding
import Mathlib.Tactic

/-! # Strict prefixes in the four analytic checker transitions -/

namespace BDD.GeneralDegree.DegreeFive
open UniformRoot UnitTransfer
open UniformMixed (N)

@[expose] public section

theorem leftEnhanced_prefix {h a b m : ℕ} {e : ℤ}
    (S : ProjectedSplit 5 h a b m (fiveEnhanced h) e) (hh : 198 ≤ h)
    (hbgt : (unitNominal 5 h a b m .enhanced : ℤ) = N 5 h+e)
    (h₁ : ((a-S.alpha : ℕ) : ℚ)*tangentSize 4 h+(tangentSize 4 h : ℚ)*(tangentSize 4 h-1 : ℚ) <
      capacity 4 h)
    (h₂ : (e : ℚ)+(tangentSize 4 h : ℚ)*h < S.beta+5*(S.alpha : ℚ))
    (h₃ : (e : ℚ)+4*(tangentSize 4 h : ℚ) < S.beta) :
    (InternalStep.mk S.alpha S.beta 0).check (unitState 5 h a b m .enhanced false e) =
      some (projectedChild 5 h a m S.alpha S.beta (fiveEnhanced h) false 0,
        projectedRight 5 h a b m S.alpha S.beta (fiveEnhanced h) e) := by
  let v := a-S.alpha
  let w := b-S.beta
  let t := tangentSize 4 h
  have hnom := S.nonradial
  change (v : ℚ)*t+S.alpha*5+(w : ℚ)*(h+1)+m*4 = capacity 4 h+(e : ℚ)-S.beta at hnom
  have ht : h+1 < t := by dsimp [t,tangentSize]; omega
  have hb : (5:ℕ)<h+1 := by omega
  have hm : 0 ≤ (m : ℚ)*4 := by positivity
  have hpos : 0 ≤ (t : ℚ) := by positivity
  have h4 : (t : ℚ)*3 ≤ 4*(t : ℚ) := by linarith only [hpos]
  have hp₂ : (v : ℚ)*t+w*((h+1 : ℕ):ℚ)+t*(((h+1:ℕ):ℚ)-1) < capacity 4 h := by
    push_cast
    linarith only [h₂,hnom,hm]
  have hp₃ : (v : ℚ)*t+w*((h+1 : ℕ):ℚ)+(S.alpha : ℚ)*5+t*((5:ℚ)-1) < capacity 4 h := by
    push_cast
    linarith only [h₃,hnom,hm]
  have hp₄ : (v : ℚ)*t+w*((h+1 : ℕ):ℚ)+(S.alpha : ℚ)*5+m*4+t*((4:ℚ)-1) < capacity 4 h := by
    push_cast
    linarith only [h₃,hnom,h4]
  have ht0 : 1 ≤ t := Nat.succ_pos _
  refine S.checked (pieces := [(v,t),(w,h+1),(S.alpha,5),(m,4)]) (u := t) (by decide) (by omega) (enhancedFacts (by omega)) (show 0 < (4:ℕ) by decide) hbgt
    ((List.Perm.swap _ _ [_]).cons _) (strict_order4 ht hb (by decide)) (sizes4 ht hb (by decide)) ?_
  exact prefix_four ht0 (by omega) (by decide) (by decide) h₁ hp₂ hp₃ hp₄

theorem leftCone_prefix {h a b m : ℕ}
    (S : ProjectedSplit 5 h a b m (removalProjection 5 h .cone) 0) (hh : 198 ≤ h)
    (hbgt : (unitNominal 5 h a b m .cone : ℤ) = N 5 h+0)
    (h₁ : ((a-S.alpha : ℕ) : ℚ)*tangentSize 4 h+
      (m : ℚ)*(removalProjection 5 h .cone).right+
      (tangentSize 4 h : ℚ)*(tangentSize 4 h-1 : ℚ) < capacity 4 h)
    (h₂ : (tangentSize 4 h : ℚ)*h < S.beta+5*(S.alpha : ℚ))
    (h₃ : 4*(tangentSize 4 h : ℚ) < S.beta) :
    (InternalStep.mk S.alpha S.beta 0).check (unitState 5 h a b m .cone false 0) =
      some (projectedChild 5 h a m S.alpha S.beta (removalProjection 5 h .cone) false 0,
        projectedRight 5 h a b m S.alpha S.beta (removalProjection 5 h .cone) 0) := by
  let v := a-S.alpha
  let w := b-S.beta
  let t := tangentSize 4 h
  let p := (removalProjection 5 h .cone).right
  have hnom := S.nonradial
  change (v : ℚ)*t+S.alpha*5+(w : ℚ)*(h+1)+m*p = capacity 4 h+((0:ℤ):ℚ)-S.beta at hnom
  norm_num at hnom
  have ht : p < t := by dsimp [p,t,tangentSize,removalProjection]; omega
  have hp : h+1 < p := by dsimp [p,removalProjection]; omega
  have hb : 5 < h+1 := by omega
  have hp0 : 0 ≤ (m : ℚ)*p := by positivity
  have ht' : (p : ℚ) < t := by exact_mod_cast ht
  have cmp := mul_le_mul_of_nonneg_left (sub_le_sub_right ht'.le 1) (show 0 ≤ (t : ℚ) by positivity)
  have hp₁ : (v : ℚ)*t+t*((t : ℚ)-1) < capacity 4 h := by linarith only [h₁,hp0]
  have hp₂ : (v : ℚ)*t+m*p+t*((p : ℚ)-1) < capacity 4 h := by linarith only [h₁,cmp]
  have hp₃ : (v : ℚ)*t+m*p+w*((h+1 : ℕ):ℚ)+t*(((h+1:ℕ):ℚ)-1) < capacity 4 h := by
    push_cast
    linarith only [h₂,hnom]
  have hp₄ : (v : ℚ)*t+m*p+w*((h+1 : ℕ):ℚ)+(S.alpha : ℚ)*5+t*((5:ℚ)-1) < capacity 4 h := by
    push_cast
    linarith only [h₃,hnom]
  have ht0 : 1 ≤ t := Nat.succ_pos _
  refine S.checked (pieces := [(v,t),(m,p),(w,h+1),(S.alpha,5)]) (u := t) (by decide) (by omega) (fiveConeFacts (by omega)) (show 0 < p by omega) hbgt
    (move_last_second _ _ _ _) (strict_order4 ht hp hb) (sizes4 ht hp hb) ?_
  exact prefix_four ht0 (by omega) (by omega) (by decide) hp₁ hp₂ hp₃ hp₄

theorem right_prefix {q h a b m : ℕ} {P : Projection} {tag : GroupTag}
    (S : ProjectedSplit q h a b m P 0) (hq : 6 ≤ q) (hh : 3 ≤ h)
    (F : ProjectionFacts q h tag true P)
    (hbgt : (unitNominal q h a b m tag : ℤ) = N q h+0)
    (hu : let t := tangentSize (q-1) h
      q < t ∧ h+1 < min P.right q ∧ (t < P.right ∨ P.right < q))
    {u : ℕ} (hu₁ : u = max (tangentSize (q-1) h) P.right)
    (hearly : ((a-S.alpha : ℕ) : ℚ)*tangentSize (q-1) h+
      (S.alpha : ℚ)*q+(m : ℚ)*P.right+u*((u : ℚ)-1) < (capacity (q-1) h : ℚ))
    (hlast : (u : ℚ)*h < S.beta) :
    (InternalStep.mk S.alpha S.beta 0).check (unitState q h a b m tag true 0) =
      some (projectedChild q h a m S.alpha S.beta P true 0,
        projectedRight q h a b m S.alpha S.beta P 0) := by
  let t := tangentSize (q-1) h
  let p := P.right
  let v := a-S.alpha
  let w := b-S.beta
  let R : ℚ := capacity (q-1) h
  have hqT : q < t := hu.1
  have hhp : h+1 < p := (lt_min_iff.mp hu.2.1).1
  have hhq : h+1 < q := (lt_min_iff.mp hu.2.1).2
  have hup : p ≤ u := by rw [hu₁]; exact le_max_right _ _
  have hut : t ≤ u := by rw [hu₁]; exact le_max_left _ _
  have hnom := S.nonradial
  change (v : ℚ)*t+(S.alpha : ℚ)*q+(w : ℚ)*(h+1)+(m : ℚ)*p=R+((0:ℤ):ℚ)-S.beta at hnom
  change (v : ℚ)*t+S.alpha*q+m*p+u*((u : ℚ)-1) < R at hearly
  have hAll : (v : ℚ)*t+S.alpha*q+m*p+w*((h+1 : ℕ):ℚ)+(u : ℚ)*(((h+1 : ℕ):ℚ)-1) < R := by
    norm_num at hnom
    push_cast
    linarith only [hnom,hlast]
  have hcor (z : ℕ) (hz : z ≤ u) : (u : ℚ)*((z : ℚ)-1) ≤ u*((u : ℚ)-1) := by
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (by exact_mod_cast hz) _) (by positivity)
  have ht0 : 0 ≤ (v : ℚ)*t := by positivity
  have hp0 : 0 ≤ (m : ℚ)*p := by positivity
  have hq0 : 0 ≤ (S.alpha : ℚ)*q := by positivity
  rcases hu.2.2 with hpbig | hpsmall
  · have h1 : (m : ℚ)*p+u*((p : ℚ)-1) < R := by linarith only [hearly,hcor p hup,ht0,hq0]
    have h2 : (m : ℚ)*p+v*t+u*((t : ℚ)-1) < R := by linarith only [hearly,hcor t hut,hq0]
    have h3 : (m : ℚ)*p+v*t+S.alpha*q+u*((q : ℚ)-1) < R := by
      linarith only [hearly,hcor q (hqT.le.trans hut)]
    refine S.checked (by omega) hh F (show 0 < p by omega) hbgt (move_last_first _ _ _ _)
      (strict_order4 hpbig hqT hhq) (fun z hz => (sizes4 hpbig hqT hhq z hz).trans hup) ?_
    exact prefix_four (by omega) (by omega) (by omega) (by omega) h1 h2 h3 (by linarith only [hAll])
  · have h1 : (v : ℚ)*t+u*((t : ℚ)-1) < R := by linarith only [hearly,hcor t hut,hp0,hq0]
    have h2 : (v : ℚ)*t+S.alpha*q+u*((q : ℚ)-1) < R := by
      linarith only [hearly,hcor q (hqT.le.trans hut),hp0]
    have h3 : (v : ℚ)*t+S.alpha*q+m*p+u*((p : ℚ)-1) < R := by linarith only [hearly,hcor p hup]
    refine S.checked (by omega) hh F (show 0 < p by omega) hbgt (move_last_third _ _ _ _)
      (strict_order4 hqT hpsmall hhp) (fun z hz => (sizes4 hqT hpsmall hhp z hz).trans hut) ?_
    exact prefix_four (by omega) (by omega) (by omega) (by omega) h1 h2 h3 hAll

end
end BDD.GeneralDegree.DegreeFive
