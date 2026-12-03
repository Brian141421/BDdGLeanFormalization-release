module

public import BDdGLeanFormalization.GeneralDegree.DegreeFive.ProjectedArithmetic
public import BDdGLeanFormalization.GeneralDegree.DegreeFive.TailMargins
public import BDdGLeanFormalization.GeneralDegree.UniformRootSharpRemovals
import Mathlib.Tactic

/-! # Interval consequences for one rounded split with explicit block projection -/

namespace BDD.GeneralDegree.DegreeFive

open UniformRoot UnitTransfer
open UniformMixed (N L R)

@[expose] public section

structure ProjectedSplit (q h a b m : ℕ) (P : Projection) (e : ℤ) where
  alpha : ℕ
  beta : ℕ
  alpha_le : alpha ≤ a
  beta_le : beta ≤ b
  budgets : ProjectedBudgets q h a b m alpha beta P e

set_option maxHeartbeats 1200000 in
theorem split_in_intervals {q h a b m l : ℕ} {P : Projection} {tag : GroupTag}
    {dual : Bool} {e : ℤ} (hq : 5 ≤ q) (hh : 3 ≤ h)
    (F : ProjectionFacts q h tag dual P) (hleft : P.left = l*h)
    (hbgt : (unitNominal q h a b m tag : ℤ) = N q h+e) (I : CountIntervals)
    (lo hi : ℚ)
    (hAl : I.al ≤ (a : ℚ)) (hAu : (a : ℚ) ≤ I.au) (hBl : I.bl ≤ (b : ℚ))
    (hlo : lo ≤ ((m : ℚ)*P.nominal-(e : ℚ))/((q : ℚ)+h)-(m : ℚ)*l)
    (hhi : ((m : ℚ)*P.nominal-(e : ℚ))/((q : ℚ)+h)-(m : ℚ)*l ≤ hi)
    (ha : 0 < I.al*q/((q : ℚ)+h)-h)
    (hb0 : 0 < tailBetaLower q h I lo)
    (hb1 : 0 < I.bl*((q : ℚ)-1)/((q : ℚ)+h)-hi) :
    ∃ S : ProjectedSplit q h a b m P e,
      (tailNext q h I lo).al ≤ (S.alpha : ℚ) ∧ (S.alpha : ℚ) ≤ (tailNext q h I lo).au ∧
      (tailNext q h I lo).bl ≤ ((a-S.alpha+S.beta : ℕ) : ℚ) ∧
      tailBetaLower q h I lo ≤ (S.beta : ℚ) ∧
      ((a-S.alpha : ℕ) : ℚ) ≤ (q : ℚ)*I.au/((q : ℚ)+h) := by
  obtain ⟨α,β,hr⟩ := projected_round_of_balance hq hh hleft F.nominal hbgt
  let Q : ℚ := q
  let H : ℚ := h
  let s := Q+H
  let g := (Q-1)*(H-1)
  let z := (α : ℚ)-(a : ℚ)*H/s
  have hQ : 5 ≤ Q := by change (5:ℚ) ≤ q; exact_mod_cast hq
  have hH : 3 ≤ H := by change (3:ℚ) ≤ h; exact_mod_cast hh
  have hpQ : 0 < Q := by linarith
  have hpH : 0 < H := by linarith
  have hs : 0 < s := add_pos hpQ hpH
  have hg : 0 ≤ g := mul_nonneg (by linarith) (by linarith)
  have hz0 : 0 ≤ z := hr.lower
  have hz1 : z < H := hr.upper
  have hzL := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hAl hpH.le) hs.le
  have hzU := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hAu hpH.le) hs.le
  have hAQl := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hAl hpQ.le) hs.le
  have hAQu := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hAu hpQ.le) hs.le
  have hB1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hBl (by linarith : (0:ℚ) ≤ H+1)) hs.le
  have hB2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hBl (by linarith : (0:ℚ) ≤ Q-1)) hs.le
  have hg0 : 0 ≤ g/H*z := mul_nonneg (div_nonneg hg hpH.le) hz0
  have hg1 : g/H*z ≤ g := by
    have h := mul_le_mul_of_nonneg_left hz1.le (div_nonneg hg hpH.le)
    rwa [div_mul_cancel₀ _ hpH.ne'] at h
  have hy := hr.cone
  change (β : ℚ) = (b : ℚ)*(H+1)/s+((m : ℚ)*P.nominal-e)/s-g/H*z-m*l at hy
  have hyL : (b : ℚ)*(H+1)/s-g+lo ≤ (β : ℚ) := by linarith only [hy,hlo,hg1]
  have hyU : (β : ℚ) ≤ (b : ℚ)*(H+1)/s+hi := by linarith only [hy,hhi,hg0]
  have hyB : tailBetaLower q h I lo ≤ (β : ℚ) := by
    change I.bl*(H+1)/s-g+lo ≤ (β : ℚ)
    linarith only [hyL,hB1]
  have hyb : (β : ℚ) ≤ b := by
    have he : (b : ℚ)*(H+1)/s+(b : ℚ)*(Q-1)/s = b := by field_simp [hs.ne']; dsimp [s]; ring
    change 0 < I.bl*(Q-1)/s-hi at hb1
    linarith only [he,hb1,hyU,hB2]
  have hdec : (a : ℚ)-(α : ℚ) = (a : ℚ)*Q/s-z := by
    have hf : (a : ℚ)*H/s+(a : ℚ)*Q/s=a := by field_simp [hs.ne']; dsimp [s]; ring
    dsimp [z]
    linarith only [hf]
  have hax : (α : ℚ) ≤ a := by
    change 0 < I.al*Q/s-H at ha
    linarith only [hdec,hAQl,hz1,ha]
  have hax0 : 0 ≤ (α : ℚ) := by
    have hv := div_nonneg (mul_nonneg (show 0 ≤ (a : ℚ) by positivity) hpH.le) hs.le
    dsimp [z] at hz0
    linarith only [hv,hz0]
  have hy0 : 0 ≤ (β : ℚ) := hb0.le.trans hyB
  obtain ⟨u,v,hu,hv,hua,hvb,hbud⟩ := projected_naturals hq hh F hbgt hr
    ⟨by exact_mod_cast hax0,by exact_mod_cast hax⟩ ⟨by exact_mod_cast hy0,by exact_mod_cast hyb⟩
  have hu' : (u : ℚ) = (α : ℚ) := by exact_mod_cast hu
  have hv' : (v : ℚ) = (β : ℚ) := by exact_mod_cast hv
  refine ⟨⟨u,v,hua,hvb,hbud⟩,?_,?_,?_,?_,?_⟩
  · rw [hu']
    change I.al*H/s ≤ (α : ℚ)
    dsimp [z] at hz0
    linarith only [hz0,hzL]
  · rw [hu']
    change (α : ℚ) ≤ I.au*H/s+H
    dsimp [z] at hz1
    linarith only [hz1,hzU]
  · rw [Nat.cast_add,Nat.cast_sub hua,hu',hv']
    change I.al*Q/s+I.bl*(H+1)/s-g-H+lo ≤ (a : ℚ)-(α : ℚ)+β
    change I.bl*(H+1)/s-g+lo ≤ (β : ℚ) at hyB
    linarith only [hyB,hdec,hAQl,hz1]
  · rwa [hv']
  · rw [Nat.cast_sub hua,hu']
    change (a : ℚ)-(α : ℚ) ≤ Q*I.au/s
    rw [mul_comm Q I.au]
    linarith only [hdec,hAQu,hz0]
theorem ProjectedSplit.checked {q h a b m : ℕ} {tag : GroupTag} {dual : Bool}
    {e : ℤ} {P : Projection} (S : ProjectedSplit q h a b m P e)
    (hq : 5 ≤ q) (hh : 3 ≤ h) (F : ProjectionFacts q h tag dual P) (hp : 0 < P.right) (hbgt : (unitNominal q h a b m tag : ℤ) = N q h+e)
    {pieces : List (ℕ × ℕ)} {u : ℕ}
    (hperm : [(a-S.alpha,tangentSize (q-1) h),(S.alpha,q),(b-S.beta,h+1),
        (m,P.right)].Perm pieces)
    (hs : pieces.Pairwise (fun x y => y.2 < x.2))
    (hu : ∀ x ∈ pieces, x.2 ≤ u) (hprefix : prefixMargins (capacity (q-1) h) u 0 pieces = true) :
    (InternalStep.mk S.alpha S.beta 0).check (unitState q h a b m tag dual e) =
      some (projectedChild q h a m S.alpha S.beta P dual 0,
        projectedRight q h a b m S.alpha S.beta P e) := by
  let R := projectedRight q h a b m S.alpha S.beta P e
  have hamb : R.ambient = capacity (q-1) h := replayCapacity_eq _ _
  have hR : R.rect = true := by
    apply rect_of_sorted_prefixes (s := R) (u := u) (pieces := pieces)
    · have ht : 0 < tangentSize (q-1) h := Nat.succ_pos _
      by_cases hm : m = 0 <;> simp [R,projectedRight,hm] <;> omega
    · rw [hamb]
      exact S.budgets.right
    · have hp := hperm.filter (fun x : ℕ × ℕ => x.1 != 0)
      by_cases hm : m = 0
      · have he : ([(a-S.alpha,tangentSize (q-1) h),(S.alpha,q),(b-S.beta,h+1),
            (m,P.right)].filter (fun x => x.1 != 0)) =
            (R.pieces.filter (fun x => x.1 != 0)) := by
          simp [R,projectedRight,hm,List.filter_cons]
        rwa [he] at hp
      · simpa [R,projectedRight,hm] using hp
    · exact hs
    · exact hu
    · rwa [hamb]
  simpa only [sub_zero,add_zero] using check_projected_removal (el := 0) (by omega) hh F
    S.alpha_le S.beta_le (by simpa using UniformRoot.compatible_right e) hbgt
    (by simpa using S.budgets.left) (by simpa using hR)

theorem ProjectedSplit.nonradial {q h a b m : ℕ} {P : Projection} {e : ℤ}
    (S : ProjectedSplit q h a b m P e) :
    let p := P.right
    let t := tangentSize (q-1) h
    ((a-S.alpha : ℕ) : ℚ)*t + (S.alpha : ℚ)*q +
      ((b-S.beta : ℕ) : ℚ)*(h+1)+(m : ℚ)*p =
      (capacity (q-1) h : ℚ)+(e : ℚ)-(S.beta : ℚ) := by
  have hbudget := S.budgets.right
  rw [nominal_projectedRight] at hbudget
  dsimp only
  have h' : (((a-S.alpha)*tangentSize (q-1) h+S.alpha*q+(b-S.beta)*(h+1)+
    m*P.right+S.beta : ℕ) : ℚ) =
      (capacity (q-1) h : ℚ)+(e : ℚ)  := by exact_mod_cast hbudget
  push_cast at h'
  linarith only [h']


end
end BDD.GeneralDegree.DegreeFive
