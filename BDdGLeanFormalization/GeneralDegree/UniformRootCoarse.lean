module

public import BDdGLeanFormalization.GeneralDegree.UniformRootRoundedBounds
public import BDdGLeanFormalization.GeneralDegree.UniformRootCoarseSizes
public import BDdGLeanFormalization.GeneralDegree.UniformRootPrefixes
import Mathlib.Tactic

/-! # A coarse UNIT removal in the unbounded degree-at-least-eight region -/

namespace BDD.GeneralDegree.UniformRoot

open UnitTransfer
open UniformMixed (N L R capacities)

@[expose] public section

structure CoarseInput (q h a b m : ℕ) (tag : GroupTag) (e : ℤ) : Prop where
  balance : (unitNominal q h a b m tag : ℤ) = N q h+e
  tangent : capacity q h ≤ 8*tangentSize q h*a
  cone : capacity q h ≤ 2*b*(h+1)^2
  blocks : m ≤ 4*tangentSize q h
  offset : |e| ≤ 4*(tangentSize q h : ℤ)

structure CoarseEstimates (q h a b : ℕ) (e α β : ℤ) : Prop where
  tangentsAvailable : 0 ≤ α ∧ α ≤ a
  conesAvailable : 0 ≤ β ∧ β ≤ b
  radial : 9*(tangentSize q h : ℤ)^2 < β-e
  tangentReserve : 2*((h : ℤ)-1)^2 ≤ α
  coneReserve : 7*(L q h) ≤ 8*((a : ℤ)-α+β)*(h : ℤ)^2
  nextTangent : capacity q h ≤ 2*tangentSize q h*a →
    L q h ≤ 8*(tangentSize q (h-1) : ℤ)*α

set_option maxHeartbeats 1500000 in
theorem coarse_estimates {q h a b m : ℕ} {tag : GroupTag} {e α β : ℤ}
    (hq : 6 ≤ q) (hh : 4 ≤ h) (hi : CoarseInput q h a b m tag e)
    (hg₁ : G1 q h) (hg₂ : G2 q h) (hr : Rounded q h a b m tag e α β) :
    CoarseEstimates q h a b e α β := by
  let Q : ℚ := q
  let H : ℚ := h
  let S := Q+H
  let t := Q*H+1
  let g := (Q-1)*(H-1)
  let NN : ℚ := capacity q h
  let LL : ℚ := capacity q (h-1)
  let A : ℚ := a
  let B : ℚ := b
  let M : ℚ := m
  let G := M*(removalProjection q h tag).nominal
  let J := M*(leftMultiplier tag : ℚ)
  let E : ℚ := e
  let x : ℚ := α
  let y : ℚ := β
  let z := x-A*H/S
  have hQ : 6 ≤ Q := by change (6:ℚ) ≤ q; exact_mod_cast hq
  have hH : 4 ≤ H := by change (4:ℚ) ≤ h; exact_mod_cast hh
  have hpQ : 0 < Q := by linarith
  have hpH : 0 < H := by linarith
  have hpS : 0 < S := add_pos hpQ hpH
  have hpH1 : 0 < H+1 := by linarith
  have hpA : 0 ≤ A := by dsimp [A]; positivity
  have hpB : 0 ≤ B := by dsimp [B]; positivity
  have hpM : 0 ≤ M := by dsimp [M]; positivity
  have ht : (tangentSize q h : ℚ) = t := by simp [tangentSize,t,Q,H]
  have hQt : 24 ≤ Q*H := by
    exact (show (6:ℚ)*4 = 24 by norm_num) ▸ mul_le_mul hQ hH (by norm_num) hpQ.le
  have ht25 : 25 ≤ t := by dsimp [t]; linarith
  have htp : 0 < t := by linarith
  have hgs : 0 ≤ g := mul_nonneg (by linarith) (by linarith)
  have hgt : g < t := by dsimp [g,t]; nlinarith only [hQ,hH]
  have hs1 : 1 ≤ S := by dsimp [S]; linarith
  have hgg : H+g < t := by dsimp [g,t]; nlinarith only [hQ]
  have hq_le_t : Q ≤ t := by
    dsimp [t]
    nlinarith only [mul_nonneg hpQ.le (show 0 ≤ H-1 by linarith)]
  have heU : E ≤ 4*t := by
    rw [← ht]
    have he := (abs_le.mp hi.offset).2
    dsimp [E]
    exact_mod_cast he
  have heL : -4*t ≤ E := by
    rw [← ht]
    have he := (abs_le.mp hi.offset).1
    dsimp [E]
    exact_mod_cast he
  have hmU : M ≤ 4*t := by rw [← ht]; dsimp [M]; exact_mod_cast hi.blocks
  have hd := projection_dimensions hq hh tag
  have hj : J ≤ 12*t := by
    have hmult : (leftMultiplier tag : ℚ) ≤ 3 := by cases tag <;> norm_num [leftMultiplier]
    have h := mul_le_mul_of_nonneg_left hmult hpM
    dsimp [J]; linarith only [h,hmU]
  have hj0 : 0 ≤ J := by dsimp [J]; positivity
  have hgp : 0 ≤ G := by dsimp [G]; positivity
  have hgu : G ≤ 12*t^2 := by
    have hdim : ((removalProjection q h tag).nominal : ℚ) ≤ 3*t := by rw [← ht]; exact_mod_cast hd.2.2.2.1
    have h := mul_le_mul hmU hdim (by positivity) (by positivity)
    dsimp [G]; nlinarith only [h]
  have hgeL : -4*t ≤ G-E := by linarith only [hgp,heU]
  have hgeU : G-E ≤ 13*t^2 := by
    nlinarith only [hgu,heL,mul_nonneg htp.le (show 0 ≤ t-4 by linarith)]
  have h1 : 2*S*(H+1)*(9*t^2+21*t) < NN := by
    rw [← ht]
    dsimp [S,Q,H,NN]
    exact_mod_cast hg₁
  have h2 : 26*(H+1)^2*t^2 < NN*(Q-1) := by
    rw [← ht]
    dsimp [Q,H,NN]
    have hh : (1 : ℕ) ≤ q := by omega
    exact_mod_cast (show 26*(h+1)^2*(tangentSize q h)^2 < capacity q h*(q-1) from hg₂)
  have htan : NN ≤ 8*t*A := by rw [← ht]; dsimp [NN,A]; exact_mod_cast hi.tangent
  have hcone : NN ≤ 2*B*(H+1)^2 := by dsimp [NN,B,H]; exact_mod_cast hi.cone
  have hbgt : A*t+B*(H+1)+G = NN+E := by
    dsimp [A,B,H,G,M,NN,E]
    rw [← ht]
    exact_mod_cast hi.balance
  have hLL : H*NN = S*LL := by
    dsimp [H,NN,S,LL,Q]
    exact_mod_cast (capacities (q := q) (h := h) (by omega) (by omega)).2.2.2
  have hz0 : 0 ≤ z := hr.lower
  have hzh : z < H := hr.upper
  have heq : y = B*(H+1)/S+(G-E)/S-(g/H)*z-J := hr.cone
  have hfracLo : -4*t ≤ (G-E)/S := by
    apply (le_div_iff₀ hpS).2
    nlinarith only [hgeL,mul_nonneg htp.le (show 0 ≤ S-1 by linarith)]
  have hfracHi : (G-E)/S ≤ 13*t^2/S := div_le_div_of_nonneg_right hgeU hpS.le
  have hgz0 : 0 ≤ (g/H)*z := mul_nonneg (div_nonneg hgs hpH.le) hz0
  have hgz : (g/H)*z ≤ g := calc
    _ ≤ (g/H)*H := mul_le_mul_of_nonneg_left hzh.le (div_nonneg hgs hpH.le)
    _ = g := div_mul_cancel₀ _ hpH.ne'
  have hyL : B*(H+1)/S-17*t ≤ y := by linarith only [heq,hfracLo,hgz,hgt,hj]
  have hyU : y ≤ B*(H+1)/S+13*t^2/S := by linarith only [heq,hfracHi,hgz0,hj0]
  have hbigB : 9*t^2+21*t < B*(H+1)/S := by
    apply (lt_div_iff₀ hpS).2
    apply lt_of_mul_lt_mul_left (a := 2*(H+1)) _ (by positivity)
    nlinarith only [h1,hcone]
  have hrad : 9*t^2 < y-E := by linarith only [hbigB,hyL,heU]
  have hyp : 0 ≤ y := by nlinarith only [hbigB,hyL,htp,sq_nonneg t]
  have hupB : 13*t^2 < B*(Q-1) := by
    apply lt_of_mul_lt_mul_left (a := 2*(H+1)^2) _ (by positivity)
    have hh := mul_le_mul_of_nonneg_right hcone (show 0 ≤ Q-1 by linarith)
    nlinarith only [h2,hh]
  have hyb : y ≤ B := by
    have h : (B*(H+1)+13*t^2)/S < B := (div_lt_iff₀ hpS).2 (by
      dsimp [S]
      nlinarith only [hupB])
    rw [add_div] at h
    linarith only [hyU,h]
  have hbigA : (H+1)*(9*t+21)/4 < A/S := by
    apply (lt_div_iff₀ hpS).2
    apply lt_of_mul_lt_mul_left (a := 8*t) _ (by positivity)
    nlinarith only [h1,htan]
  have htrend : 2*(H+1) < A/S := by
    have h := mul_nonneg hpH1.le (show 0 ≤ 9*t+21-8 by linarith)
    nlinarith only [hbigA,h]
  have hxa : x ≤ A := by
    have h : H < (A/S)*Q := by
      have hu := mul_lt_mul_of_pos_right htrend hpQ
      have hv := mul_nonneg hpH1.le (show 0 ≤ Q-1 by linarith)
      nlinarith only [hu,hv,hpH]
    have hi : A*H/S+(A/S)*Q = A := by
      field_simp [hpS.ne']; dsimp [S]; ring
    dsimp [z] at hzh
    linarith only [h,hi,hzh]
  have hx0 : 0 ≤ x := by
    have h := div_nonneg (mul_nonneg hpA hpH.le) hpS.le
    dsimp [z] at hz0
    linarith only [h,hz0]
  have hxRes : 2*(H-1)^2 ≤ x := by
    have h := mul_lt_mul_of_pos_right htrend hpH
    have he : (A/S)*H = A*H/S := by ring
    dsimp [z] at hz0
    nlinarith only [h,he,hz0,hH]
  have hpart : Q/t*(A*t+B*(H+1)) ≤ A*Q+B*(H+1) := by
    apply le_of_mul_le_mul_right (a := t) _ htp
    field_simp
    nlinarith only [mul_nonneg (sub_nonneg.mpr hq_le_t) (mul_nonneg hpB hpH1.le)]
  have hgap : -4*t ≤ (1-Q/t)*(G-E) := by
    have h₀ : 0 ≤ 1-Q/t := sub_nonneg.mpr ((div_le_iff₀ htp).2 (by simpa using hq_le_t))
    have h₁ : 1-Q/t ≤ 1 := by linarith only [div_nonneg hpQ.le htp.le]
    have h₂ := mul_le_mul_of_nonneg_left hgeL h₀
    nlinarith only [h₂,mul_nonneg (show 0 ≤ 1-(1-Q/t) by linarith) htp.le]
  have hmain : Q*NN/(S*t)-4*t ≤ (A*Q+B*(H+1)+G-E)/S := by
    apply (le_div_iff₀ hpS).2
    have he₁ : Q*NN/(S*t)*S = Q/t*NN := by field_simp
    have he₂ : Q/t*(A*t+B*(H+1)) = Q/t*(NN+E-G) := by rw [show A*t+B*(H+1) = NN+E-G by linarith only [hbgt]]
    nlinarith only [he₁,he₂,hpart,hgap,mul_nonneg htp.le (show 0 ≤ S-1 by linarith)]
  have hsum : Q*NN/(S*t)-30*t ≤ A-x+y := by
    have ha : A-x = A*Q/S-z := by
      have h : A*H/S+A*Q/S = A := by field_simp [hpS.ne']; dsimp [S]; ring
      dsimp [z]; linarith only [h]
    have he : (A*Q+B*(H+1)+G-E)/S = A*Q/S+B*(H+1)/S+(G-E)/S := by ring
    linarith only [hmain,ha,he,heq,hzh,hgz,hgg,hj,htp]
  have hdiff : Q*NN/(S*t)-7*LL/(8*H^2) = NN*(t-8)/(8*S*H*t) := by
    field_simp [hpS.ne',hpH.ne',htp.ne']
    dsimp [t]
    linear_combination 7*(Q*H+1)*hLL
  have hdiffLo : 30*t < NN*(t-8)/(8*S*H*t) := by
    apply (lt_div_iff₀ (by positivity : 0 < 8*S*H*t)).2
    have h₈ : 0 < t-8 := by linarith
    have h₁ := mul_lt_mul_of_pos_right h1 h₈
    have h₂ : (17/4:ℚ)*H ≤ t-8 := by
      dsimp [t]
      nlinarith only [hH,mul_nonneg hpH.le (show 0 ≤ Q-6 by linarith)]
    have h₃ : (153/16:ℚ)*(H+1) > 30 := by linarith
    have h₄ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 18*S*(H+1)*t^2 by positivity)
    have h₅ := mul_lt_mul_of_pos_right h₃ (show 0 < 8*S*H*t^2 by positivity)
    have h₆ : 0 ≤ 2*S*(H+1)*(21*t)*(t-8) := by positivity
    nlinarith only [h₁,h₄,h₅,h₆]
  have hres : 7*LL ≤ 8*(A-x+y)*H^2 := by
    have hv : 7*LL/(8*H^2) ≤ A-x+y := by linarith only [hdiff,hdiffLo,hsum]
    have hw := (div_le_iff₀ (show 0 < 8*H^2 by positivity)).1 hv
    nlinarith only [hw]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · dsimp [x,A] at hx0 hxa
    exact ⟨by exact_mod_cast hx0,by exact_mod_cast hxa⟩
  · dsimp [y,B] at hyp hyb
    exact ⟨by exact_mod_cast hyp,by exact_mod_cast hyb⟩
  · rw [← ht] at hrad
    dsimp [y,E] at hrad
    exact_mod_cast hrad
  · dsimp [H,x] at hxRes
    exact_mod_cast hxRes
  · dsimp [LL,A,x,y,H] at hres
    exact_mod_cast hres
  · intro h2a
    let t' : ℚ := tangentSize q (h-1)
    have htf : t' = Q*(H-1)+1 := by
      have hh' : ((h-1 : ℕ) : ℚ) = H-1 := by
        simpa [H] using (Nat.cast_sub (R := ℚ) (show 1 ≤ h by omega))
      simp [t',tangentSize,Q,hh']
    have htt : t ≤ 2*t' := by
      rw [htf]
      dsimp [t]
      nlinarith only [mul_nonneg hpQ.le (show 0 ≤ H-2 by linarith)]
    have ht2 : NN ≤ 2*t*A := by rw [← ht]; dsimp [A,NN]; exact_mod_cast h2a
    have he : LL ≤ 2*t*(A*H/S) := by
      apply le_of_mul_le_mul_right (a := S) _ hpS
      have hh := mul_le_mul_of_nonneg_right ht2 hpH.le
      field_simp
      nlinarith only [hh,hLL]
    have hl : A*H/S ≤ x := sub_nonneg.mp hz0
    have h' := mul_le_mul_of_nonneg_left hl (show 0 ≤ 2*t by positivity)
    have h'' := mul_le_mul_of_nonneg_right htt hx0
    have hpos : 0 ≤ t'*x := by positivity
    have h : LL ≤ 8*t'*x := by nlinarith only [he,h',h'',hpos]
    dsimp [LL,t',x] at h
    exact_mod_cast h


/-- A successful original checker result and the scalar information used by its next stage. -/
structure Removal (q h a b m : ℕ) (tag : GroupTag) (dual : Bool) (e : ℤ) where
  tangents : ℕ
  insideCones : ℕ
  checked : (InternalStep.mk tangents insideCones 0).check (unitState q h a b m tag dual e) =
    some (removalChild q h a m tangents insideCones tag dual 0,
      removalRight q h a b m tangents insideCones tag e)
  balance : (unitNominal q (h-1) tangents (a-tangents+insideCones)
    (continuingUnits m tag) .cone : ℤ) = L q h

theorem coarse_removal {q h a b m : ℕ} {tag : GroupTag} {dual : Bool} {e : ℤ}
    (hq : 6 ≤ q) (hh : 4 ≤ h) (hi : CoarseInput q h a b m tag e)
    (hg₁ : G1 q h) (hg₂ : G2 q h) :
    ∃ split : Removal q h a b m tag dual e,
      2*(h-1)^2 ≤ split.tangents ∧
      UniformMixed.Reserve q (h-1) (a-split.tangents+split.insideCones) ∧
      (capacity q h ≤ 2*tangentSize q h*a →
        capacity q (h-1) ≤ 8*tangentSize q (h-1)*split.tangents) := by
  obtain ⟨α,β,hr⟩ := rounded_of_balance hq hh hi.balance
  have he := coarse_estimates hq hh hi hg₁ hg₂ hr
  obtain ⟨u,v,hu,hv,ha,hb,F⟩ := naturals_of_rounded hq hh hi.balance hr he.tangentsAvailable he.conesAvailable
  let s := removalRight q h a b m u v tag e
  let t := tangentSize q h
  have hamb : s.ambient = capacity (q-1) h := replayCapacity_eq _ _
  have hd := projection_dimensions hq hh tag
  have hv' : 9*(t : ℤ)^2 < (v : ℤ)-e := by rw [hv]; exact he.radial
  have heq : (s.nominal : ℤ) = (s.ambient : ℤ)+s.offset := by rw [hamb]; exact F.right
  have hm : pieceTotal s.pieces + (3*t)*(3*t-1) < s.ambient := by
    have hnom : (s.nominal : ℤ) = (pieceTotal s.pieces : ℤ)+v := by
      change ((pieceTotal s.pieces+v : ℕ) : ℤ) = _
      push_cast
      rfl
    have ht : (1 : ℕ) ≤ 3*t := by dsimp [t,tangentSize]; omega
    have hlt : ((pieceTotal s.pieces + (3*t)*(3*t-1) : ℕ) : ℤ) < s.ambient := by
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (R := ℤ) ht,Nat.cast_one]
      have htp : 0 ≤ (t : ℤ) := by positivity
      change (s.nominal : ℤ) = (s.ambient : ℤ)+e at heq
      nlinarith only [hnom,heq,hv',htp]
    exact_mod_cast hlt
  have hT : tangentSize (q-1) h ≤ t := by
    unfold t tangentSize
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
  have hqT : q ≤ t := by
    unfold t tangentSize
    have := Nat.mul_le_mul_left q (show 1 ≤ h by omega)
    simpa using this.trans (Nat.le_succ _)
  have hhT : h+1 ≤ t := by
    unfold t tangentSize
    have H := Nat.mul_le_mul_right h (show 1 ≤ q by omega)
    simpa using Nat.add_le_add_right H 1
  have htu : t ≤ 3*t := by omega
  have hpb : ∀ p ∈ s.pieces, 0 < p.2 ∧ p.2 ≤ 3*t := by
    have hd' : 0 < (removalProjection q h tag).right ∧
        (removalProjection q h tag).right ≤ 3*t := ⟨hd.2.2.1,hd.2.2.2.2⟩
    have hTp : 0 < tangentSize (q-1) h := Nat.succ_pos _
    dsimp [t] at hT hqT hhT htu hd' ⊢
    by_cases hm : m = 0 <;> simp [s,removalRight,hm] <;> omega
  have hrect : s.rect = true :=
    rect_of_total (fun p hp => (hpb p hp).1) (fun p hp => (hpb p hp).2) heq hm
  have hh' : ((h-1 : ℕ) : ℤ) = (h : ℤ)-1 := by
    simp [Nat.cast_sub (show 1 ≤ h by omega)]
  have hA : 2*(h-1)^2 ≤ u := by
    have hi : 2*((h-1 : ℕ) : ℤ)^2 ≤ (u : ℤ) := by rw [hu,hh']; exact he.tangentReserve
    exact_mod_cast hi
  have hB : UniformMixed.Reserve q (h-1) (a-u+v) := by
    unfold UniformMixed.Reserve
    rw [show h-1+1=h by omega]
    have h : 7*L q h ≤ 8*((a-u+v : ℕ) : ℤ)*(h : ℤ)^2 := by
      simp only [Nat.cast_add,Nat.cast_sub ha,hu,hv]
      exact he.coneReserve
    exact_mod_cast h
  refine ⟨⟨u,v,removal_checked hq hh ha hb hi.balance F hrect,F.next⟩,hA,hB,?_⟩
  intro ha
  have H : L q h ≤ 8*(tangentSize q (h-1) : ℤ)*(u : ℤ) := by rw [hu]; exact he.nextTangent ha
  exact_mod_cast H

end
end BDD.GeneralDegree.UniformRoot
