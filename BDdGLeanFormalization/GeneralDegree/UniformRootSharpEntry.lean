module

public import BDdGLeanFormalization.GeneralDegree.UniformRootSharpRemovals
import Mathlib.Tactic

/-! # Checked sharp root entry in degrees six and seven -/

namespace BDD.GeneralDegree.UniformRoot

open UnitTransfer
open UniformMixed (N L R)

@[expose] public section

set_option maxHeartbeats 1400000 in
theorem sharp_root_entry {k d r : ℕ} (hk : 6 ≤ k) (hk' : k ≤ 7) (hd : 260 ≤ d)
    (hr : (RootKey.mk k d r).critical) (F : SharpMargins k d) : Nonempty (RootEntry k d r) := by
  let I := rootIntervals k d
  let c : ℚ := ((k : ℚ)-1)*(d-1)
  let E := rootOffset k d r
  let D : ℚ := tangentSize k d
  let A : ℚ := (rootInside k d r : ℤ)
  let B : ℚ := (r : ℚ)-A
  let M : ℚ := (rootUnits k d r : ℤ)
  have hI : I.Contains A (B-3*M) := by
    have h := root_intervals hk (show k ≤ d by omega) hr
    exact ⟨h.1,h.2.1,h.2.2.2.2.1,h.2.2.2.2.2⟩
  have hA : 0 ≤ A := (F.inside.trans_le hI.1).le
  have hB : 3*M ≤ B := by linarith only [F.outside,hI.2.2.1]
  have ha : 0 ≤ rootInside k d r := by dsimp [A] at hA; exact_mod_cast hA
  have hb : 3*rootUnits k d r ≤ (r : ℤ)-rootInside k d r := by dsimp [B,A,M] at hB; exact_mod_cast hB
  obtain ⟨C⟩ := rootCounts_of_available hk (by omega) hr ha hb
  have hA' : (C.inside : ℚ) = A := by dsimp [A]; exact_mod_cast C.inside_eq
  have hM' : (C.units : ℚ) = M := by dsimp [M]; exact_mod_cast C.units_eq
  have hB' : (C.outside : ℚ) = B := by dsimp [B,A]; exact_mod_cast C.outside_eq
  have hO' : ((C.outside-3*C.units : ℕ) : ℚ) = B-3*M := by
    rw [Nat.cast_sub C.enough]
    push_cast
    rw [hB',hM']
  rw [← hA',← hO'] at hI
  have hI' : I.swap.Contains ((C.outside-3*C.units : ℕ) : ℚ) C.inside :=
    ⟨hI.2.2.1,hI.2.2.2,hI.1,hI.2.1⟩
  have hm : (C.units : ℚ) ≤ c := by
    rw [hM']
    dsimp [M,c]
    exact_mod_cast (rootUnits_bounds (q := k) (h := d) (r := r) (by omega) (by omega)).2.le
  have he : -D ≤ (E : ℚ) ∧ (E : ℚ) ≤ D := by
    dsimp [D,E]
    have h := critical_offset hr
    exact ⟨by exact_mod_cast h.1.le, by exact_mod_cast h.2.le⟩
  have hz : -(0:ℚ) ≤ ((0:ℤ):ℚ) ∧ ((0:ℤ):ℚ) ≤ 0 := by norm_num
  have G := rootFacts (key := ⟨k,d,r⟩)
    (step := ⟨false,C.inside,C.outside,unitBlocks C.units,rootOffset k d r,0⟩)
    (show 5 ≤ k by omega) (show 5 ≤ d by omega) rfl C.checked
  have bl : (unitNominal k (d-1) C.inside (C.outside-3*C.units) C.units .enhanced : ℤ) =
      N k (d-1)+E := G.left_balance
  have br₁ : (unitNominal d (k-1) (C.outside-3*C.units) C.inside C.units .tangent : ℤ) =
      N d (k-1)+0 := G.right_balance
  have dh : ((d-1 : ℕ) : ℚ) = (d : ℚ)-1 := by
    simpa using (Nat.cast_sub (R := ℚ) (show 1 ≤ d by omega))
  have kh : ((k-1 : ℕ) : ℚ) = (k : ℚ)-1 := by
    simpa using (Nat.cast_sub (R := ℚ) (show 1 ≤ k by omega))
  have kh₂ : ((k-1-1 : ℕ) : ℚ) = (k : ℚ)-2 := by
    rw [Nat.cast_sub (R := ℚ) (show 1 ≤ k-1 by omega),kh]
    ring
  have hcswap : c = ((d : ℚ)-1)*((k : ℚ)-1) := by dsimp [c]; ring
  have hplus : (k : ℚ)-2+1 = (k : ℚ)-1 := by ring
  have tCast (q h : ℕ) : (tangentSize q h : ℚ) = (q : ℚ)*h+1 := by simp [tangentSize]
  have eCast (q h : ℕ) :
      ((removalProjection q h .enhanced).nominal : ℚ) = 3*((h : ℚ)+1)+1 := by
    simp [removalProjection]
  have cCast (q h : ℕ) :
      ((removalProjection q h .cone).nominal : ℚ) = 3*((h : ℚ)+1) := by
    simp [removalProjection]
  have tCast' (q h : ℕ) :
      ((removalProjection q h .tangent).nominal : ℚ) = 3*((q : ℚ)*h+1)-1 := by
    unfold removalProjection
    rw [Nat.cast_sub (R := ℚ) (show 1 ≤ 3*tangentSize q h by unfold tangentSize; omega)]
    simp [tCast]
  have tRight (q h : ℕ) :
      ((removalProjection q h .tangent).right : ℚ) = 3*(tangentSize (q-1) h : ℚ)-1 := by
    unfold removalProjection
    rw [Nat.cast_sub (R := ℚ) (show 1 ≤ 3*tangentSize (q-1) h by unfold tangentSize; omega)]
    simp
  have eRight (q h : ℕ) :
      ((removalProjection q h .enhanced).right : ℚ) = ((removalProjection q h .enhanced).nominal : ℚ) := rfl
  have cRight (q h : ℕ) :
      ((removalProjection q h .cone).right : ℚ) = ((removalProjection q h .cone).nominal : ℚ) := rfl
  obtain ⟨al,hlEarly,hlThird,hlLast,hlTan,hlCone⟩ := F.left
  obtain ⟨ar₁,hr₁Early,hr₁Last⟩ := F.firstRight
  obtain ⟨ar₂,hr₂Early,hr₂Last,hr₂Tan,hr₂Cone⟩ := F.secondRight
  rw [hplus] at ar₂ hr₂Early hr₂Last hr₂Tan hr₂Cone
  obtain ⟨L⟩ := sharp_split hk (by omega) bl I c D hI hm he
    (by simpa only [dh,eCast,leftMultiplier,Nat.cast_zero] using al)
  have hL := L.left_checked hk (by omega) hm he.2 bl (by omega)
    (by rw [eRight,eCast,tCast,kh,dh]; linarith only [hlEarly])
    (by rw [tCast,kh,eCast,dh]; simp only [leftMultiplier,Nat.cast_zero]; linarith only [hlThird])
    (by rw [tCast,kh,dh]; linarith only [hlLast])
  have hLres := L.reserve (by omega)
    (by rw [eCast,dh]; simpa only [leftMultiplier,Nat.cast_zero] using (sub_pos.mp hlTan).le)
    (by rw [eCast,dh,show d-1-1=d-2 by omega]
        simpa only [leftMultiplier,Nat.cast_zero] using (sub_pos.mp hlCone).le)
  obtain ⟨R₁⟩ := sharp_split (by omega) (by omega) br₁ I.swap c 0 hI' hm hz
    (by simpa only [hcswap,kh,tCast',leftMultiplier,Nat.cast_ofNat] using ar₁)
  let T₁ := tangentSize (d-1) (k-1)
  let p₁ := (removalProjection d (k-1) .tangent).right
  have hT₁ : d < T₁ := by
    have h := Nat.mul_le_mul_left (d-1) (show 2 ≤ k-1 by omega)
    simp [T₁,tangentSize,Nat.mul_comm _ 2] at *
    omega
  have hp₁ : T₁ < p₁ := by
    have ht : 2 ≤ T₁ := by omega
    change T₁ < 3*T₁-1
    omega
  have hR₁ := R₁.right_checked (by omega) (by omega) hm (by simpa using br₁)
    (by exact ⟨hT₁,lt_min (by omega) (by omega),Or.inl hp₁⟩)
    (u := p₁) (max_eq_right hp₁.le).symm
    (by
      dsimp only
      simp only [capacity_swap (d-1) (k-1),show (p₁ : ℚ) = 3*(tangentSize (d-1) (k-1) : ℚ)-1 from tRight d (k-1),
        tRight,tCast',tCast,dh,kh,hcswap,leftMultiplier,Nat.cast_ofNat]
      linarith only [hr₁Early])
    (by rw [show (p₁ : ℚ) = 3*(tangentSize (d-1) (k-1) : ℚ)-1 from tRight d (k-1),tCast,dh,kh]
        linarith only [hr₁Last])
  have br₂ := R₁.budgets.next
  rw [show continuingUnits C.units .tangent = C.units from rfl] at br₂
  let I₁ := nextIntervals d (k-1 : ℕ) I.swap c 0 (removalProjection d (k-1) .tangent).nominal
    (leftMultiplier .tangent)
  obtain ⟨R₂⟩ := sharp_split (q := d) (h := k-1-1) (by omega) (by omega) (by simpa only [add_zero] using br₂)
    I₁ c 0 R₁.next hm hz (tag := .cone)
    (by
      unfold I₁
      rw [cCast,tCast',kh₂,kh,hcswap]
      simp only [leftMultiplier,Nat.cast_zero,Nat.cast_ofNat]
      convert ar₂ using 1; ring)
  let T₂ := tangentSize (d-1) (k-1-1)
  let p₂ := (removalProjection d (k-1-1) .cone).right
  have hT₂ : d < T₂ := by
    have h := Nat.mul_le_mul_left (d-1) (show 2 ≤ k-1-1 by omega)
    simp [T₂,tangentSize,Nat.mul_comm _ 2] at *
    omega
  have hp₂ : p₂ < d := by
    simp [p₂,removalProjection]
    omega
  have hp₂' : k-1-1+1 < p₂ := by
    simp [p₂,removalProjection]
  have hR₂ := R₂.right_checked (by omega) (by omega) hm br₂
    (by exact ⟨hT₂,lt_min hp₂' (by omega),Or.inr hp₂⟩)
    (u := T₂) (max_eq_left (hp₂.trans hT₂).le).symm
    (by
      unfold I₁ T₂
      rw [capacity_swap (d-1) (k-1-1),show k-1-1=k-2 by omega]
      have hcast : ((k-2 : ℕ) : ℚ) = (k : ℚ)-2 := by rw [← kh₂]; congr 1
      simp only [cRight,cCast,tCast',tCast,dh,kh,hcast,hcswap,hplus,leftMultiplier,Nat.cast_ofNat,Nat.cast_zero]
      dsimp only [I]
      linarith only [hr₂Early])
    (by
      unfold I₁ T₂
      rw [tCast,tCast',dh,kh,kh₂,hcswap]
      simp only [leftMultiplier,Nat.cast_ofNat]
      nlinarith only [hr₂Last])
  have hRres := R₂.reserve (by omega)
    (by
      unfold I₁
      rw [cCast,tCast',kh₂,kh,hcswap]
      simp only [leftMultiplier,Nat.cast_ofNat,Nat.cast_zero,hplus]
      dsimp only [I]
      exact (sub_pos.mp hr₂Tan).le)
    (by
      unfold I₁
      rw [cCast,tCast',kh₂,kh,hcswap,capacity_swap d _,show k-1-1-1=k-3 by omega]
      simp only [leftMultiplier,Nat.cast_ofNat,Nat.cast_zero,hplus]
      dsimp only [I]
      exact (sub_pos.mp hr₂Cone).le)
  exact ⟨⟨C,⟨L.alpha,L.beta,hL,L.budgets.next⟩,⟨R₁.alpha,R₁.beta,hR₁,R₁.budgets.next⟩,
    ⟨R₂.alpha,R₂.beta,hR₂,R₂.budgets.next⟩,hLres.1,hLres.2,hRres.1,hRres.2⟩⟩

end
end BDD.GeneralDegree.UniformRoot
