module

public import BDdGLeanFormalization.GeneralDegree.UniformRootCoarseCounts
public import BDdGLeanFormalization.GeneralDegree.UnitPilots
import Mathlib.Tactic

/-! # Three checked UNIT removals and two ordinary terminal witnesses -/

namespace BDD.GeneralDegree.UniformRoot

open UnitTransfer
open UniformMixed (L)

@[expose] public section

structure RootEntry (k d r : ℕ) where
  counts : RootCounts k d r
  left : Removal k (d-1) counts.inside (counts.outside-3*counts.units)
    counts.units .enhanced false (rootOffset k d r)
  firstRight : Removal d (k-1) (counts.outside-3*counts.units) counts.inside counts.units .tangent true 0
  secondRight : Removal d (k-1-1) firstRight.tangents
    ((counts.outside-3*counts.units)-firstRight.tangents+firstRight.insideCones) counts.units .cone true 0
  leftTangent : 2*(d-1-1)^2 ≤ left.tangents
  leftCone : UniformMixed.Reserve k (d-1-1) (counts.inside-left.tangents+left.insideCones)
  rightTangent : 2*(k-1-1-1)^2 ≤ secondRight.tangents
  rightCone : UniformMixed.Reserve d (k-1-1-1)
    (firstRight.tangents-secondRight.tangents+secondRight.insideCones)

theorem coarse_root_entry {k d r : ℕ} (hk : 8 ≤ k) (hkd : k ≤ d) (hd : 260 ≤ d)
    (hr : (RootKey.mk k d r).critical) : Nonempty (RootEntry k d r) := by
  obtain ⟨C⟩ := coarse_root_counts hk hkd hd hr
  obtain ⟨gl,g₁,g₂⟩ := root_coarse_sizes hk hkd hd
  obtain ⟨left,hlt,hlc,_⟩ := coarse_removal (dual := false) (by omega) (by omega) C.left gl.1 gl.2
  obtain ⟨right,_,hrc,hnext⟩ := coarse_removal (dual := true) (by omega) (by omega) C.right g₁.1 g₁.2
  let H := k-1-1
  let A := right.tangents
  let B := C.counts.outside-3*C.counts.units-A+right.insideCones
  have hH : H = k-2 := by dsimp [H]; omega
  have hT : capacity d H ≤ 8*tangentSize d H*A := hnext C.rightTangent
  have hB : capacity d H ≤ 2*B*(H+1)^2 := by
    have h : 7*capacity d H ≤ 8*(B*(H+1)^2) := by
      simpa only [UniformMixed.Reserve,Nat.mul_assoc] using hrc
    have he : 8*(B*(H+1)^2) ≤ 14*(B*(H+1)^2) := by omega
    have hh := h.trans he
    calc
      capacity d H ≤ 2*(B*(H+1)^2) := by omega
      _ = _ := by ring
  have hm : C.counts.units ≤ 4*tangentSize d H := by
    have ht : tangentSize d (k-1) ≤ 2*tangentSize d H := by
      unfold tangentSize
      rw [show k-1 = H+1 by dsimp [H]; omega,Nat.mul_succ]
      have ht := Nat.mul_le_mul_left d (show 1 ≤ H by dsimp [H]; omega)
      simp only [Nat.mul_one] at ht
      omega
    have he := C.rightBlocks
    omega
  have hinput : CoarseInput d H A B C.counts.units .cone 0 := by
    refine ⟨?_,hT,hB,hm,by simp⟩
    have he : continuingUnits C.counts.units .tangent = C.counts.units := rfl
    simpa only [add_zero,he] using right.balance
  obtain ⟨last,hrt,hrc,_⟩ := coarse_removal (dual := true) (by omega) (by omega) hinput (hH.symm ▸ g₂.1) (hH.symm ▸ g₂.2)
  exact ⟨⟨C.counts,left,right,last,hlt,hlc,hrt,hrc⟩⟩

theorem rank_of_root_entry {K : Type*} [Field K] [CharZero K] {k d r : ℕ}
    (hk : 6 ≤ k) (hkd : k ≤ d) (F : RootEntry k d r)
    (finish : ∀ q h a b dual, (q = k ∧ h = d-2 ∨ q = d ∧ h = k-3) →
      UniformMixed.Balanced q h a b → UniformMixed.Reserve q h b → 2*h^2 ≤ a →
      OrdinaryAchieves K (UniformMixed.state q h a b .cone dual)) : AchievesRoot K ⟨k,d,r⟩ := by
  have leftHeight : d-1-1 = d-2 := by omega
  have rightHeight : k-1-1-1 = k-3 := by omega
  have fill {q h a b : ℕ} {dual : Bool} (hq : 2 ≤ q) (hh : 2 ≤ h)
      (hkey : q = k ∧ h = d-2 ∨ q = d ∧ h = k-3)
      (hb : (unitNominal q h a b 0 .cone : ℤ) = capacity q h)
      (hr : UniformMixed.Reserve q h b) (ht : 2*h^2 ≤ a) :
      UnitAchieves K (UniformMixed.state q h a b .cone dual) := by
    have hbal : UniformMixed.Balanced q h a b := by
      unfold unitNominal at hb
      simp only [Nat.zero_mul,Nat.add_zero] at hb
      exact_mod_cast hb
    apply (unitAchieves_iff_ordinary K rfl (UniformMixed.valid_state hq hh hbal)).mpr
    exact finish q h a b dual hkey hbal hr ht
  have hlb := F.left.balance
  simp only [continuingUnits] at hlb
  have hl := fill (dual := false) (by omega) (by omega)
    (Or.inl ⟨rfl,leftHeight⟩) hlb F.leftCone F.leftTangent
  have hrb := F.secondRight.balance
  simp only [continuingUnits] at hrb
  have hr := fill (dual := true) (by omega) (by omega)
    (Or.inr ⟨rfl,rightHeight⟩) hrb F.rightCone F.rightTangent
  have hleft := InternalStep.sound_unit (K := K) (show 6 ≤ k from hk) (show 4 ≤ d-1 by omega)
    ⟨F.counts.units,rfl⟩ F.left.checked hl
  have hlast := InternalStep.sound_unit (K := K) (show 6 ≤ d by omega) (show 4 ≤ k-1-1 by omega)
    ⟨F.counts.units,rfl⟩ F.secondRight.checked hr
  have hright := InternalStep.sound_unit (K := K) (show 6 ≤ d by omega) (show 4 ≤ k-1 by omega)
    ⟨F.counts.units,rfl⟩ F.firstRight.checked hlast
  exact RootStep.sound_unit (step := ⟨false,F.counts.inside,F.counts.outside,unitBlocks F.counts.units,rootOffset k d r,0⟩) (show 5 ≤ k by omega) (show 5 ≤ d by omega) rfl F.counts.checked hleft hright

end
end BDD.GeneralDegree.UniformRoot
