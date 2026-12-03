module

public import BDdGLeanFormalization.GeneralDegree.UniformRootSharpEntry
public import BDdGLeanFormalization.GeneralDegree.Arithmetic
import Mathlib.Tactic

/-! # Uniform normalized root ranks from checked UNIT replay -/

namespace BDD.GeneralDegree.UniformRoot

@[expose] public section

theorem uniform_range_iff {key : RootKey} (hk : 6 ≤ key.degree) :
    InUniformRange key ↔ key.degree ≤ key.height ∧ 260 ≤ key.height ∧ key.critical := by
  have h4 : key.degree ≠ 4 := by omega
  have h5 : key.degree ≠ 5 := by omega
  simp [InUniformRange,finiteCutoff,h4,h5,show 4 ≤ key.degree by omega]

theorem root_entry {k d r : ℕ} (hk : 6 ≤ k) (hkd : k ≤ d) (hd : 260 ≤ d)
    (hr : (RootKey.mk k d r).critical) : Nonempty (RootEntry k d r) := by
  by_cases h8 : 8 ≤ k
  · exact coarse_root_entry h8 hkd hd hr
  · apply sharp_root_entry hk (by omega) hd hr
    have hsmall : k = 6 ∨ k = 7 := by omega
    rcases hsmall with rfl | rfl
    · exact sharp_margins6 hd
    · exact sharp_margins7 hd

theorem achieves_of_computations {K : Type*} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) {key : RootKey} (hk : 6 ≤ key.degree)
    (hu : InUniformRange key) : AchievesRoot K key := by
  obtain ⟨k,d,r⟩ := key
  change 6 ≤ k at hk
  obtain ⟨hkd,hd,hr⟩ := (uniform_range_iff hk).mp hu
  change k ≤ d at hkd
  change 260 ≤ d at hd
  obtain ⟨F⟩ := root_entry hk hkd hd hr
  apply rank_of_root_entry hk hkd F
  intro q h a b dual hkey hbal hreserve htan
  refine UniformMixed.achieves_of_computations hc ?_ hbal hreserve
  rcases hkey with ⟨eq,hq⟩ | ⟨eq,hq⟩
  · subst q h
    by_cases hi : k ≤ 259
    · exact .inr (.inr (.inl ⟨by omega,hi,by omega⟩))
    · exact .inr (.inr (.inr ⟨by omega,by omega,htan⟩))
  · subst q h
    exact .inr (.inr (.inr ⟨hd,by omega,htan⟩))

theorem large_achieves {K : Type*} [Field K] [CharZero K]
    {key : RootKey} (hk : 260 ≤ key.degree) (hkd : key.degree ≤ key.height)
    (hr : key.critical) : AchievesRoot K key := by
  obtain ⟨k,d,r⟩ := key
  change 260 ≤ k at hk
  change k ≤ d at hkd
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  obtain ⟨F⟩ := coarse_root_entry (show 8 ≤ k by omega) hkd (show 260 ≤ d by omega) hr
  apply rank_of_root_entry (by omega) hkd F
  intro q h a b dual hkey hbal hreserve htan
  apply UniformMixed.large_achieves (q := q) ?_ h a b .cone dual ?_ hbal htan hreserve
  · rcases hkey with ⟨eq,_⟩ | ⟨eq,_⟩ <;> omega
  · rcases hkey with ⟨eq,eh⟩ | ⟨eq,eh⟩ <;> omega

theorem profile_of_computations {K : Type*} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) {k d : ℕ}
    (hk : 6 ≤ k) (hkd : k ≤ d) (hd : 260 ≤ d) (r : ℕ) :
    fullGenericRank K (k-1) (k+d) r = min (r*tangentSize k d) (capacity k d) := by
  apply ordinary_profile_of_checkpoints K (k := k) (d := d) (by omega) _ _ r
  · apply achieves_of_computations hc hk
    exact (uniform_range_iff (show 6 ≤ k by omega)).mpr ⟨hkd,hd,Or.inl rfl⟩
  · apply achieves_of_computations hc hk
    exact (uniform_range_iff (show 6 ≤ k by omega)).mpr ⟨hkd,hd,Or.inr rfl⟩

theorem large_profile {K : Type*} [Field K] [CharZero K]
    {k d : ℕ} (hk : 260 ≤ k) (hkd : k ≤ d) (r : ℕ) :
    fullGenericRank K (k-1) (k+d) r = min (r*tangentSize k d) (capacity k d) :=
  ordinary_profile_of_checkpoints K (k := k) (d := d) (by omega)
    (large_achieves hk hkd (Or.inl rfl)) (large_achieves hk hkd (Or.inr rfl)) r

end
end BDD.GeneralDegree.UniformRoot
