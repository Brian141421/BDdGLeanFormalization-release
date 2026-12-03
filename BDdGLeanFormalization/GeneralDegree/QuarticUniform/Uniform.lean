module

public import BDdGLeanFormalization.GeneralDegree.QuarticUniform.Left
public import BDdGLeanFormalization.GeneralDegree.QuarticUniform.Right
import Mathlib.Tactic

/-! # The checked quartic entry and the full uniform rank dispatcher -/

namespace BDD.GeneralDegree.QuarticUniform

open SmallBlocks

@[expose] public section

structure Entry (d r : ℕ) where
  counts : QuarticCounts d r
  root : (rootStep counts).check ⟨4,d,r⟩ = some (leftRoot counts,rightRoot counts)
  left : LeftEntry d r counts
  right : RightEntry d r counts

/-- Every critical quartic key from height 5000 admits the original checked route. -/
theorem root_entry {d r : ℕ} (hd : 5000 ≤ d) (hr : (RootKey.mk 4 d r).critical) :
    Nonempty (Entry d r) := by
  obtain ⟨C⟩ := root_counts hd hr
  obtain ⟨l⟩ := left_entry C hd hr
  obtain ⟨t⟩ := right_entry C hd
  exact ⟨⟨C,root_checked C hd hr,l,t⟩⟩

theorem critical_achieves_of_computations {K : Type*} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) {d r : ℕ} (hd : 5000 ≤ d)
    (hr : (RootKey.mk 4 d r).critical) : AchievesRoot K ⟨4,d,r⟩ := by
  obtain ⟨⟨C,root,l,t⟩⟩ := root_entry hd hr
  have l₂ := (smallAchieves_iff_ordinary K l.leaf_blocks l.leaf_valid).mpr
    (Terminal.funnel4_achieves_of_computations hc l.funnel)
  have l₁ := l.second.sound_small_quartic_cone l.middle_degree
    (show 5 ≤ l.middle.height by rw [l.middle_height]; omega)
    l.middle_tag l.middle_dual l.middle_blocks l.second_check l₂
  have l₀ := l.first.sound_small_quartic_enhanced rfl (show 6 ≤ d-1 by omega)
    rfl rfl (show (leftRoot C).blocks = blocks C.u C.v from rfl) l.first_check l₁
  have t₁ := Terminal.groupedSquare_five_two_achieves (K := K)
    (show 8 ≤ t.leaf.degree by rw [t.leaf_degree]; omega) t.leaf_blocks t.terminal
  have t₀ := t.step.sound_small_quartic_dual_tangent (show 8 ≤ d by omega) rfl
    rfl rfl (show (rightRoot C).blocks = blocks C.u C.v from rfl) t.checked t₁
  exact (rootStep C).sound_small_quartic (show 8 ≤ d by omega)
    rfl (show (rootStep C).blocks = blocks C.u C.v from rfl) root l₀ t₀

theorem profile_of_computations {K : Type*} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) {d : ℕ} (hd : 5000 ≤ d) (r : ℕ) :
    fullGenericRank K 3 (4+d) r = min (r*tangentSize 4 d) (capacity 4 d) :=
  ordinary_profile_of_checkpoints K (k := 4) (d := d) (by decide)
    (critical_achieves_of_computations hc hd (Or.inl rfl))
    (critical_achieves_of_computations hc hd (Or.inr rfl)) r

end
end BDD.GeneralDegree.QuarticUniform

namespace BDD.GeneralDegree

public theorem UniformRoot.achieves_all_of_computations {K : Type*} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) {key : RootKey}
    (hu : InUniformRange key) : AchievesRoot K key := by
  have hk₀ := hu.1
  by_cases hk : key.degree = 4
  · obtain ⟨k,d,r⟩ := key
    change k = 4 at hk
    subst k
    have h : 4 ≤ d ∧ 5000 ≤ d ∧ (RootKey.mk 4 d r).critical := by
      simpa [InUniformRange,finiteCutoff] using hu
    exact QuarticUniform.critical_achieves_of_computations hc h.2.1 h.2.2
  · exact achieves_ge_five_of_computations hc (by omega) hu

/-- The uniform and cubic premises follow from the fixed numerical registry.
Finite coverage, finite replay soundness and the supplied rank witnesses remain explicit. -/
public theorem classification_of_replay_and_computations (K : Type*) [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK)
    {mixed : MixedState → Prop} {right : MixedState → InternalStep → RightSystem → Prop}
    (rules : RuleSoundness mixed (AchievesRoot K) right)
    {direct : List RootKey} {records : List RootRecord} {mixedInputs : List MixedState}
    (cover : CoversFiniteBand direct records mixedInputs)
    (directRanks : ∀ key ∈ direct, key ∉ provedDirectKeys → AchievesRoot K key)
    (mixedRanks : ∀ s ∈ mixedInputs, mixed s)
    (k d r : ℕ) (hk : 3 ≤ k) (hd : 3 ≤ d) :
    fullGenericRank K (k-1) (k+d) r = expectedRank k d r := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  obtain ⟨rect,b54,f,ordinary⟩ :=
    Trivector.Archived.finite_inputs_of_matrix_ranks (K := K) (BDD.Computations.computeOK_iff.mp hc).1
  exact classification_of_replay K rules cover directRanks mixedRanks
    (fun _ hu => UniformRoot.achieves_all_of_computations hc hu)
    rect b54 f ordinary k d r hk hd

end BDD.GeneralDegree
