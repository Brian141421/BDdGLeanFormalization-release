module

public import BDdGLeanFormalization.GeneralDegree.QuarticUniform.Uniform
public import BDdGLeanFormalization.GeneralDegree.ReplayBatch
public import BDdGLeanFormalization.Geometry.SecantCone

/-! Proposed adapter: the only remaining mathematical input here is exact
finite-band rank coverage. This is scaffold, NOT the completed conjecture. -/
namespace BDD.GeneralDegree

@[expose] public section

/-- Use the already proved cubic and unbounded results without an arbitrary
RuleSoundness instance. Discharge `hfinite` by actual proven rank chunks. -/
theorem classification_of_finite_achieves (K : Type*) [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK)
    (hfinite : ∀ key ∈ finiteKeys, (key.degree,key.height) ≠ (4,4) → AchievesRoot K key)
    (k d r : ℕ) (hk : 3 ≤ k) (hd : 3 ≤ d) :
    fullGenericRank K (k-1) (k+d) r = expectedRank k d r := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  obtain ⟨rect,b54,f,ordinary⟩ :=
    Trivector.Archived.finite_inputs_of_matrix_ranks (K := K) (BDD.Computations.computeOK_iff.mp hc).1
  have normalized (k d : ℕ) (hk : 3 ≤ k) (hd : k ≤ d) :
      fullGenericRank K (k-1) (k+d) r = expectedRank k d r := by
    by_cases h3 : k=3
    · subst k
      simpa [rank_degreeThree, expectedRank, min_eq_left hd] using
        Trivector.classification_of_finite_ranks rect b54 f ordinary
          (3+d) r (by omega)
    by_cases he : (k,d) = (4,4)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact quartic_profile K r
    have hcritical (t : ℕ) (ht : (⟨k,d,t⟩ : RootKey).critical) : AchievesRoot K ⟨k,d,t⟩ :=
      finite_dispatch (P := fun z => (z.degree,z.height) ≠ (4,4) → AchievesRoot K z)
        hfinite (fun z hz _ => UniformRoot.achieves_all_of_computations hc hz)
        ⟨k,d,t⟩ (by change 4 ≤ k; omega) hd ht he
    have hexpected : expectedRank k d r = min (r*tangentSize k d) (capacity k d) := by
      unfold expectedRank
      rw [min_eq_left hd]
      have hh : ¬ (k = 4 ∧ d = 4) := fun h => he (Prod.ext h.1 h.2)
      simp [h3, ← and_assoc, hh]
    rw [hexpected]
    exact ordinary_profile_of_checkpoints K (by omega) (hcritical _ (Or.inl rfl))
      (hcritical _ (Or.inr rfl)) r
  rcases le_total k d with h | h
  · exact normalized k d hk h
  · rw [rank_profile_dual (l := d-1) (by omega), add_comm k d]
    exact (normalized d k hd h).trans (expectedRank_swap d k r)

/-- The final geometric output is the original affine-cone classification.
No global Proj development is needed for this statement. -/
theorem secant_cone_of_finite_achieves (K : Type*) [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK)
    (hfinite : ∀ key ∈ finiteKeys, (key.degree,key.height) ≠ (4,4) → AchievesRoot K key)
    (k d r : ℕ) (hk : 3 ≤ k) (hd : 3 ≤ d) :
    ringKrullDim (BDD.Geometry.secantConeCoordinateRing K (k-1) (k+d) r) =
      expectedRank k d r := by
  rw [BDD.Geometry.secantCone_dimension, classification_of_finite_achieves K hc hfinite k d r hk hd]

/-- The two exceptional quartic keys are handled separately by the profile. -/
def ordinaryFiniteKeys : List RootKey :=
  finiteKeys.filter fun key => decide ((key.degree,key.height) ≠ (4,4))

theorem mem_ordinaryFiniteKeys {key : RootKey} :
    key ∈ ordinaryFiniteKeys ↔ key ∈ finiteKeys ∧ (key.degree,key.height) ≠ (4,4) := by
  simp only [ordinaryFiniteKeys,List.mem_filter,decide_eq_true_eq]

/-- Exact coverage can be checked on separate bounded partitions. Each
partition only needs an inclusion into its own proved chunk. -/
structure CoveredPartition (P : RootKey → Prop) where
  required : List RootKey
  chunk : RankChunk P
  covered : required ⊆ chunk.keys

theorem finite_achieves_of_partition {K : Type*} [Field K]
    (parts : List (CoveredPartition (AchievesRoot K)))
    (hcover : ordinaryFiniteKeys ⊆ parts.flatMap CoveredPartition.required) :
    ∀ key ∈ finiteKeys, (key.degree,key.height) ≠ (4,4) → AchievesRoot K key := by
  intro key hk he
  obtain ⟨part,_,hp⟩ := List.mem_flatMap.mp (hcover (mem_ordinaryFiniteKeys.mpr ⟨hk,he⟩))
  exact part.chunk.sound key (part.covered hp)

/-- Key-level gap of a proposed family of proved chunks. -/
def missingFiniteKeys (proved : List RootKey) : List RootKey :=
  ordinaryFiniteKeys.filter fun key => decide (key ∉ proved)

theorem mem_missingFiniteKeys {proved : List RootKey} {key : RootKey} :
    key ∈ missingFiniteKeys proved ↔ key ∈ ordinaryFiniteKeys ∧ key ∉ proved := by
  simp [missingFiniteKeys]

/-- A new chunk only needs to account for the exact keys absent from the
earlier chunks. -/
theorem finite_achieves_of_chunks {K : Type*} [Field K]
    (chunks : List (RankChunk (AchievesRoot K)))
    (remaining : RankChunk (AchievesRoot K))
    (hcover : missingFiniteKeys (chunks.flatMap RankChunk.keys) ⊆ remaining.keys) :
    ∀ key ∈ finiteKeys, (key.degree,key.height) ≠ (4,4) → AchievesRoot K key := by
  intro key hk he
  by_cases hm : key ∈ chunks.flatMap RankChunk.keys
  · obtain ⟨chunk,_,hc⟩ := List.mem_flatMap.mp hm
    exact chunk.sound key hc
  · exact remaining.sound key (hcover (mem_missingFiniteKeys.mpr
      ⟨mem_ordinaryFiniteKeys.mpr ⟨hk,he⟩,hm⟩))

end
end BDD.GeneralDegree
