module

public import BDdGLeanFormalization.GeneralDegree.PrimitiveRoots
public import BDdGLeanFormalization.GeneralDegree.Duality
public import BDdGLeanFormalization.Geometry.QuarticDominance
public import BDdGLeanFormalization.Trivector.FiniteClassification
public import BDdGLeanFormalization.Rank.Historical.Gr4_9
public import BDdGLeanFormalization.Rank.Historical.Gr5_10

/-! # Conditional assembly of the general tangent-rank profile -/

namespace BDD.GeneralDegree

@[expose] public section

/-- The conjectured affine rank, including all four exceptions. -/
def expectedRank (k d r : ℕ) : ℕ :=
  if min k d = 3 then Trivector.expectedRank (k+d) r
  else if k = 4 ∧ d = 4 ∧ r = 3 then 50
  else if k = 4 ∧ d = 4 ∧ r = 4 then 64
  else min (r*tangentSize k d) (capacity k d)

theorem expectedRank_swap (k d r : ℕ) : expectedRank k d r = expectedRank d k r := by
  have he : capacity k d = capacity d k := by
    unfold capacity
    exact Nat.choose_symm_add.trans (by rw [add_comm k d])
  have ht : tangentSize k d = tangentSize d k := by simp [tangentSize, mul_comm]
  unfold expectedRank
  rw [min_comm d k, add_comm d k, ← he, ← ht]
  by_cases h : min k d = 3
  · simp [h]
  · by_cases hk : k=4 <;> by_cases hd : d=4 <;> simp [h,hk,hd]

variable (K : Type*) [Field K]

/-- The critical rank obligation of an ordinary root is a lower bound on the
maximum over plane frames. -/
def AchievesRoot (key : RootKey) : Prop :=
  min key.ambient key.nominal ≤ fullGenericRank K (key.degree-1) (key.degree+key.height) key.order

/-- Exact key-level provenance for the finite dispatch. -/
def CoversFiniteBand (direct : List RootKey) (records : List RootRecord)
    (mixedInputs : List MixedState) : Prop :=
  ∀ key ∈ finiteKeys, (key.degree,key.height) ≠ (4,4) →
    key ∈ direct ∨ ∃ z ∈ records, z.check key mixedInputs = true

theorem ordinary_profile_of_checkpoints {k d : ℕ} (hk : 1 ≤ k)
    (hlo : AchievesRoot K ⟨k,d,floorOrder k d⟩)
    (hhi : AchievesRoot K ⟨k,d,ceilOrder k d⟩) (r : ℕ) :
    fullGenericRank K (k-1) (k+d) r = min (r*tangentSize k d) (capacity k d) := by
  let f := fullGenericRank K (k-1) (k+d)
  have he : k-1+1 = k := by omega
  have hh : k+d-(k-1+1) = d := by omega
  have hn : k-1+1 ≤ k+d := by omega
  have hu (t : ℕ) : f t ≤ min (t*tangentSize k d) (capacity k d) := by
    simpa [f,he,hh,capacity] using rank_profile_upper (K := K) hn t
  have hg (a b : ℕ) (hab : a ≤ b) : f b ≤ f a+(b-a)*tangentSize k d := by
    simpa [f,he,hh] using rank_profile_growth (K := K) hn hab
  have hD : 0 < tangentSize k d := Nat.succ_pos _
  have hfloor : floorOrder k d * tangentSize k d ≤ capacity k d :=
    Nat.div_mul_le_self _ _
  have hceil : capacity k d ≤ ceilOrder k d * tangentSize k d := by
    have h := Nat.lt_mul_div_succ (capacity k d+tangentSize k d-1) hD
    change capacity k d+tangentSize k d-1 <
      tangentSize k d*(ceilOrder k d+1) at h
    rw [Nat.mul_add, mul_one, mul_comm (tangentSize k d) (ceilOrder k d)] at h
    omega
  change min (capacity k d) (floorOrder k d*tangentSize k d) ≤ f (floorOrder k d) at hlo
  change min (capacity k d) (ceilOrder k d*tangentSize k d) ≤ f (ceilOrder k d) at hhi
  rw [min_eq_right hfloor] at hlo
  rw [min_eq_left hceil] at hhi
  exact RankCertificate.critical_rank_profile f hD (rank_profile_monotone _ _) hu hg
    (hlo.antisymm' ((hu _).trans (min_le_left _ _)))
    (hhi.antisymm' ((hu _).trans (min_le_right _ _))) r

theorem quartic_rank_two [CharZero K] : fullGenericRank K 3 8 2 = 34 :=
  le_antisymm ((rank_profile_upper (p := 3) (by decide : 3+1 ≤ 8) 2).trans (by decide))
    (quartic_witness_2 K)

theorem quartic_rank_five [CharZero K] : fullGenericRank K 3 8 5 = 70 :=
  le_antisymm ((rank_profile_upper (p := 3) (by decide : 3+1 ≤ 8) 5).trans (by decide))
    (quartic_witness_5 K)

theorem quartic_profile [CharZero K] (r : ℕ) :
    fullGenericRank K 3 8 r = expectedRank 4 4 r := by
  have hu (r : ℕ) : fullGenericRank K 3 8 r ≤ min (r*17) 70 :=
    rank_profile_upper (p := 3) (by decide : 3+1 ≤ 8) r
  by_cases hle : r ≤ 2
  · have h := rank_profile_growth (K := K) (p := 3) (by decide : 3+1 ≤ 8) hle
    rw [quartic_rank_two K] at h
    change 34 ≤ fullGenericRank K 3 8 r+(2-r)*17 at h
    have he : expectedRank 4 4 r = r*17 := by
      norm_num [expectedRank, show r ≠ 3 by omega, show r ≠ 4 by omega, capacity, tangentSize, Nat.choose]
      omega
    rw [he]
    exact (le_antisymm ((hu r).trans (min_le_left _ _)) (by omega))
  by_cases hr3 : r = 3
  · subst r
    exact quartic_rank_three K
  by_cases hr4 : r = 4
  · subst r
    exact quartic_rank_four K
  have h := rank_profile_monotone (K := K) 3 8 (show 5 ≤ r by omega)
  rw [quartic_rank_five K] at h
  have he : expectedRank 4 4 r = 70 := by
    norm_num [expectedRank, hr3, hr4, capacity, tangentSize, Nat.choose]
    omega
  rw [he]
  exact le_antisymm ((hu r).trans (min_le_right _ _)) h

/-- The two historical binary witnesses supply both ordinary critical orders of Gr(5,10). -/
theorem gr5_10_profile [CharZero K] (r : ℕ) :
    fullGenericRank K 4 10 r = min (26*r) 252 := by
  simpa [tangentSize, capacity, Nat.choose, Nat.mul_comm] using
    ordinary_profile_of_checkpoints K (k := 5) (d := 5) (by decide)
      (Gr5_10.Order9.rank_lower K) (Gr5_10.Order10.rank_lower K) r

/-- The archived degree-four root at coincident critical orders. -/
theorem gr49_critical [CharZero K] : AchievesRoot K ⟨4,5,6⟩ :=
  Gr4_9.rank_lower K

/-- Over characteristic zero the verified order-six witness gives the
entire affine tangent-rank profile of Gr(4,9). -/
theorem gr49_profile [CharZero K] (r : ℕ) :
    fullGenericRank K 3 9 r = min (r*21) 126 :=
  ordinary_profile_of_checkpoints K (k := 4) (d := 5) (by decide)
    (gr49_critical K) (gr49_critical K) r

theorem provedDirectKeys_sound [CharZero K] {key : RootKey} (h : key ∈ provedDirectKeys) :
    AchievesRoot K key := by
  simp only [provedDirectKeys, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact Gr5_10.Order9.rank_lower K
  · exact Gr5_10.Order10.rank_lower K
  · exact gr49_critical K

/-- Classification from degree-three data, local replay rules, a finite cover, and the uniform-range theorem. -/
theorem classification_of_replay [Infinite K] [CharZero K]
    {mixed : MixedState → Prop} {right : MixedState → InternalStep → RightSystem → Prop}
    (rules : RuleSoundness mixed (AchievesRoot K) right)
    {direct : List RootKey} {records : List RootRecord} {mixedInputs : List MixedState}
    (cover : CoversFiniteBand direct records mixedInputs)
    (directRanks : ∀ key ∈ direct, key ∉ provedDirectKeys → AchievesRoot K key)
    (mixedRanks : ∀ s ∈ mixedInputs, mixed s)
    (uniform : ∀ key, InUniformRange key → AchievesRoot K key)
    (cubicRect : ∀ d, 4 ≤ d → d ≤ 5 → Trivector.Rect K d)
    (cubicB54 : Trivector.B K 54)
    (cubicF : ∀ n, 31 ≤ n → n ≤ 57 → ∀ e, Trivector.F K n e)
    (cubicOrdinary : ∀ n, 14 ≤ n → n ≤ 43 → Trivector.OrdinaryCheckpoints K n)
    (k d r : ℕ) (hk : 3 ≤ k) (hd : 3 ≤ d) :
    fullGenericRank K (k-1) (k+d) r = expectedRank k d r := by
  have normalized (k d : ℕ) (hk : 3 ≤ k) (hd : k ≤ d) :
      fullGenericRank K (k-1) (k+d) r = expectedRank k d r := by
    by_cases hc : k=3
    · subst k
      simpa [rank_degreeThree, expectedRank, min_eq_left hd] using
        Trivector.classification_of_finite_ranks cubicRect cubicB54 cubicF cubicOrdinary
          (3+d) r (by omega)
    by_cases he : (k,d) = (4,4)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact quartic_profile K r
    have hcritical (t : ℕ) (ht : (⟨k,d,t⟩ : RootKey).critical) : AchievesRoot K ⟨k,d,t⟩ :=
      finite_dispatch (P := fun z => (z.degree,z.height) ≠ (4,4) → AchievesRoot K z)
        (fun z hz hne => by
        rcases cover z hz hne with h | ⟨record,_,h⟩
        · by_cases hz : z ∈ provedDirectKeys
          · exact provedDirectKeys_sound K hz
          · exact directRanks z h hz
        · exact RootRecord.sound rules mixedRanks h)
        (fun z hz _ => uniform z hz) ⟨k,d,t⟩ (by change 4 ≤ k; omega) hd ht he
    have hexpected : expectedRank k d r = min (r*tangentSize k d) (capacity k d) := by
      unfold expectedRank
      rw [min_eq_left hd]
      have hh : ¬ (k = 4 ∧ d = 4) := fun h => he (Prod.ext h.1 h.2)
      simp [hc, ← and_assoc, hh]
    rw [hexpected]
    exact ordinary_profile_of_checkpoints K (by omega) (hcritical _ (Or.inl rfl))
      (hcritical _ (Or.inr rfl)) r
  rcases le_total k d with h | h
  · exact normalized k d hk h
  · rw [rank_profile_dual (l := d-1) (by omega), add_comm k d]
    exact (normalized d k hd h).trans (expectedRank_swap d k r)

end

end BDD.GeneralDegree
