module

public import BDdGLeanFormalization.PolynomialFamilies

/-!
# Coordinatewise stationarity for polynomial families
-/

open Module

namespace PolynomialRank.Families

variable {K I σ m c G : Type*} [Field K] [Infinite K] [Fintype m] [Fintype c]
  [Fintype I] [DecidableEq I] (F : Families K I σ m c)

private abbrev HybridSlot (S : Type*) := (S × Bool) ⊕ Unit

private def hybrid {S : Type*} [DecidableEq S] (U : Finset S) (s : S) : HybridSlot S :=
  .inl (s, decide (s ∈ U))

private theorem hybrid_injective {S : Type*} [DecidableEq S] (U : Finset S) :
    Function.Injective (hybrid U) := fun _ _ h => congrArg Prod.fst (Sum.inl.inj h)

private def withTarget {S T : Type*} (e : S → HybridSlot T) : Option S → HybridSlot T :=
  fun u => u.elim (.inr ()) e

private theorem withTarget_injective {S T : Type*} {e : S → HybridSlot T}
    (he : Function.Injective e) (hR : ∀ s, e s ≠ .inr ()) :
    Function.Injective (withTarget e) := by
  intro x y h
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some y => exact (hR y h.symm).elim
  | some x =>
    cases y with
    | none => exact (hR x h).elim
    | some y => exact congrArg some (he h)

private def hybridBoth {S : Type*} [DecidableEq S] (U : Finset S) (s : S) :
    Option S → HybridSlot S := fun u => u.elim (.inl (s, true)) (hybrid U)

private theorem hybridBoth_injective {S : Type*} [DecidableEq S] {U : Finset S} {s : S}
    (hs : s ∉ U) : Function.Injective (hybridBoth U s) := by
  have hn (t : S) : hybrid U t ≠ Sum.inl (s, true) := by
    intro he
    have hp := Sum.inl.inj he
    have ht : t = s := congrArg Prod.fst hp
    subst t
    simpa [hs] using congrArg Prod.snd hp
  intro x y h
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some y => exact (hn y h.symm).elim
  | some x =>
    cases y with
    | none => exact (hn x h).elim
    | some y => exact congrArg some (hybrid_injective U h)

private def newSlots {S : Type*} [DecidableEq S] (s t : S) : Option S :=
  if t = s then none else some t

private theorem hybridBoth_newSlots {S : Type*} [DecidableEq S] (U : Finset S) (s : S) :
    hybridBoth U s ∘ newSlots s = hybrid (insert s U) := by
  funext t
  by_cases h : t = s
  · subst t
    simp [hybridBoth, newSlots, hybrid]
  · simp [hybridBoth, newSlots, hybrid, h]

private theorem hybrid_target_injective {S : Type*} [DecidableEq S] (U : Finset S) :
    Function.Injective (withTarget (hybrid U)) :=
  withTarget_injective (hybrid_injective U) (by intro; simp [hybrid])

private theorem hybridBoth_target_injective {S : Type*} [DecidableEq S] {U : Finset S} {s : S}
    (hs : s ∉ U) : Function.Injective (withTarget (hybridBoth U s)) :=
  withTarget_injective (hybridBoth_injective hs) (by intro t; cases t <;> simp [hybridBoth, hybrid])


/-- Fixed-apex detector hypothesis for the chosen target family. -/
@[expose] public def Detects (ρ : G → (m → K) ≃ₗ[K] (m → K)) (j : I) (threshold : ℕ) : Prop :=
  ∀ A : Submodule K (m → K), InvariantSubmodule.Stable (fun g => (ρ g).toLinearMap) A →
    finrank K A < threshold → ∃ y ∈ F.admissible j, Disjoint A (colSpace (F.matrix j) y)

private theorem generic_single_replacement (d : I → ℕ) (j : I)
    (U : Finset (Slot d)) (s : Slot d) (hs : s ∉ U)
    (hstat : RankGrowth.overlap F.rank j (F.dim j) (RankGrowth.step d s.1) =
      RankGrowth.overlap F.rank j (F.dim j) d) :
    Generic (fun x : HybridSlot (Slot d) × σ → K =>
      F.spanAt (Sigma.fst : Slot d → I) (pull (hybrid U) x) ⊓
        colSpace (F.matrix j) (fun k => x (.inr (), k)) =
      F.spanAt (Sigma.fst : Slot d → I) (pull (hybrid (insert s U)) x) ⊓
        colSpace (F.matrix j) (fun k => x (.inr (), k))) := by
  classical
  let l : Slot d → I := Sigma.fst
  have h₁ := F.generic_overlap_pull l j (withTarget (hybrid U)) (hybrid_target_injective U)
  have h₂ := F.generic_overlap_pull l j (withTarget (hybrid (insert s U)))
    (hybrid_target_injective (insert s U))
  have h₃ := F.generic_overlap_pull (appendLabel l s.1) j (withTarget (hybridBoth U s))
    (hybridBoth_target_injective hs)
  refine ((h₁.and h₂).and h₃).mono fun x ⟨⟨hb, ha⟩, hc⟩ => ?_
  rw [show F.configRank (appendLabel l j) = F.rank (RankGrowth.step d j) from F.configRank_step d j] at hb ha
  rw [show F.configRank (appendLabel (appendLabel l s.1) j) =
        F.rank (RankGrowth.step (RankGrowth.step d s.1) j) from F.configRank_step_twice d s.1 j,
      show F.configRank (appendLabel l s.1) = F.rank (RankGrowth.step d s.1) from
        F.configRank_step d s.1] at hc
  change _ = RankGrowth.overlap F.rank j (F.dim j) d at hb ha
  change _ = RankGrowth.overlap F.rank j (F.dim j) (RankGrowth.step d s.1) at hc
  rw [hstat] at hc
  let C := colSpace (F.matrix j) (fun k => x (.inr (), k))
  let Sb := F.spanAt l (pull (hybrid U) x)
  let Sa := F.spanAt l (pull (hybrid (insert s U)) x)
  let Sc := F.spanAt (appendLabel l s.1) (pull (hybridBoth U s) x)
  have hbc : Sb ≤ Sc := by
    change Sb ≤ F.spanAt (appendLabel l s.1) (pull (hybridBoth U s) x)
    rw [F.spanAt_append]
    exact (le_sup_left : Sb ≤ _)
  have hac : Sa ≤ Sc := by
    have h := F.spanAt_pull_le l (appendLabel l s.1) (newSlots s)
      (by intro t; by_cases he : t = s <;> simp [newSlots, appendLabel, he, l]) (pull (hybridBoth U s) x)
    have he : pull (newSlots s) (pull (hybridBoth U s) x) = pull (hybrid (insert s U)) x := by
      funext a
      exact congrArg (fun u => x (u, a.2)) (congrFun (hybridBoth_newSlots U s) a.1)
    rwa [he] at h
  change finrank K ↥(Sb ⊓ C) = _ at hb
  change finrank K ↥(Sa ⊓ C) = _ at ha
  change finrank K ↥(Sc ⊓ C) = _ at hc
  have hB := Submodule.eq_of_le_of_finrank_le (inf_le_inf_right C hbc) (hc.trans hb.symm).le
  have hA := Submodule.eq_of_le_of_finrank_le (inf_le_inf_right C hac) (hc.trans ha.symm).le
  exact hB.trans hA.symm

private def separatedCoord {S : Type*} :
    HybridSlot S × σ → (S × σ) ⊕ ((S × σ) ⊕ σ)
  | (.inl (s, false), k) => .inl (s, k)
  | (.inl (s, true), k) => .inr (.inl (s, k))
  | (.inr _, k) => .inr (.inr k)

private theorem separatedCoord_injective {S : Type*} :
    Function.Injective (separatedCoord (S := S) (σ := σ)) := by
  let inv : (S × σ) ⊕ ((S × σ) ⊕ σ) → HybridSlot S × σ
    | .inl (s, k) => (.inl (s, false), k)
    | .inr (.inl (s, k)) => (.inl (s, true), k)
    | .inr (.inr k) => (.inr (), k)
  have h : Function.LeftInverse inv separatedCoord := by
    rintro ⟨⟨s, b⟩ | ⟨⟩, k⟩
    · cases b <;> rfl
    · rfl
  exact h.injective

private def Exchange (d : I → ℕ) (j : I)
    (x x' : Slot d × σ → K) (y : σ → K) : Prop :=
  let l : Slot d → I := Sigma.fst
  let C := colSpace (F.matrix j) y
  F.ConfigAdmissible l x ∧ finrank K (F.spanAt l x) = F.rank d ∧ y ∈ F.admissible j ∧
    finrank K ↥(F.spanAt l x ⊓ C) = RankGrowth.overlap F.rank j (F.dim j) d ∧
    F.spanAt l x ⊓ C = F.spanAt l x' ⊓ C

private theorem generic_exchange (d : I → ℕ) (j : I)
    (hstat : ∀ i, 0 < d i →
      RankGrowth.overlap F.rank j (F.dim j) (RankGrowth.step d i) =
        RankGrowth.overlap F.rank j (F.dim j) d) :
    Generic (fun u : (Slot d × σ) ⊕ ((Slot d × σ) ⊕ σ) → K =>
      F.Exchange d j (u ∘ Sum.inl) (u ∘ Sum.inr ∘ Sum.inl) (u ∘ Sum.inr ∘ Sum.inr)) := by
  classical
  let l : Slot d → I := Sigma.fst
  let L (U : Finset (Slot d)) (x : HybridSlot (Slot d) × σ → K) :=
    F.spanAt l (pull (hybrid U) x) ⊓ colSpace (F.matrix j) (fun k => x (.inr (), k))
  have loop (U : Finset (Slot d)) : Generic (fun x => L ∅ x = L U x) := by
    induction U using Finset.induction_on with
    | empty => exact Generic.of_forall (fun _ => rfl)
    | @insert s U hs ih =>
      have he := F.generic_single_replacement d j U s hs (hstat s.1 (Nat.zero_lt_of_lt s.2.isLt))
      exact (ih.and he).mono fun _ ⟨h₀, h₁⟩ => h₀.trans h₁
  have h1 := generic_pull (F.generic_configAdmissible l) (hybrid ∅) (hybrid_injective ∅)
  have h2 := generic_pull (F.generic_configRank l) (hybrid ∅) (hybrid_injective ∅)
  have h3 := (F.generic_admissible j).rename (fun k => ((Sum.inr () : HybridSlot (Slot d)), k))
    (fun _ _ he => congrArg Prod.snd he)
  have h4 := F.generic_overlap_pull l j (withTarget (hybrid ∅)) (hybrid_target_injective ∅)
  have h := ((((h1.and h2).and h3).and h4).and (loop Finset.univ)).rename
    separatedCoord separatedCoord_injective
  refine h.mono fun u ⟨⟨⟨⟨ha, hr⟩, hy⟩, hi⟩, he⟩ => ?_
  let x := u ∘ separatedCoord
  have hOld : pull (hybrid ∅) x = u ∘ Sum.inl := by
    funext a
    simp [pull, hybrid, x, separatedCoord]
  have hNew : pull (hybrid Finset.univ) x = u ∘ Sum.inr ∘ Sum.inl := by
    funext a
    simp [pull, hybrid, x, separatedCoord]
  have hY : (fun k => x (.inr (), k)) = u ∘ Sum.inr ∘ Sum.inr := rfl
  change F.ConfigAdmissible l (pull (hybrid ∅) x) at ha
  change finrank K (F.spanAt l (pull (hybrid ∅) x)) = F.rank d at hr
  change (fun k => x (.inr (), k)) ∈ F.admissible j at hy
  rw [show F.configRank (appendLabel l j) = F.rank (RankGrowth.step d j) from F.configRank_step d j] at hi
  change finrank K ↥(L ∅ x) = RankGrowth.overlap F.rank j (F.dim j) d at hi
  change L ∅ x = L Finset.univ x at he
  simp only [L, hOld, hNew, hY] at hi he
  rw [hOld] at ha hr
  rw [hY] at hy
  exact ⟨ha, hr, hy, hi, he⟩

/-- Positive, coordinatewise stationary overlap forces the rank to reach the detector threshold.
The proof uses independently parameterized single-slot replacements and a fixed old-tuple fiber. -/
public theorem stationarity (ρ : G → (m → K) ≃ₗ[K] (m → K))
    (hρ : F.StableImages ρ) (j : I) (threshold : ℕ) (hD : F.Detects ρ j threshold) :
    RankGrowth.StationaryThreshold F.rank (RankGrowth.overlap F.rank j (F.dim j)) threshold := by
  intro d hpos hstat
  let l : Slot d → I := Sigma.fst
  let A := F.apex l
  obtain ⟨x₀, hFiber⟩ := (F.generic_exchange d j hstat).exists_fixed_fibers
  have hMeet : Generic (fun y => y ∈ F.admissible j ∧
      finrank K ↥(A ⊓ colSpace (F.matrix j) y) = RankGrowth.overlap F.rank j (F.dim j) d) := by
    refine hFiber.mono fun y hy => ?_
    have hx : Generic (fun x' => F.Exchange d j x₀ x' y) := by
      exact hy.mono fun x' h => h
    obtain ⟨x', ha, hr, hy', hdim, _⟩ := hx.exists
    let C := colSpace (F.matrix j) y
    let U := F.spanAt l x₀ ⊓ C
    have hU : U ≤ A := F.le_apex_of_generic l U (hx.mono fun z hz => by
      obtain ⟨_, _, _, _, he⟩ := hz
      change U = F.spanAt l z ⊓ C at he
      rw [he]
      exact inf_le_left)
    have hEq : A ⊓ C = U :=
      (inf_le_inf_right _ (F.apex_le l ha hr)).antisymm (le_inf hU inf_le_right)
    exact ⟨hy', hEq ▸ hdim⟩
  by_contra! hsmall
  have ha := (F.finrank_apex_le l).trans_lt hsmall
  obtain ⟨y, hy, hdis⟩ := hD A (F.apex_stable ρ hρ l) ha
  obtain ⟨z, hz, hzmax⟩ := exists_admissible_maxRank (F.matrix j) (F.generic_admissible j)
  have hymax : ((F.matrix j).map (MvPolynomial.eval y)).rank = maxRank (F.matrix j) := by
    rw [← finrank_colSpace, F.finrank_piece j y hy, ← hzmax, ← finrank_colSpace,
      F.finrank_piece j z hz]
  obtain ⟨_, ⟨_, hover⟩, hzero⟩ :=
    (hMeet.and (generic_disjoint_of_disjoint (F.matrix j) A hymax hdis)).exists
  rw [hzero.eq_bot, finrank_bot] at hover
  omega

/-- The polynomial-family certified extension theorem with the last-step cutoff. -/
public theorem certified_extension (ρ : G → (m → K) ≃ₗ[K] (m → K))
    (hρ : F.StableImages ρ) (j : I) {m₀ P R t : ℕ}
    (hD : F.Detects ρ j m₀) (d : I → ℕ) (J : Set I) (hj : j ∈ J)
    (hp : 0 < F.dim j) (hJ : ∀ i, 0 < d i → i ∈ J) (hP : ∀ i ∈ J, F.dim i ≤ P)
    (hR : R ≤ F.rank d) (ht : 0 < t)
    (hcut : R + (t - 1) * F.dim j + P * (F.dim j - 1) < m₀) :
    R + t * F.dim j ≤ F.rank (d + Pi.single j t) :=
  RankGrowth.le_rank_add_of_certified_bound F.rank_mono (F.overlap_mono j)
    (F.stationarity ρ hρ j m₀ hD) (hp.trans_le (hP j hj)) d J hj hJ
    (fun e _ i hi => (F.rank_step_le e i).trans (Nat.add_le_add_left (hP i hi) _)) hR ht hcut

/-- For an exact prefix rank, the certified extension meets the nominal upper bound. -/
public theorem certified_extension_exact (ρ : G → (m → K) ≃ₗ[K] (m → K))
    (hρ : F.StableImages ρ) (j : I) {m₀ P t : ℕ}
    (hD : F.Detects ρ j m₀) (d : I → ℕ) (J : Set I) (hj : j ∈ J)
    (hp : 0 < F.dim j) (hJ : ∀ i, 0 < d i → i ∈ J) (hP : ∀ i ∈ J, F.dim i ≤ P)
    (ht : 0 < t) (hcut : F.rank d + (t - 1) * F.dim j + P * (F.dim j - 1) < m₀) :
    F.rank (d + Pi.single j t) = F.rank d + t * F.dim j :=
  (RankGrowth.rank_add_le F.rank_step_le d j t).antisymm
    (F.certified_extension ρ hρ j hD d J hj hp hJ hP le_rfl ht hcut)

/-- Generic marginal ranks decrease when the multiplicities increase. -/
public theorem marginal_antitone (d e : I → ℕ) (hde : d ≤ e) (i : I) :
    F.rank (RankGrowth.step e i) - F.rank e ≤ F.rank (RankGrowth.step d i) - F.rank d := by
  have ha := F.overlap_mono i hde
  change F.rank d + F.dim i - F.rank (RankGrowth.step d i) ≤
    F.rank e + F.dim i - F.rank (RankGrowth.step e i) at ha
  have hd := F.rank_step_le d i
  have he := F.rank_step_le e i
  have hd' := F.rank_mono (RankGrowth.le_step d i)
  have he' := F.rank_mono (RankGrowth.le_step e i)
  omega

/-- Growth with a bound on the starting marginal ranks of the active directions. -/
public theorem growth_of_marginal_bound (ρ : G → (m → K) ≃ₗ[K] (m → K))
    (hρ : F.StableImages ρ) (j : I) {m₀ P : ℕ} (hD : F.Detects ρ j m₀) (d : I → ℕ)
    (hP : ∀ i, 0 < d i → F.rank (RankGrowth.step d i) - F.rank d ≤ P)
    (ha : 0 < RankGrowth.overlap F.rank j (F.dim j) d) :
    m₀ ≤ F.rank d + P * (F.dim j - RankGrowth.overlap F.rank j (F.dim j) d) := by
  refine RankGrowth.le_rank_add_mul_of_diminishing_returns F.rank_mono (F.overlap_mono j)
    (fun e => ?_) (F.stationarity ρ hρ j m₀ hD) F.marginal_antitone d hP ha
  have h := F.rank_mono (RankGrowth.le_step e j)
  unfold RankGrowth.overlap
  omega

/-- Nominal dimensions of the active labels give a uniform growth bound. -/
public theorem quantitative_growth (ρ : G → (m → K) ≃ₗ[K] (m → K))
    (hρ : F.StableImages ρ) (j : I) {m₀ P : ℕ} (hD : F.Detects ρ j m₀) (d : I → ℕ)
    (hP : ∀ i, 0 < d i → F.dim i ≤ P)
    (ha : 0 < RankGrowth.overlap F.rank j (F.dim j) d) :
    m₀ ≤ F.rank d + P * (F.dim j - RankGrowth.overlap F.rank j (F.dim j) d) := by
  apply F.growth_of_marginal_bound ρ hρ j hD d _ ha
  intro i hi
  have hs := F.rank_step_le d i
  have hb := hP i hi
  omega

omit [Fintype I] [DecidableEq I] [Fintype m] [Fintype c] in
/-- In an irreducible representation every admissible target detects invariant subspaces
below the ambient dimension. -/
public theorem detects_of_irreducible (ρ : G → (m → K) ≃ₗ[K] (m → K)) (j : I)
    (hirr : ∀ A : Submodule K (m → K), InvariantSubmodule.Stable (fun g => (ρ g).toLinearMap) A →
      A = ⊥ ∨ A = ⊤) : F.Detects ρ j (finrank K (m → K)) := by
  intro A hA hdim
  obtain ⟨y, hy⟩ := (F.generic_admissible j).exists
  rcases hirr A hA with hbot | htop
  · exact ⟨y, hy, by simp [hbot]⟩
  · rw [htop, finrank_top] at hdim
    exact (lt_irrefl _ hdim).elim

/-- An ordered sequence of cutoffs gives the rectangular rank criterion for polynomial families. -/
public theorem rectangular (ρ : G → (m → K) ≃ₗ[K] (m → K))
    (hρ : F.StableImages ρ) {P n : ℕ} (hP : 1 ≤ P) (hbound : ∀ i, F.dim i ≤ P)
    (label : ℕ → I) (count threshold : ℕ → ℕ)
    (hD : ∀ k < n, F.Detects ρ (label k) (threshold k))
    (hcut : ∀ k < n, 0 < count k → RankGrowth.prefixDimension label count F.dim k +
      (count k - 1) * F.dim (label k) + P * (F.dim (label k) - 1) < threshold k) :
    F.rank (RankGrowth.prefixCounts label count n) = RankGrowth.prefixDimension label count F.dim n :=
  RankGrowth.rank_eq_prefixDimension F.rank_mono F.rank_zero hP hbound F.rank_step_le
    label count threshold (fun k _ => F.overlap_mono (label k))
    (fun k hk => F.stationarity ρ hρ (label k) (threshold k) (hD k hk)) hcut

/-- A fixed-background dimension shifts the quotient rank and threshold by the same amount.
The input certificate may be smaller than the background dimension. -/
public theorem certified_extension_with_background (ρ : G → (m → K) ≃ₗ[K] (m → K))
    (hρ : F.StableImages ρ) (j : I) {m₀ P R t B : ℕ}
    (hD : F.Detects ρ j m₀) (d : I → ℕ) (J : Set I) (hj : j ∈ J)
    (hp : 0 < F.dim j) (hJ : ∀ i, 0 < d i → i ∈ J) (hP : ∀ i ∈ J, F.dim i ≤ P)
    (hR : R ≤ B + F.rank d) (ht : 0 < t)
    (hcut : R + (t - 1) * F.dim j + P * (F.dim j - 1) < B + m₀) :
    R + t * F.dim j ≤ B + F.rank (d + Pi.single j t) := by
  let f := fun e => B + F.rank e
  have heq : RankGrowth.overlap f j (F.dim j) = RankGrowth.overlap F.rank j (F.dim j) :=
    RankGrowth.overlap_add_const _ _ _ _
  have hs : RankGrowth.StationaryThreshold f (RankGrowth.overlap f j (F.dim j)) (B + m₀) := by
    rw [heq]
    exact (F.stationarity ρ hρ j m₀ hD).add_const B
  apply RankGrowth.le_rank_add_of_certified_bound (f := f) (fun _ _ he => Nat.add_le_add_left (F.rank_mono he) B)
    (heq.symm ▸ F.overlap_mono j) hs (hp.trans_le (hP j hj)) d J hj hJ _ hR ht hcut
  intro e _ i hi
  have h := (F.rank_step_le e i).trans (Nat.add_le_add_left (hP i hi) (F.rank e))
  change B + F.rank (RankGrowth.step e i) ≤ B + F.rank e + P
  omega

end PolynomialRank.Families
