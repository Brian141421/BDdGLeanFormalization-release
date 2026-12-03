module

public import BDdGLeanFormalization.Rank.Nested

/-! # A reference rank checker for successive sign orbits -/

open Module Set

namespace RankCertificate

@[expose] public section

variable {K ι β : Type*} [Field K]

/-- Project each generator to each character occurring among the rows.
Duplicate characters give duplicate columns and have no effect on the span. -/
def projectedColumns [Fintype β] [DecidableEq β] (rows : List ι)
    (w : ι → β → Bool) (xs : List (ι → K)) : List (ι → K) :=
  (rows.map w).eraseDups.flatMap fun c => xs.map (blockProject w c)

/-- Projected columns generate exactly the span of the expanded orbit. -/
theorem columnSpan_projectedColumns [Fintype β] [DecidableEq β]
    (rows : List ι) (hrows : ∀ i, i ∈ rows) (w : ι → β → Bool) (h₂ : (2 : K) ≠ 0)
    (xs : List (ι → K)) :
    columnSpan (projectedColumns rows w xs) = orbitSpan w Finset.univ xs.get := by
  classical
  let S := columnSpan (projectedColumns rows w xs)
  have base (j : Fin xs.length) : xs.get j ∈ orbitSpan w Finset.univ xs.get := by
    apply Submodule.subset_span
    refine ⟨∅, Finset.empty_subset _, j, ?_⟩
    funext i
    change (∏ t ∈ (∅ : Finset β), if w i t then (-1 : K) else 1) * xs.get j i = _
    rw [Finset.prod_empty, one_mul]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro y hy
    obtain ⟨c, _, hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    exact stable_orbitSpan w h₂ xs.get c _ (base ⟨j, hj⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨g, _, j, rfl⟩
    have hc (c : β → Bool) : blockProject w c (xs.get j) ∈ S := by
      by_cases hex : ∃ i, w i = c
      · obtain ⟨i, rfl⟩ := hex
        apply Submodule.subset_span
        apply List.mem_flatMap.mpr
        refine ⟨w i, List.mem_eraseDups.mpr (List.mem_map.mpr ⟨i, hrows i, rfl⟩), ?_⟩
        exact List.mem_map.mpr ⟨xs.get j, List.get_mem _ _, rfl⟩
      · have hz : blockProject w c (xs.get j) = 0 := by
          funext i
          exact ite_eq_right (fun hi => hex ⟨i, hi⟩)
        rw [hz]
        exact S.zero_mem
    have he : (∑ c : β → Bool, (∏ t ∈ g, if c t then (-1 : K) else 1) •
        blockProject w c (xs.get j)) = signAction w g (xs.get j) := by
      funext i
      rw [Finset.sum_apply, Finset.sum_eq_single (w i)]
      · change _ * (if w i = w i then xs.get j i else 0) = _
        simp [signAction]
      · intro c _ hc
        change _ * (if w i = c then xs.get j i else 0) = 0
        rw [ite_eq_right (Ne.symm hc), mul_zero]
      · simp
    rw [← he]
    exact S.sum_mem fun c _ => S.smul_mem _ (hc c)

/-- The cumulative rank and an exact residual map. The codomain retains the
original row type, which keeps the reference implementation simple. -/
structure RankState (K ι : Type*) [Field K] where
  rank : ℕ
  residual : (ι → K) →ₗ[K] (ι → K)

def RankState.empty : RankState K ι := ⟨0, LinearMap.id⟩

def RankState.add [DecidableEq K] (out : RankState K ι) (rows : List ι)
    (xs : List (ι → K)) : RankState K ι :=
  let next := eliminate rows (xs.map out.residual)
  ⟨out.rank + next.pivots.length, next.residual.comp out.residual⟩

theorem RankState.add_sound [Finite ι] [DecidableEq K] (out : RankState K ι)
    (rows : List ι) (hrows : ∀ i, i ∈ rows) (xs : List (ι → K))
    (S : Submodule K (ι → K)) (hker : out.residual.ker = S) (hrank : out.rank = finrank K S) :
    (out.add rows xs).residual.ker = S ⊔ columnSpan xs ∧
      (out.add rows xs).rank = finrank K ↥(S ⊔ columnSpan xs) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let next := eliminate rows (xs.map out.residual)
  have h := eliminate_sound rows hrows (xs.map out.residual)
  have hk : next.residual.ker = (columnSpan xs).map out.residual :=
    h.ker_eq.trans (columnSpan_map _ _)
  constructor
  · change (next.residual.comp out.residual).ker = _
    rw [ker_comp_of_ker_eq_map _ _ _ hk, hker]
  · change out.rank + next.pivots.length = _
    rw [hrank, h.rank_eq, columnSpan_map, ← hker, finrank_sup_eq_of_ker]

/-- A seed in the abstract checker consists of its active sign bits and its generator columns. -/
structure Stage (K ι β : Type*) where
  bits : Finset β
  columns : List (ι → K)

/-- The intended orbit at a stage uses every subset of its active bits. -/
def Stage.span (w : ι → β → Bool) (s : Stage K ι β) : Submodule K (ι → K) :=
  orbitSpan (fun i (t : {t // t ∈ s.bits}) => w i t.val) Finset.univ s.columns.get

def Stage.projected [DecidableEq β] (rows : List ι) (w : ι → β → Bool)
    (s : Stage K ι β) : List (ι → K) :=
  projectedColumns rows (fun i (t : {t // t ∈ s.bits}) => w i t.val) s.columns

theorem Stage.projected_span [DecidableEq β] (rows : List ι) (hrows : ∀ i, i ∈ rows)
    (w : ι → β → Bool) (h₂ : (2 : K) ≠ 0) (s : Stage K ι β) :
    columnSpan (s.projected rows w) = s.span w :=
  columnSpan_projectedColumns rows hrows _ h₂ s.columns

def runStages [DecidableEq β] [DecidableEq K] (rows : List ι) (w : ι → β → Bool)
    (cert : List (Stage K ι β)) (start : RankState K ι) : RankState K ι :=
  cert.foldl (fun out s => out.add rows (s.projected rows w)) start

def accumulated (w : ι → β → Bool) (cert : List (Stage K ι β))
    (start : Submodule K (ι → K)) : Submodule K (ι → K) :=
  cert.foldl (fun S s => S ⊔ s.span w) start

theorem runStages_sound [Finite ι] [DecidableEq β] [DecidableEq K]
    (rows : List ι) (hrows : ∀ i, i ∈ rows) (w : ι → β → Bool) (h₂ : (2 : K) ≠ 0)
    (cert : List (Stage K ι β)) (start : RankState K ι) (S : Submodule K (ι → K))
    (hk : start.residual.ker = S) (hr : start.rank = finrank K S) :
    (runStages rows w cert start).residual.ker = accumulated w cert S ∧
      (runStages rows w cert start).rank = finrank K (accumulated w cert S) := by
  induction cert generalizing start S with
  | nil => exact ⟨hk, hr⟩
  | cons s rest ih =>
    have hs := start.add_sound rows hrows (s.projected rows w) S hk hr
    rw [Stage.projected_span rows hrows w h₂] at hs
    exact ih _ _ hs.1 hs.2

/-- The number of frames contributed by the stages, with orbit multiplicity. -/
def pointCount (cert : List (Stage K ι β)) : ℕ :=
  (cert.map (fun s => 2 ^ s.bits.card)).sum

/-- Check nesting, exact prefix-boundary point counts, and both rank targets.
The abstract input is a list of generator columns per seed. -/
def checkStages [DecidableEq β] [DecidableEq K] (rows : List ι) (w : ι → β → Bool)
    (cert : List (Stage K ι β)) (prefixLen lo hi lower upper : ℕ) : Bool :=
  decide (prefixLen ≤ cert.length) &&
  (cert.zip cert.tail).all (fun p => decide (p.2.bits ⊆ p.1.bits)) &&
  decide (pointCount (cert.take prefixLen) = lo ∧ pointCount cert = hi) &&
  decide ((runStages rows w (cert.take prefixLen) RankState.empty).rank = lower) &&
  decide ((runStages rows w cert RankState.empty).rank = upper)

theorem checkStages_sound [Finite ι] [DecidableEq β] [DecidableEq K]
    (rows : List ι) (hrows : ∀ i, i ∈ rows) (w : ι → β → Bool) (h₂ : (2 : K) ≠ 0)
    (cert : List (Stage K ι β)) (prefixLen lo hi lower upper : ℕ)
    (h : checkStages rows w cert prefixLen lo hi lower upper = true) :
    (pointCount (cert.take prefixLen) = lo ∧ pointCount cert = hi) ∧
      finrank K (accumulated w (cert.take prefixLen) ⊥) = lower ∧
      finrank K (accumulated w cert ⊥) = upper := by
  simp only [checkStages, Bool.and_eq_true, decide_eq_true_eq] at h
  have sound (cs : List (Stage K ι β)) :=
    (runStages_sound rows hrows w h₂ cs RankState.empty ⊥
      LinearMap.ker_id (by simp [RankState.empty])).2
  exact ⟨h.1.1.2, (sound _).symm.trans h.1.2, (sound _).symm.trans h.2⟩

theorem Stage.span_eq [DecidableEq β] (w : ι → β → Bool) (s : Stage K ι β) :
    s.span w = orbitSpan w s.bits s.columns.get := by
  unfold Stage.span orbitSpan
  congr 1
  ext x
  constructor
  · rintro ⟨g, _, j, rfl⟩
    refine ⟨g.map (Function.Embedding.subtype _),
      fun _ h => Finset.property_of_mem_map_subtype g h, j, ?_⟩
    funext i
    simp only [signAction, Finset.prod_map]; rfl
  · rintro ⟨g, hg, j, rfl⟩
    refine ⟨g.subtype (· ∈ s.bits), Finset.subset_univ _, j, ?_⟩
    funext i
    have he := Finset.subtype_map_of_mem hg
    have hh : (∏ t ∈ g.subtype (· ∈ s.bits), if w i t.val then (-1 : K) else 1) =
        ∏ t ∈ g, if w i t then (-1 : K) else 1 := by
      conv_rhs => rw [← he, Finset.prod_map]
      rfl
    exact congrArg (fun a : K => a * s.columns.get j i) hh

/-- Each earlier orbit remains invariant under a bit of the current subgroup,
provided that bit was enabled at every earlier stage. -/
theorem accumulated_bitSign [DecidableEq β] (w : ι → β → Bool) (t : β)
    (cert : List (Stage K ι β)) (hbits : ∀ s ∈ cert, t ∈ s.bits)
    (S : Submodule K (ι → K)) (hS : ∀ x ∈ S, bitSign w t x ∈ S) :
    ∀ x ∈ accumulated w cert S, bitSign w t x ∈ accumulated w cert S := by
  induction cert generalizing S with
  | nil => exact hS
  | cons s rest ih =>
    apply ih (fun a ha => hbits a (List.mem_cons_of_mem _ ha))
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add]
    apply Submodule.add_mem_sup (hS _ hy)
    rw [Stage.span_eq w s] at hz ⊢
    exact bitSign_mem_orbitSpan w s.bits s.columns.get (hbits s (by simp)) hz

theorem accumulated_stable_at [DecidableEq β] (w : ι → β → Bool) (bits : Finset β)
    (h₂ : (2 : K) ≠ 0) (cert : List (Stage K ι β)) (hbits : ∀ s ∈ cert, bits ⊆ s.bits) :
    let w' := fun i (t : {t // t ∈ bits}) => w i t.val
    ∀ c x, x ∈ accumulated w cert ⊥ → blockProject w' c x ∈ accumulated w cert ⊥ := by
  intro w'
  apply stable_blocks_of_bitSign w' h₂
  intro t
  apply accumulated_bitSign w t.val cert (fun s hs => hbits s hs t.property)
  intro x hx
  have h : x = 0 := hx
  simp [h]

end

end RankCertificate
