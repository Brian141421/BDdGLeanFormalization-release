module

public import BDdGLeanFormalization.Rank.CharacterBlocks
public import BDdGLeanFormalization.Rank.Elimination

/-! # Block coarsening and successive rank certificates -/

open Module Set

namespace RankCertificate

@[expose] public section

variable {K ι C D : Type*} [Field K] [DecidableEq C] [DecidableEq D]

/-- Restrict a coarse vector to a fine block inside it. -/
def restrictFine (w : ι → C) (f : C → D) {d : D} (c : {c // f c = d}) :
    ({i // f (w i) = d} → K) →ₗ[K] ({i // w i = c.val} → K) :=
  LinearMap.funLeft K K (fun i => ⟨i.val, (congrArg f i.property).trans c.property⟩)

theorem mem_coarseBlock_iff [Fintype C]
    (w : ι → C) (f : C → D) (S : Submodule K (ι → K))
    (hS : ∀ c x, x ∈ S → blockProject w c x ∈ S) (d : D)
    (y : {i // f (w i) = d} → K) :
    y ∈ S.map (restrictBlock (f ∘ w) d) ↔
      ∀ c : {c // f c = d}, restrictFine w f c y ∈ S.map (restrictBlock w c.val) := by
  constructor
  · rintro ⟨x, hx, rfl⟩ c
    exact ⟨x, hx, rfl⟩
  · intro hy
    let x : ι → K := fun i => if h : f (w i) = d then y ⟨i, h⟩ else 0
    refine ⟨x, (mem_iff_blocks w S hS _).mpr ?_, ?_⟩
    · intro c
      by_cases hc : f c = d
      · have he : restrictBlock w c x = restrictFine w f ⟨c, hc⟩ y := by
          funext i
          have hi := (congrArg f i.property).trans hc
          change (if h : f (w i.val) = d then y ⟨i.val, h⟩ else 0) = _
          rw [dite_eq_left hi]
          rfl
        rw [he]
        exact hy ⟨c, hc⟩
      · have he : restrictBlock w c x = 0 := by
          funext i
          change (if h : f (w i.val) = d then y ⟨i.val, h⟩ else 0) = 0
          exact dite_eq_right (fun h => hc ((congrArg f i.property).symm.trans h))
        rw [he]
        exact Submodule.zero_mem _
    · funext i
      change (if h : f (w i.val) = d then y ⟨i.val, h⟩ else 0) = y i
      exact dite_eq_left i.property

/-- A merged quotient applies the fine quotient maps to the child blocks. -/
def coarsenBlock (w : ι → C) (f : C → D) (d : D)
    {Y : C → Type*} [∀ c, AddCommGroup (Y c)] [∀ c, Module K (Y c)]
    (Q : ∀ c, ({i // w i = c} → K) →ₗ[K] Y c) :
    ({i // f (w i) = d} → K) →ₗ[K] (c : {c // f c = d}) → Y c.val :=
  LinearMap.pi fun c => (Q c.val).comp (restrictFine w f c)

theorem ker_coarsenBlock [Fintype C] (w : ι → C) (f : C → D) (d : D)
    {Y : C → Type*} [∀ c, AddCommGroup (Y c)] [∀ c, Module K (Y c)]
    (Q : ∀ c, ({i // w i = c} → K) →ₗ[K] Y c)
    (S : Submodule K (ι → K)) (hS : ∀ c x, x ∈ S → blockProject w c x ∈ S)
    (hQ : ∀ c, (Q c).ker = S.map (restrictBlock w c)) :
    (coarsenBlock w f d Q).ker = S.map (restrictBlock (f ∘ w) d) := by
  ext y
  rw [LinearMap.mem_ker, mem_coarseBlock_iff w f S hS d y]
  simp only [← hQ, LinearMap.mem_ker]
  exact ⟨fun h c => congrFun h c, funext⟩

omit [DecidableEq C] [DecidableEq D] in
theorem surjective_coarsenBlock (w : ι → C) (f : C → D) (d : D)
    {Y : C → Type*} [∀ c, AddCommGroup (Y c)] [∀ c, Module K (Y c)]
    (Q : ∀ c, ({i // w i = c} → K) →ₗ[K] Y c) (hQ : ∀ c, Function.Surjective (Q c)) :
    Function.Surjective (coarsenBlock w f d Q) := by
  intro y
  choose x hx using fun c : {c // f c = d} => hQ c.val (y c)
  refine ⟨fun i => x ⟨w i.val, i.property⟩ ⟨i.val, rfl⟩, ?_⟩
  funext c
  have he : restrictFine (K := K) w f c (fun i => x ⟨w i.val, i.property⟩ ⟨i.val, rfl⟩) = x c := by
    funext i
    obtain ⟨c, hc⟩ := c
    obtain ⟨i, hi⟩ := i
    change w i = c at hi
    subst c
    rfl
  change Q c.val _ = y c
  rw [he]
  exact hx c

/-- A span stable for a fine partition remains stable for any coarser partition. -/
theorem stable_coarsen [Fintype C] (w : ι → C) (f : C → D)
    (S : Submodule K (ι → K)) (hS : ∀ c x, x ∈ S → blockProject w c x ∈ S) :
    ∀ d x, x ∈ S → blockProject (f ∘ w) d x ∈ S := by
  intro d x hx
  apply (mem_iff_blocks w S hS _).mpr
  intro c
  have he : restrictBlock w c (blockProject (f ∘ w) d x) =
      if f c = d then restrictBlock w c x else 0 := by
    funext i
    change (if f (w i.val) = d then x i.val else 0) = _
    rw [i.property]
    by_cases h : f c = d <;> simp [h, restrictBlock]
  rw [he]
  split
  · exact Submodule.mem_map_of_mem hx
  · exact Submodule.zero_mem _

/-- The rank increment at a coarser sign level is certified using the quotient
maps of its fine children. Those maps need only have the indicated exact kernels. -/
theorem finrank_orbit_after_coarsening {β J : Type*} [Finite ι] [Fintype C]
    [Fintype β] [DecidableEq β] (w : ι → C) (f : C → β → Bool)
    (S : Submodule K (ι → K)) (hS : ∀ c x, x ∈ S → blockProject w c x ∈ S)
    {Y : C → Type*} [∀ c, AddCommGroup (Y c)] [∀ c, Module K (Y c)]
    (Q : ∀ c, ({i // w i = c} → K) →ₗ[K] Y c)
    (hQ : ∀ c, (Q c).ker = S.map (restrictBlock w c))
    (h₂ : (2 : K) ≠ 0) (v : J → ι → K) :
    finrank K ↥(S ⊔ orbitSpan (f ∘ w) Finset.univ v) = finrank K S +
      ∑ c, finrank K (Submodule.span K (range
        (coarsenBlock w f c Q ∘ restrictBlock (f ∘ w) c ∘ v))) :=
  finrank_sup_orbitSpan (f ∘ w) h₂ v S (stable_coarsen w f S hS)
    (fun c => coarsenBlock w f c Q) (fun c => ker_coarsenBlock w f c Q S hS hQ)

end

end RankCertificate
