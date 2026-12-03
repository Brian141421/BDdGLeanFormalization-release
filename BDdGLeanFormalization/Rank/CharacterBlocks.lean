module

public import BDdGLeanFormalization.Rank.Quotient
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.BigOperators.Field

/-! # Coordinate blocks and commuting sign projectors -/

open Module Set
open scoped BigOperators

namespace RankCertificate

@[expose] public section

variable {K ι C : Type*} [Field K]

/-- Split a vector into its restrictions to the fibers of its weight function. -/
def splitBlocks (w : ι → C) : (ι → K) ≃ₗ[K] (c : C) → ({i // w i = c} → K) where
  toFun x _ i := x i.val
  invFun x i := x (w i) ⟨i, rfl⟩
  left_inv _ := rfl
  right_inv x := by
    funext c i
    obtain ⟨i, hi⟩ := i
    subst c
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Select the entries of one block. -/
def restrictBlock (w : ι → C) (c : C) : (ι → K) →ₗ[K] ({i // w i = c} → K) :=
  LinearMap.funLeft K K Subtype.val

variable [DecidableEq C]

/-- Zero out all coordinates outside one block. -/
def blockProject (w : ι → C) (c : C) : (ι → K) →ₗ[K] (ι → K) where
  toFun x i := if w i = c then x i else 0
  map_add' _ _ := by funext i; by_cases hi : w i = c <;> simp [hi]
  map_smul' _ _ := by funext i; by_cases hi : w i = c <;> simp [hi]

theorem mem_iff_blocks [Fintype C] (w : ι → C) (S : Submodule K (ι → K))
    (hS : ∀ c x, x ∈ S → blockProject w c x ∈ S) (x : ι → K) :
    x ∈ S ↔ ∀ c, restrictBlock w c x ∈ S.map (restrictBlock w c) := by
  constructor
  · intro hx c
    exact Submodule.mem_map_of_mem hx
  · intro hx
    have hm : ∀ c, blockProject w c x ∈ S := by
      intro c
      obtain ⟨y, hy, he⟩ := hx c
      have hh : blockProject w c x = blockProject w c y := by
        funext i
        by_cases hi : w i = c
        · exact (ite_eq_left hi).trans ((congrFun he ⟨i, hi⟩).symm.trans (ite_eq_left hi).symm)
        · change (if w i = c then x i else 0) = (if w i = c then y i else 0)
          simp [hi]
      rw [hh]
      exact hS c y hy
    have he : (∑ c, blockProject w c x) = x := by
      funext i
      rw [Finset.sum_apply, Finset.sum_eq_single (w i)]
      · exact ite_eq_left rfl
      · intro c _ hc
        exact ite_eq_right (Ne.symm hc)
      · simp
    rw [← he]
    exact Submodule.sum_mem S fun c _ => hm c

/-- A block-stable span is the product of its restricted spans. -/
def splitSubmodule [Fintype C] (w : ι → C) (S : Submodule K (ι → K))
    (hS : ∀ c x, x ∈ S → blockProject w c x ∈ S) :
    S ≃ₗ[K] (c : C) → S.map (restrictBlock w c) where
  toFun x c := ⟨restrictBlock w c x.val, Submodule.mem_map_of_mem x.property⟩
  invFun y := ⟨fun i => (y (w i)).val ⟨i, rfl⟩, (mem_iff_blocks w S hS _).mpr (by
    intro c
    convert (y c).property using 1
    funext i
    obtain ⟨i, hi⟩ := i
    subst c
    rfl)⟩
  left_inv _ := rfl
  right_inv x := by
    funext c
    apply Subtype.ext
    funext i
    obtain ⟨i, hi⟩ := i
    subst c
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem finrank_eq_sum_blocks [Finite ι] [Fintype C] (w : ι → C) (S : Submodule K (ι → K))
    (hS : ∀ c x, x ∈ S → blockProject w c x ∈ S) :
    finrank K S = ∑ c, finrank K (S.map (restrictBlock w c)) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  rw [(splitSubmodule w S hS).finrank_eq, Module.finrank_pi_fintype]

/-- Join local coordinate quotients by applying each one to the corresponding block. -/
def assembleBlocks (w : ι → C) {E : C → Type*} [∀ c, AddCommGroup (E c)] [∀ c, Module K (E c)]
    (Q : ∀ c, ({i // w i = c} → K) →ₗ[K] E c) : (ι → K) →ₗ[K] (∀ c, E c) :=
  LinearMap.pi fun c => (Q c).comp (restrictBlock w c)

theorem ker_assembleBlocks [Fintype C] (w : ι → C) {E : C → Type*}
    [∀ c, AddCommGroup (E c)] [∀ c, Module K (E c)]
    (Q : ∀ c, ({i // w i = c} → K) →ₗ[K] E c)
    (S : Submodule K (ι → K)) (hS : ∀ c x, x ∈ S → blockProject w c x ∈ S)
    (hQ : ∀ c, (Q c).ker = S.map (restrictBlock w c)) :
    (assembleBlocks w Q).ker = S := by
  ext x
  rw [LinearMap.mem_ker, mem_iff_blocks w S hS x]
  simp only [← hQ, LinearMap.mem_ker]
  exact ⟨fun h c => congrFun h c, funext⟩

omit [DecidableEq C] in
theorem surjective_assembleBlocks (w : ι → C) {E : C → Type*}
    [∀ c, AddCommGroup (E c)] [∀ c, Module K (E c)]
    (Q : ∀ c, ({i // w i = c} → K) →ₗ[K] E c) (hQ : ∀ c, Function.Surjective (Q c)) :
    Function.Surjective (assembleBlocks w Q) := by
  intro y
  choose x hx using fun c => hQ c (y c)
  refine ⟨(splitBlocks (K := K) w).symm x, ?_⟩
  funext c
  change Q c (splitBlocks (K := K) w ((splitBlocks (K := K) w).symm x) c) = y c
  rw [LinearEquiv.apply_symm_apply]
  exact hx c

/-- Exact componentwise quotient of a stable span. -/
noncomputable def quotientBlocks [Fintype C] (w : ι → C)
    (S : Submodule K (ι → K)) (hS : ∀ c x, x ∈ S → blockProject w c x ∈ S) :
    ((ι → K) ⧸ S) ≃ₗ[K] (c : C) → (({i // w i = c} → K) ⧸ S.map (restrictBlock w c)) := by
  let Q := fun c => (S.map (restrictBlock w c)).mkQ
  have hk := ker_assembleBlocks w Q S hS (fun c => Submodule.ker_mkQ _)
  exact (Submodule.quotEquivOfEq _ _ hk.symm).trans
    ((assembleBlocks w Q).quotKerEquivOfSurjective (surjective_assembleBlocks w Q
      (fun _ => Submodule.mkQ_surjective _)))

section Signs

variable {β : Type*}

/-- The sign at one coordinate bit. -/
def bitSign (w : ι → β → Bool) (t : β) : (ι → K) →ₗ[K] (ι → K) where
  toFun x i := (if w i t then -1 else 1) * x i
  map_add' _ _ := by funext i; apply mul_add
  map_smul' _ _ := by funext i; apply mul_left_comm

private def partialProject (w : ι → β → Bool) (J : Finset β) (c : β → Bool)
    (x : ι → K) : ι → K := fun i => if ∀ t ∈ J, w i t = c t then x i else 0

/-- Stability under the individual diagonal sign changes implies stability under
the full weight projectors. The proof uses the commuting binary projectors. -/
theorem stable_blocks_of_bitSign [Fintype β] (w : ι → β → Bool)
    (h₂ : (2 : K) ≠ 0) (S : Submodule K (ι → K))
    (hS : ∀ t x, x ∈ S → bitSign w t x ∈ S) (c : β → Bool) (x : ι → K) (hx : x ∈ S) :
    blockProject w c x ∈ S := by
  classical
  have bit (t : β) (y : ι → K) (hy : y ∈ S) :
      (fun i => if w i t = c t then y i else 0) ∈ S := by
    have hz : (2 : K)⁻¹ • (y + (if c t then (-1 : K) else 1) • bitSign w t y) ∈ S :=
      S.smul_mem _ (S.add_mem hy (S.smul_mem _ (hS t y hy)))
    convert hz using 1
    funext i
    cases hi : w i t <;> cases c t <;>
      simp [Pi.smul_apply, smul_eq_mul, bitSign, hi, ← two_mul, h₂]
  have hJ (J : Finset β) : partialProject w J c x ∈ S := by
    induction J using Finset.induction_on with
    | empty =>
      have he : partialProject w ∅ c x = x := by
        funext i
        exact ite_eq_left (by simp)
      rw [he]
      exact hx
    | insert t J ht ih =>
      convert bit t _ ih using 1
      funext i
      simp only [partialProject, Finset.forall_mem_insert]
      by_cases a : w i t = c t <;> simp [a]
  convert hJ Finset.univ using 1
  funext i
  simp [blockProject, partialProject, funext_iff]

/-- A diagonal sign action indexed by the finite set of active sign bits. -/
def signAction {β : Type*} (w : ι → β → Bool) (g : Finset β) (x : ι → K) : ι → K :=
  fun i => (∏ t ∈ g, if w i t then (-1 : K) else 1) * x i

theorem signAction_insert {β : Type*} [DecidableEq β] (w : ι → β → Bool)
    (g : Finset β) (t : β) (ht : t ∉ g) (x : ι → K) :
    signAction w (insert t g) x = bitSign w t (signAction w g x) := by
  funext i
  simp [signAction, bitSign, Finset.prod_insert ht]

theorem bitSign_twice {β : Type*} (w : ι → β → Bool) (t : β) (x : ι → K) :
    bitSign w t (bitSign w t x) = x := by
  funext i
  cases h : w i t <;> simp [bitSign, h]

/-- The span of all signs of each generator. The permitted sign bits can be any finite set. -/
def orbitSpan {β J : Type*} (w : ι → β → Bool) (bits : Finset β) (v : J → ι → K) :
    Submodule K (ι → K) :=
  Submodule.span K {x | ∃ g ⊆ bits, ∃ j, signAction w g (v j) = x}

theorem orbitSpan_mono_bits {β J : Type*} (w : ι → β → Bool) {A B : Finset β}
    (h : A ⊆ B) (v : J → ι → K) : orbitSpan w A v ≤ orbitSpan w B v := by
  apply Submodule.span_mono
  rintro _ ⟨g, hg, j, rfl⟩
  exact ⟨g, hg.trans h, j, rfl⟩

theorem bitSign_mem_orbitSpan {β J : Type*} [DecidableEq β] (w : ι → β → Bool)
    (bits : Finset β) (v : J → ι → K) {t : β} (ht : t ∈ bits) {x : ι → K}
    (hx : x ∈ orbitSpan w bits v) : bitSign w t x ∈ orbitSpan w bits v := by
  have h : orbitSpan w bits v ≤ (orbitSpan w bits v).comap (bitSign w t) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g, hg, j, rfl⟩
    apply Submodule.subset_span
    by_cases htg : t ∈ g
    · refine ⟨g.erase t, (Finset.erase_subset _ _).trans hg, j, ?_⟩
      have he := signAction_insert w (g.erase t) t (Finset.notMem_erase _ _) (v j)
      rw [Finset.insert_erase htg] at he
      rw [he, bitSign_twice]
    · exact ⟨insert t g, Finset.insert_subset ht hg, j, signAction_insert w g t htg (v j)⟩
  exact h hx

theorem stable_orbitSpan [Fintype β] [DecidableEq β] {J : Type*}
    (w : ι → β → Bool) (h₂ : (2 : K) ≠ 0) (v : J → ι → K) :
    ∀ c x, x ∈ orbitSpan w Finset.univ v → blockProject w c x ∈ orbitSpan w Finset.univ v :=
  stable_blocks_of_bitSign w h₂ _ (fun _ _ hx => bitSign_mem_orbitSpan w _ v (Finset.mem_univ _) hx)

theorem restrict_signAction (w : ι → β → Bool) (c : β → Bool) (g : Finset β) (x : ι → K) :
    restrictBlock w c (signAction w g x) =
      (∏ t ∈ g, if c t then (-1 : K) else 1) • restrictBlock w c x := by
  funext i
  change (∏ t ∈ g, if w i.val t then (-1 : K) else 1) * x i.val = _
  rw [i.property]
  rfl

theorem map_orbitSpan_restrict {J : Type*} (w : ι → β → Bool) (bits : Finset β)
    (v : J → ι → K) (c : β → Bool) :
    (orbitSpan w bits v).map (restrictBlock w c) =
      Submodule.span K (range (restrictBlock w c ∘ v)) := by
  rw [orbitSpan, Submodule.map_span]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨_, ⟨g, _, j, rfl⟩, rfl⟩
    rw [restrict_signAction]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    apply Submodule.subset_span
    exact ⟨v j, ⟨∅, Finset.empty_subset _, j, by
      funext i
      change (∏ t ∈ (∅ : Finset β), if w i t then (-1 : K) else 1) * v j i = v j i
      rw [Finset.prod_empty, one_mul]⟩, rfl⟩

/-- Exact rank increment of an orbit in block quotient coordinates. -/
theorem finrank_sup_orbitSpan [Finite ι] [Fintype β] [DecidableEq β] {J : Type*}
    (w : ι → β → Bool) (h₂ : (2 : K) ≠ 0) (v : J → ι → K)
    (S : Submodule K (ι → K)) (hS : ∀ c x, x ∈ S → blockProject w c x ∈ S)
    {Y : (β → Bool) → Type*} [∀ c, AddCommGroup (Y c)] [∀ c, Module K (Y c)]
    (Q : ∀ c, ({i // w i = c} → K) →ₗ[K] Y c)
    (hQ : ∀ c, (Q c).ker = S.map (restrictBlock w c)) :
    finrank K ↥(S ⊔ orbitSpan w Finset.univ v) =
      finrank K S + ∑ c, finrank K (Submodule.span K (range (Q c ∘ restrictBlock w c ∘ v))) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have hsup : ∀ c x, x ∈ S ⊔ orbitSpan w Finset.univ v → blockProject w c x ∈ S ⊔
      orbitSpan w Finset.univ v := by
    intro c x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add]
    exact Submodule.add_mem_sup (hS _ _ ha) (stable_orbitSpan w h₂ v _ _ hb)
  rw [finrank_eq_sum_blocks w _ hsup, finrank_eq_sum_blocks w S hS, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  rw [Submodule.map_sup, map_orbitSpan_restrict, ← hQ c, finrank_sup_eq_of_ker,
    Submodule.map_span, ← Set.range_comp]

end Signs

end

end RankCertificate
