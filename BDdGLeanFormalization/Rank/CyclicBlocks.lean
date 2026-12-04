module

public import BDdGLeanFormalization.Rank.CharacterBlocks
import Mathlib.Tactic

/-! # Diagonal cyclic orbits and rank addition across character blocks -/

open Module Set

namespace RankCertificate

@[expose] public section

variable {K ι C J : Type*} [Field K]

/-- Diagonal multiplication on exterior coordinates, with one eigenvalue per label. -/
def characterAction (w : ι → C) (a : C → K) : (ι → K) →ₗ[K] (ι → K) where
  toFun x i := a (w i) * x i
  map_add' _ _ := funext fun _ => mul_add ..
  map_smul' _ _ := funext fun _ => mul_left_comm ..

section Cyclic

variable {m : Nat}

/-- All powers up to one period, applied to each generator. -/
def cyclicOrbitSpan (w : ι → Fin m) (ζ : K) (v : J → ι → K) : Submodule K (ι → K) :=
  Submodule.span K (Set.range fun t : Fin m × J =>
    characterAction w (fun c => ζ ^ (t.1.val*c.val)) (v t.2))

theorem cyclicOrbitSpan_stable (w : ι → Fin m) (ζ : K) (period : ζ^m = 1) (v : J → ι → K)
    {x : ι → K} (mem : x ∈ cyclicOrbitSpan w ζ v) :
    characterAction w (fun c => ζ^c.val) x ∈ cyclicOrbitSpan w ζ v := by
  let S := cyclicOrbitSpan w ζ v
  let D := characterAction w (fun c => ζ^c.val)
  suffices h : S ≤ S.comap D from h mem
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨t,j⟩, rfl⟩
  change D (characterAction w (fun c => ζ^(t.val*c.val)) (v j)) ∈ S
  by_cases next : t.val+1 < m
  · apply Submodule.subset_span
    refine ⟨(⟨t.val+1,next⟩,j),?_⟩
    funext i
    change ζ^((t.val+1)*(w i).val) * v j i =
      ζ^(w i).val * (ζ^(t.val*(w i).val) * v j i)
    rw [add_mul, one_mul, pow_add]
    ac_rfl
  · have hm : t.val+1 = m := by omega
    apply Submodule.subset_span
    refine ⟨(⟨0, Nat.zero_lt_of_lt t.isLt⟩,j),?_⟩
    funext i
    change ζ^(0*(w i).val) * v j i = ζ^(w i).val * (ζ^(t.val*(w i).val) * v j i)
    rw [zero_mul, pow_zero, one_mul, ← mul_assoc, ← pow_add,
      show (w i).val + t.val*(w i).val = (t.val+1)*(w i).val by rw [add_mul, one_mul, add_comm], hm, pow_mul, period, one_pow, one_mul]

theorem cyclicOrbitSpan_restrict (w : ι → Fin m) (ζ : K) (v : J → ι → K)
    (hm : 0 < m) (c : Fin m) :
    (cyclicOrbitSpan w ζ v).map (restrictBlock w c) =
      Submodule.span K (Set.range ((restrictBlock w c) ∘ v)) := by
  rw [cyclicOrbitSpan, Submodule.map_span, ← Set.range_comp]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨t,j⟩,rfl⟩
    have eq : ((restrictBlock w c) ∘ fun z : Fin m × J =>
        characterAction w (fun d => ζ^(z.1.val*d.val)) (v z.2)) (t,j) =
        ζ^(t.val*c.val) • restrictBlock w c (v j) := by
      funext i
      change ζ^(t.val*(w i.val).val) * v j i.val = ζ^(t.val*c.val) * v j i.val
      rw [i.property]
    rw [eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    apply Submodule.subset_span
    refine ⟨(⟨0,hm⟩,j),?_⟩
    funext i
    change ζ^(0*(w i.val).val) * v j i.val = v j i.val
    simp

end Cyclic

section Blocks

variable [Fintype C] [DecidableEq C]

/-- Invariance under one diagonal action with distinct eigenvalues gives
invariance under every coordinate block projector. -/
theorem stable_blocks_of_characterAction (w : ι → C) (a : C → K)
    (distinct : Function.Injective a) (S : Submodule K (ι → K))
    (stable : ∀ x ∈ S, characterAction w a x ∈ S) :
    ∀ c x, x ∈ S → blockProject w c x ∈ S := by
  classical
  intro c x mem
  let P (T : Finset C) : ι → K := fun i =>
    (∏ b ∈ T, (a (w i)-a b)/(a c-a b)) * x i
  have preserve (T : Finset C) : P T ∈ S := by
    induction T using Finset.induction_on with
    | empty => simpa [P] using mem
    | insert b T hb ih =>
      have eq : P (insert b T) =
          (a c-a b)⁻¹ • (characterAction w a (P T) - a b • P T) := by
        funext i
        simp only [P, Finset.prod_insert hb, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        change (a (w i)-a b)/(a c-a b) * (∏ j ∈ T, (a (w i)-a j)/(a c-a j)) * x i =
          (a c-a b)⁻¹ * (a (w i)*((∏ j ∈ T, (a (w i)-a j)/(a c-a j))*x i) -
            a b*((∏ j ∈ T, (a (w i)-a j)/(a c-a j))*x i))
        rw [div_eq_mul_inv, ← sub_mul]
        ac_rfl
      rw [eq]
      exact S.smul_mem _ (S.sub_mem (stable _ ih) (S.smul_mem _ ih))
  have projector : P (Finset.univ.erase c) = blockProject w c x := by
    funext i
    by_cases label : w i = c
    · change (∏ b ∈ Finset.univ.erase c, (a (w i)-a b)/(a c-a b))*x i = if w i = c then x i else 0
      rw [label, ite_eq_left rfl]
      have one : (∏ b ∈ Finset.univ.erase c, (a c-a b)/(a c-a b)) = 1 := by
        apply Finset.prod_eq_one
        intro b hb
        exact div_self (sub_ne_zero.mpr (fun h => (Finset.ne_of_mem_erase hb) (distinct h).symm))
      rw [one, one_mul]
    · have hzero : (∏ b ∈ Finset.univ.erase c, (a (w i)-a b)/(a c-a b)) = 0 := by
        apply Finset.prod_eq_zero (i := w i) (by simp [label])
        simp
      change (∏ b ∈ Finset.univ.erase c, (a (w i)-a b)/(a c-a b))*x i = if w i = c then x i else 0
      rw [hzero, zero_mul, ite_eq_right label]
  exact projector ▸ preserve _

variable {Y : C → Type*} [∀ c, AddCommGroup (Y c)] [∀ c, Module K (Y c)]

omit [Fintype C] in
private theorem map_ker_assembleBlocks (w : ι → C)
    (Q : ∀ c, ({i // w i = c} → K) →ₗ[K] Y c) (c : C) :
    (assembleBlocks w Q).ker.map (restrictBlock w c) = (Q c).ker := by
  classical
  apply le_antisymm
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
    exact LinearMap.mem_ker.mpr (congrFun (LinearMap.mem_ker.mp hx) c)
  · intro y hy
    let parts : ∀ b : C, ({i // w i = b} → K) := Pi.single c y
    let x := (splitBlocks (K := K) w).symm parts
    have split (b : C) : restrictBlock w b x = parts b :=
      congrFun ((splitBlocks (K := K) w).apply_symm_apply parts) b
    refine Submodule.mem_map.mpr ⟨x, LinearMap.mem_ker.mpr ?_, ?_⟩
    · funext b
      change Q b (restrictBlock w b x) = 0
      rw [split b]
      by_cases eq : b = c
      · subst b
        simpa [parts] using LinearMap.mem_ker.mp hy
      · simp [parts, Pi.single_eq_of_ne eq]
    · rw [split c]
      simp [parts]

theorem finrank_ker_assembleBlocks [Finite ι] (w : ι → C)
    (Q : ∀ c, ({i // w i = c} → K) →ₗ[K] Y c) :
    finrank K (assembleBlocks w Q).ker = ∑ c, finrank K (Q c).ker := by
  have stable : ∀ c x, x ∈ (assembleBlocks w Q).ker → blockProject w c x ∈
      (assembleBlocks w Q).ker := by
    intro c x hx
    apply LinearMap.mem_ker.mpr
    funext b
    change Q b (restrictBlock w b (blockProject w c x)) = 0
    by_cases eq : b = c
    · subst b
      have e : restrictBlock w c (blockProject w c x) = restrictBlock w c x := by
        funext i
        exact ite_eq_left i.property
      rw [e]
      exact congrFun (LinearMap.mem_ker.mp hx) c
    · have e : restrictBlock w b (blockProject w c x) = 0 := by
        funext i
        change (if w i.val = c then x i.val else 0) = 0
        rw [i.property, ite_eq_right eq]
      rw [e, map_zero]
  rw [finrank_eq_sum_blocks w _ stable]
  exact Finset.sum_congr rfl fun c _ => by rw [map_ker_assembleBlocks w Q c]

/-- A rank can be certified by any block-local kernel subspaces contained in
the first column span, plus a rank bound on the projected further columns. -/
theorem rank_add_of_blockQuotients [Finite ι] (w : ι → C)
    (S T : Submodule K (ι → K))
    (stable : ∀ c x, x ∈ S → blockProject w c x ∈ S)
    (Q : ∀ c, ({i // w i = c} → K) →ₗ[K] Y c)
    (localKer : ∀ c, (Q c).ker ≤ S.map (restrictBlock w c))
    (counts : C → Nat) (countBound : ∀ c, counts c ≤ finrank K (Q c).ker)
    (r : Nat) (restBound : r ≤ finrank K (T.map (assembleBlocks w Q))) :
    (∑ c, counts c)+r ≤ finrank K (S ⊔ T : Submodule K (ι → K)) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let A := assembleBlocks w Q
  have inside : A.ker ≤ S := by
    intro x hx
    apply (mem_iff_blocks w S stable x).mpr
    intro c
    exact localKer c (LinearMap.mem_ker.mpr (congrFun (LinearMap.mem_ker.mp hx) c))
  calc
    _ ≤ finrank K A.ker + finrank K (T.map A) := by
      rw [finrank_ker_assembleBlocks w Q]
      exact Nat.add_le_add (Finset.sum_le_sum (fun c _ => countBound c)) restBound
    _ = finrank K (A.ker ⊔ T : Submodule K (ι → K)) := (finrank_sup_eq_of_ker A T).symm
    _ ≤ _ := Submodule.finrank_mono (sup_le_sup_right inside _)

end Blocks

/-- Cyclic block elimination may retain any proved pivot space in each
restricted seed span. The final quotient rank adds to the total local ranks. -/
theorem rank_add_cyclicOrbit {m : Nat} [Finite ι] (w : ι → Fin m) (hm : 0 < m) (ζ : K)
    (period : ζ^m = 1) (distinct : Function.Injective (fun c : Fin m => ζ^c.val))
    (v : J → ι → K) (T : Submodule K (ι → K))
    {Y : Fin m → Type*} [∀ c, AddCommGroup (Y c)] [∀ c, Module K (Y c)]
    (Q : ∀ c, ({i // w i = c} → K) →ₗ[K] Y c)
    (localKer : ∀ c, (Q c).ker ≤ Submodule.span K (range (restrictBlock w c ∘ v)))
    (counts : Fin m → Nat) (countBound : ∀ c, counts c ≤ finrank K (Q c).ker)
    (r : Nat) (restBound : r ≤ finrank K (T.map (assembleBlocks w Q))) :
    (∑ c, counts c)+r ≤ finrank K (cyclicOrbitSpan w ζ v ⊔ T : Submodule K (ι → K)) := by
  refine rank_add_of_blockQuotients w _ T
    (stable_blocks_of_characterAction w _ distinct _ (fun _ hx => cyclicOrbitSpan_stable w ζ period v hx))
    Q (fun c => ?_) counts countBound r restBound
  rw [cyclicOrbitSpan_restrict w ζ v hm c]
  exact localKer c

end
end RankCertificate
