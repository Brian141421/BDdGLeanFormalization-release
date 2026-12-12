module

public import BDdGLeanFormalization.Rank.Nested
import Mathlib.Tactic

/-! # Rank bounds for repeated sign-orbit quotients -/

namespace RankCertificate

open Module Set

@[expose] public section

variable {K ι C D J : Type*} [Field K]
  {Y Z : C → Type*} [∀ c, AddCommGroup (Y c)] [∀ c, Module K (Y c)]
  [∀ c, AddCommGroup (Z c)] [∀ c, Module K (Z c)]

/-- Independent pivots from different blocks contribute additively. -/
theorem finrank_ker_piMap [Fintype C] [∀ c, FiniteDimensional K (Y c)]
    (Q : ∀ c, Y c →ₗ[K] Z c) :
    finrank K (LinearMap.piMap Q).ker = ∑ c, finrank K (Q c).ker := by
  let e : (LinearMap.piMap Q).ker ≃ₗ[K] (∀ c, (Q c).ker) :=
    { toFun := fun x c => ⟨x.val c, LinearMap.mem_ker.mpr
        (congrFun (LinearMap.mem_ker.mp x.property) c)⟩
      invFun := fun y => ⟨fun c => (y c).val, LinearMap.mem_ker.mpr
        (funext fun c => LinearMap.mem_ker.mp (y c).property)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq, finrank_pi_fintype]

/-- Local elimination can retain any certified subspace of each projected
seed span. It need not find every pivot, even after earlier projections. -/
theorem piMap_ker_le_projected [Fintype C] [DecidableEq C] (w : ι → C)
    (S : Submodule K (ι → K))
    (stable : ∀ c x, x ∈ S → blockProject w c x ∈ S)
    (A : ∀ c, ({i // w i = c} → K) →ₗ[K] Y c) (Q : ∀ c, Y c →ₗ[K] Z c)
    (localKer : ∀ c, (Q c).ker ≤ S.map ((A c).comp (restrictBlock w c))) :
    (LinearMap.piMap Q).ker ≤ S.map (assembleBlocks w A) := by
  intro y hy
  rw [← Finset.univ_sum_single y]
  apply Submodule.sum_mem
  intro c _
  have mem : y c ∈ (Q c).ker := LinearMap.mem_ker.mpr
    (congrFun (LinearMap.mem_ker.mp hy) c)
  obtain ⟨x,hx,eq⟩ := localKer c mem
  refine ⟨blockProject w c x, stable c x hx, ?_⟩
  funext b
  change A b (restrictBlock w b (blockProject w c x)) = Pi.single c (y c) b
  by_cases same : b = c
  · subst b
    have e : restrictBlock w c (blockProject w c x) = restrictBlock w c x :=
      funext fun i => ite_eq_left i.property
    rw [e, Pi.single_eq_same]
    exact eq
  · have e : restrictBlock w b (blockProject w c x) = 0 := by
      funext i
      exact ite_eq_right (fun h => same (i.property.symm.trans h))
    rw [e, map_zero, Pi.single_eq_of_ne same]

/-- Drop a character bit (or coarsen by any function) and keep the quotient
coordinates in each fibre. No rank estimate on the previous levels is assumed. -/
theorem rank_add_projected_blocks [Fintype C] [DecidableEq C]
    [∀ c, FiniteDimensional K (Y c)]
    (w : ι → C) (f : C → D) (S T : Submodule K (ι → K))
    (stable : ∀ c x, x ∈ S → blockProject w c x ∈ S)
    (A : ∀ c, ({i // w i = c} → K) →ₗ[K] Y c) (Q : ∀ c, Y c →ₗ[K] Z c)
    (localKer : ∀ c, (Q c).ker ≤ S.map ((A c).comp (restrictBlock w c))) :
    (∑ c, finrank K (Q c).ker) +
      finrank K (T.map (assembleBlocks (f ∘ w)
        (fun d => coarsenBlock w f d (fun c => (Q c).comp (A c))))) ≤
      finrank K ((S ⊔ T : Submodule K (ι → K)).map (assembleBlocks w A)) := by
  let P := assembleBlocks w A
  let B := LinearMap.piMap Q
  let regroup : (∀ c, Z c) →ₗ[K] (∀ d, (c : {c // f c = d}) → Z c.val) :=
    LinearMap.pi fun _ => LinearMap.pi fun c => LinearMap.proj c.val
  have eq : assembleBlocks (f ∘ w)
      (fun d => coarsenBlock w f d (fun c => (Q c).comp (A c))) =
      regroup.comp (B.comp P) := rfl
  rw [eq, Submodule.map_comp, Submodule.map_comp, ← finrank_ker_piMap, Submodule.map_sup]
  have : FiniteDimensional K (T.map P) := inferInstance
  have : FiniteDimensional K ((T.map P).map B) := Module.Finite.map _ _
  refine le_trans (Nat.add_le_add_left (Submodule.finrank_map_le regroup _) _) ?_
  rw [← finrank_sup_eq_of_ker]
  exact Submodule.finrank_mono (sup_le_sup_right
    (piMap_ker_le_projected w S stable A Q localKer) _)

end
end RankCertificate
