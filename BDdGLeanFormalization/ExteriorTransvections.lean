module

public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# Transvection differences in exterior powers
-/

open Function Module Set
open scoped Classical

namespace exteriorPower

public section

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] {q : ℕ}

/-- The exterior action of the transvection from basis index `j` to index `i`, minus
the identity. -/
@[expose] noncomputable def transvectionDifference (b : Basis ι K V) (q : ℕ) (i j : ι) :
    (⋀[K]^q V) →ₗ[K] (⋀[K]^q V) :=
  map q (LinearMap.transvection (b.coord j) (b i)) - LinearMap.id

private theorem transvection_basis_of_ne (b : Basis ι K V) {i j k : ι} (h : k ≠ j) :
    LinearMap.transvection (b.coord j) (b i) (b k) = b k := by
  classical
  simp [LinearMap.transvection.apply, Basis.coord_apply, h]

/-- A transvection difference vanishes on a wedge that omits the source index. -/
theorem transvectionDifference_apply_of_notMem (b : Basis ι K V) {i j : ι} (v : Fin q → ι)
    (hj : j ∉ Set.range v) :
    transvectionDifference b q i j (ιMulti K q (b ∘ v)) = 0 := by
  have h : LinearMap.transvection (b.coord j) (b i) ∘ (b ∘ v) = b ∘ v :=
    funext fun p => transvection_basis_of_ne b (fun he => hj ⟨p, he⟩)
  simp [transvectionDifference, h]

/-- The surviving term is obtained by replacing the source index in its original slot. -/
theorem transvectionDifference_apply_of_eq (b : Basis ι K V) {i : ι} {v : Fin q → ι}
    (hv : Injective v) (p : Fin q) :
    transvectionDifference b q i (v p) (ιMulti K q (b ∘ v)) =
      ιMulti K q (b ∘ update v p i) := by
  classical
  have h : LinearMap.transvection (b.coord (v p)) (b i) ∘ (b ∘ v) =
      update (b ∘ v) p (b (v p) + b i) := by
    funext k
    by_cases hk : k = p
    · subst k
      simp [LinearMap.transvection.apply, Basis.coord_apply]
    · simpa [Function.comp_apply, Function.update_of_ne hk] using
        (transvection_basis_of_ne (i := i) b (hv.ne hk))
  simp only [transvectionDifference, LinearMap.sub_apply, map_apply_ιMulti, h,
    AlternatingMap.map_update_add, LinearMap.id_apply]
  rw [show update (b ∘ v) p (b (v p)) = b ∘ v from update_eq_self _ _, add_sub_cancel_left,
    Function.comp_update]

/-- Composing two opposite transvection differences tests whether a wedge contains the
source index and omits the target index. The replacement happens twice in the same slot,
so the result carries no sign. -/
theorem transvectionDifference_reverse (b : Basis ι K V) {i j : ι} (hij : i ≠ j)
    {v : Fin q → ι} (hv : Injective v) :
    transvectionDifference b q j i (transvectionDifference b q i j (ιMulti K q (b ∘ v))) =
      (if j ∈ Set.range v ∧ i ∉ Set.range v then ιMulti K q (b ∘ v) else 0) := by
  classical
  by_cases hj : j ∈ Set.range v
  · obtain ⟨p, rfl⟩ := hj
    rw [transvectionDifference_apply_of_eq b hv p]
    by_cases hi : i ∈ Set.range v
    · obtain ⟨k, hk⟩ := hi
      have hkp : k ≠ p := fun h => hij (hk.symm.trans (congrArg v h))
      have hzero :
          ιMulti K q (b ∘ update v p i) = 0 :=
        (ιMulti K q).map_eq_zero_of_eq _
          (by simp [Function.update_of_ne hkp, hk] : (b ∘ update v p i) k =
            (b ∘ update v p i) p) hkp
      rw [hzero, map_zero, ite_eq_right (fun h => h.2 ⟨k, hk⟩)]
    · have hinj : Injective (update v p i) := by
        intro a c hac
        by_cases ha : a = p <;> by_cases hc : c = p
        · exact ha.trans hc.symm
        · exact (hi ⟨c, by simpa [ha, hc] using hac.symm⟩).elim
        · exact (hi ⟨a, by simpa [ha, hc] using hac⟩).elim
        · exact hv (by simpa [ha, hc] using hac)
      have hrev := transvectionDifference_apply_of_eq (i := v p) b hinj p
      rw [update_self, update_idem, update_eq_self] at hrev
      rw [hrev, ite_eq_left ⟨⟨p, rfl⟩, hi⟩]
  · rw [transvectionDifference_apply_of_notMem b v hj, map_zero, ite_eq_right (fun h => hj h.1)]

end

end exteriorPower
