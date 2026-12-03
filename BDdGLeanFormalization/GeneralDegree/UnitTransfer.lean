module

public import BDdGLeanFormalization.GeneralDegree.OrdinarySplit
import BDdGLeanFormalization.PureConeSplit

/-! # Motion transfer for a relation between tangent pieces -/

open Module exteriorPower exteriorPower.Hyperplane

namespace BDD.GeneralDegree.UnitTransfer

@[expose] public section

variable {K H I : Type*} [Field K] [AddCommGroup H] [Module K H] [Fintype I]

/-- A relation in the right tangent pieces gives an actual vector of the left
kernel of the corresponding tilted configuration. -/
theorem relation_transfer {k : ℕ} (W : I → Submodule K H) (u : I → H)
    (x : I → ⋀[K]^(k+1) H) (hx : ∀ i, x i ∈ wedgePiece (W i) k)
    (hzero : ∑ i, x i = 0) :
    join (k+1) (∑ i, wedgeRight (k+1) (u i) (x i), 0) ∈
      ⨆ i, wedgePiece (outside (W i) (u i)) (k+1) := by
  have hm (i : I) : join (k+1) (wedgeRight (k+1) (u i) (x i), x i) ∈
      ⨆ i, wedgePiece (outside (W i) (u i)) (k+1) := by
    apply Submodule.mem_iSup_of_mem i
    rw [wedgePiece_outside]
    apply Submodule.mem_map_of_mem
    exact (GraphTransfer.mem_graphSum_iff _ _ _ _ _).mpr
      ⟨0, Submodule.zero_mem _, ⟨x i, hx i⟩, zero_add _, rfl⟩
  have h := Submodule.sum_mem _ (fun i (_ : i ∈ Finset.univ) => hm i)
  rw [← map_sum] at h
  convert h using 2
  apply Prod.ext
  · change _ = LinearMap.fst K _ _ (∑ i, (_, x i))
    rw [map_sum]
    rfl
  · change _ = LinearMap.snd K _ _ (∑ i, (wedgeRight (k+1) (u i) (x i), x i))
    rw [map_sum]
    exact hzero.symm

/-- A tangent relation with one component outside the total radial span
gives a new left-kernel direction after adjoining two ambient coordinates.
The first coordinate supplies the motion and the second supplies the
hyperplane quotient. -/
theorem relation_transfer_new_direction [DecidableEq I] {k : ℕ}
    (W : I → Submodule K H) (x : I → ⋀[K]^(k+1) H) (j : I)
    (hx : ∀ i, x i ∈ wedgePiece (W i) k)
    (hzero : ∑ i, x i = 0)
    (hn : x j ∉ ⨆ i, powerPiece (W i) (k+1)) :
    let U := fun i => (W i).map (LinearMap.inl K H K)
    let u := fun i => if i = j then ((0, 1) : H × K) else 0
    let y := join (k+1) (0, x j)
    y ∉ (⨆ i, wedgePiece (U i) (k+1)) ∧
      join (k+1) (y, 0) ∈ ⨆ i, wedgePiece (outside (U i) (u i)) (k+1) := by
  dsimp only
  let x' : I → ⋀[K]^(k+1) (H × K) := fun i => join k (x i, 0)
  have hx' (i : I) : x' i ∈ wedgePiece ((W i).map (LinearMap.inl K H K)) k := by
    rw [ordinary_inside_template]
    exact Submodule.mem_map_of_mem ⟨hx i, Submodule.zero_mem _⟩
  have hx'z : ∑ i, x' i = 0 := by
    unfold x'
    rw [← map_sum, ← map_zero (join k)]
    congr 1
    apply Prod.ext
    · change LinearMap.fst K _ _ (∑ i, (x i, (0 : ⋀[K]^k H))) = _
      rw [map_sum]
      exact hzero
    · change LinearMap.snd K _ _ (∑ i, (x i, (0 : ⋀[K]^k H))) = _
      rw [map_sum]
      exact Finset.sum_const_zero
  constructor
  · simp_rw [ordinary_inside_template, ← Submodule.map_iSup,
      iSup_prod_eq]
    intro hm
    obtain ⟨z, hz, he⟩ := Submodule.mem_map.mp hm
    have he' := join_injective (k+1) he
    exact hn (he' ▸ hz).2
  · have ht := relation_transfer (fun i => (W i).map (LinearMap.inl K H K))
      (fun i => if i = j then ((0, 1) : H × K) else 0) x' hx' hx'z
    have hterm (i : I) : wedgeRight (k+1) (if i = j then ((0, 1) : H × K) else 0) (x' i) =
        if i = j then wedgeRight (k+1) ((0, 1) : H × K) (x' j) else 0 := by
      by_cases hij : i = j
      · subst i
        simp
      · simp [hij]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at ht
    have he : wedgeRight (k+1) ((0, 1) : H × K) (x' j) = join (k+1) (0, x j) := by
      apply Subtype.ext
      simp [x', coe_join, includeAlgebra]
    rw [he] at ht
    exact ht

section Dimensions

variable [FiniteDimensional K H]
omit [Fintype I]

/-- Rank of a tuple of split pieces in the two exterior degrees. -/
theorem finrank_join_prod_iSup (k : ℕ) (A : I → Submodule K (⋀[K]^(k+1) H))
    (B : I → Submodule K (⋀[K]^k H)) :
    finrank K ↥(⨆ i, ((A i).prod (B i)).map (join k)) =
      finrank K ↥(⨆ i, A i) + finrank K ↥(⨆ i, B i) := by
  rw [← Submodule.map_iSup, iSup_prod_eq,
    ← (Submodule.equivMapOfInjective _ (join_injective k) _).finrank_eq,
    PureCone.finrank_trace, PureCone.leftTrace, PureCone.rightTrace,
    Submodule.prod_comap_inl, Submodule.prod_map_snd]

/-- Complement extension takes the sum of the tangent and cofactor ranks. The
same identity one exterior degree higher takes the cone and radial ranks. -/
theorem finrank_wedgePiece_complement (k : ℕ) (W : I → Submodule K H) :
    finrank K ↥(⨆ i, wedgePiece ((W i).map (LinearMap.inl K H K)) k) =
      finrank K ↥(⨆ i, wedgePiece (W i) k) + finrank K ↥(⨆ i, powerPiece (W i) k) := by
  have hs : (⨆ i, wedgePiece ((W i).map (LinearMap.inl K H K)) k) =
      ⨆ i, ((wedgePiece (W i) k).prod (powerPiece (W i) k)).map (join k) :=
    congrArg iSup (funext fun i => ordinary_inside_template k (W i))
  rw [hs]
  exact finrank_join_prod_iSup k _ _

omit [FiniteDimensional K H] in
/-- Complement extension preserves the included power rank. -/
theorem finrank_powerPiece_complement (k : ℕ) (W : I → Submodule K H) :
    finrank K ↥(⨆ i, powerPiece ((W i).map (LinearMap.inl K H K)) (k+1)) =
      finrank K ↥(⨆ i, powerPiece (W i) (k+1)) := by
  have hs : (⨆ i, powerPiece ((W i).map (LinearMap.inl K H K)) (k+1)) =
      (((⨆ i, powerPiece (W i) (k+1)).map (LinearMap.inl K _ (⋀[K]^k H))).map (join k)) := by
    simp_rw [powerPiece_inside, ← Submodule.map_iSup]
  rw [hs, ← (Submodule.equivMapOfInjective _ (join_injective k) _).finrank_eq,
    ← (Submodule.equivMapOfInjective _ LinearMap.inl_injective _).finrank_eq]

/-- Adjoining a shared line gives exactly the old cone and tangent ranks. -/
theorem finrank_wedgePiece_common_line (k : ℕ) (W : I → Submodule K H) :
    finrank K ↥(⨆ i, wedgePiece (outside (W i) 0) (k+1)) =
      finrank K ↥(⨆ i, wedgePiece (W i) (k+1)) + finrank K ↥(⨆ i, wedgePiece (W i) k) := by
  have hs : (⨆ i, wedgePiece (outside (W i) 0) (k+1)) =
      ⨆ i, ((wedgePiece (W i) (k+1)).prod (wedgePiece (W i) k)).map (join (k+1)) :=
    congrArg iSup (funext fun i => ordinary_outside_template k (W i))
  rw [hs]
  exact finrank_join_prod_iSup (k+1) _ _

/-- Adjoining a shared line gives exactly the two neighboring power ranks,
in particular the old radial and cofactor ranks for the new cofactor. -/
theorem finrank_powerPiece_common_line (k : ℕ) (W : I → Submodule K H) :
    finrank K ↥(⨆ i, powerPiece (outside (W i) 0) (k+1)) =
      finrank K ↥(⨆ i, powerPiece (W i) (k+1)) + finrank K ↥(⨆ i, powerPiece (W i) k) := by
  have hs : (⨆ i, powerPiece (outside (W i) 0) (k+1)) =
      ⨆ i, ((powerPiece (W i) (k+1)).prod (powerPiece (W i) k)).map (join k) := by
    congr 1
    funext i
    rw [powerPiece_outside, wedgeRight_zero, LinearMap.domRestrict, LinearMap.zero_comp,
      graphSum_zero_eq_prod]
  rw [hs]
  exact finrank_join_prod_iSup k _ _

/-- The projected cone after adjoining a common factor is precisely the
original cone, and the trace is zero. -/
theorem cone_common_line (k : ℕ) (W : I → Submodule K H)
    (hd : ∀ i, finrank K (W i) ≤ k) :
    (⨆ i, wedgePiece (outside (W i) 0) (k+1)) =
      ((⊥ : Submodule K (⋀[K]^(k+2) H)).prod
        (⨆ i, wedgePiece (W i) k)).map (join (k+1)) := by
  simp_rw [fun i => ordinary_outside_cone_template k (W i) (Nat.lt_succ_of_le (hd i)),
    ← Submodule.map_iSup, iSup_prod_eq, iSup_bot]

/-- The projected radial span after adjoining a common factor is precisely
the original radial span, and the trace is zero. -/
theorem radial_common_line (k : ℕ) (W : I → Submodule K H)
    (hd : ∀ i, finrank K (W i) ≤ k) :
    (⨆ i, powerPiece (outside (W i) 0) (k+1)) =
      ((⊥ : Submodule K (⋀[K]^(k+1) H)).prod
        (⨆ i, powerPiece (W i) k)).map (join k) := by
  simp_rw [fun i => powerPiece_outside_of_finrank_lt (W i) 0 k (Nat.lt_succ_of_le (hd i)),
    wedgeRight_zero, LinearMap.domRestrict, LinearMap.zero_comp, graphSum_zero_eq_prod,
    ← Submodule.map_iSup, iSup_prod_eq, iSup_bot]

omit [FiniteDimensional K H] in
/-- The common-line tangent split keeps both projected spaces of the same
tuple, with the left cone and the right tangent in the two exterior grades. -/
theorem tangent_common_line (k : ℕ) (W : I → Submodule K H) :
    (⨆ i, wedgePiece (outside (W i) 0) (k+1)) =
      ((⨆ i, wedgePiece (W i) (k+1)).prod (⨆ i, wedgePiece (W i) k)).map (join (k+1)) := by
  simp_rw [ordinary_outside_template, ← Submodule.map_iSup, iSup_prod_eq]

/-- The common-line projection of a cone enhanced by a right-component
line has zero left trace, including the enhancement itself. -/
theorem enhanced_common_line (k : ℕ) (W : I → Submodule K H)
    (hd : ∀ i, finrank K (W i) ≤ k) (x : ⋀[K]^(k+1) H) :
    ((⨆ i, wedgePiece (outside (W i) 0) (k+1)) ⊔ K ∙ join (k+1) (0,x)) =
      ((⊥ : Submodule K (⋀[K]^(k+2) H)).prod
        ((⨆ i, wedgePiece (W i) k) ⊔ K ∙ x)).map (join (k+1)) := by
  rw [cone_common_line k W hd]
  simp only [LinearMap.prod_eq_sup_map, Submodule.map_bot, bot_sup_eq, Submodule.map_sup,
    ← Submodule.map_comp]
  rw [Submodule.map_span, Set.image_singleton]
  rfl

end Dimensions

end

end BDD.GeneralDegree.UnitTransfer
