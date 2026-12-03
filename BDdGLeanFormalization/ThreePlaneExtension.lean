module

public import BDdGLeanFormalization.ExteriorFiltration
public import BDdGLeanFormalization.Rank.Quotient
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Contraction blocks for three-plane graph extensions -/

open Module Set exteriorPower

namespace ThreePlane

@[expose] public section

variable {K : Type*} [Field K]

abbrev Triple (K : Type*) := Fin 3 → K

/-- Contraction by a covector in the cyclic wedge basis (12, 20, 01). -/
def contraction (u : Triple K) (v : Triple K) : Triple K :=
  ![u 2 * v 1 - u 1 * v 2, u 0 * v 2 - u 2 * v 0, u 1 * v 0 - u 0 * v 1]

def contractionSum {I : Type*} [Fintype I] (u : I → I → Triple K)
    (v : I → Triple K) : I → Triple K := fun i j => ∑ k, contraction (u i k) (v k) j

def blockTwo : Fin 2 → Fin 2 → Triple K :=
  ![![![1,0,0], ![0,1,0]], ![![0,1,0], ![0,0,1]]]

def blockThree : Fin 3 → Fin 3 → Triple K :=
  ![![![0,1,0], ![1,0,0], ![0,0,1]], ![![1,0,0], 0, ![0,1,0]],
    ![0, ![0,0,1], ![0,1,0]]]

theorem blockTwo_kernel (x : Fin 2 → Triple K) (h : contractionSum blockTwo x = 0) : x = 0 := by
  have he (i : Fin 2) (j : Fin 3) := congrFun (congrFun h i) j
  have a := he 0 0
  have b := he 0 1
  have c := he 0 2
  have d := he 1 0
  have e := he 1 1
  have f := he 1 2
  simp [contractionSum, blockTwo, contraction, Fin.sum_univ_two] at a b c d e f
  funext i j
  fin_cases i <;> fin_cases j <;> simp_all

theorem blockThree_kernel (x : Fin 3 → Triple K) (h : contractionSum blockThree x = 0) : x = 0 := by
  have he (i j : Fin 3) := congrFun (congrFun h i) j
  have a := he 0 0
  have b := he 0 1
  have c := he 0 2
  have d := he 1 0
  have e := he 1 1
  have f := he 1 2
  have g := he 2 0
  have i := he 2 1
  have j := he 2 2
  simp [contractionSum, blockThree, contraction, Fin.sum_univ_three] at a b c d e f g i j
  funext m n
  fin_cases m <;> fin_cases n <;> simp_all

/-- Covectors whose assembled contractions have zero kernel. -/
def HasBlocks (K : Type*) [Field K] (I : Type*) [Fintype I] : Prop :=
  ∃ u : I → I → Triple K, ∀ v, contractionSum u v = 0 → v = 0

theorem HasBlocks.sum {I J : Type*} [Fintype I] [Fintype J]
    (hi : HasBlocks K I) (hj : HasBlocks K J) : HasBlocks K (I ⊕ J) := by
  obtain ⟨u, hu⟩ := hi
  obtain ⟨w, hw⟩ := hj
  let data : (I ⊕ J) → (I ⊕ J) → Triple K :=
    Sum.elim (fun i => Sum.elim (u i) (fun _ => 0)) (fun j => Sum.elim (fun _ => 0) (w j))
  refine ⟨data, fun v hv => ?_⟩
  have hz (x : Triple K) : contraction 0 x = 0 := by
    funext i
    fin_cases i <;> simp [contraction]
  have hI : contractionSum u (v ∘ Sum.inl) = 0 := by
    funext i t
    simpa [contractionSum, data, Fintype.sum_sum_type, hz] using
      congrFun (congrFun hv (Sum.inl i)) t
  have hJ : contractionSum w (v ∘ Sum.inr) = 0 := by
    funext j t
    simpa [contractionSum, data, Fintype.sum_sum_type, hz] using
      congrFun (congrFun hv (Sum.inr j)) t
  funext i
  cases i with
  | inl i => exact congrFun (hu _ hI) i
  | inr j => exact congrFun (hw _ hJ) j

theorem HasBlocks.of_equiv {I J : Type*} [Fintype I] [Fintype J]
    (e : I ≃ J) (h : HasBlocks K I) : HasBlocks K J := by
  obtain ⟨u, hu⟩ := h
  refine ⟨fun i j => u (e.symm i) (e.symm j), fun v hv => ?_⟩
  have hh : contractionSum u (v ∘ e) = 0 := by
    funext i t
    have he := congrFun (congrFun hv (e i)) t
    change (∑ j, contraction (u (e.symm (e i)) (e.symm j)) (v j) t) = 0 at he
    rw [Equiv.symm_apply_apply] at he
    rw [← e.sum_comp] at he
    simpa [contractionSum] using he
  funext j
  simpa using congrFun (hu _ hh) (e.symm j)

/-- Every number of blocks at least two can be realized over the coefficient field. -/
theorem hasBlocks_fin (a : ℕ) (ha : 2 ≤ a) : HasBlocks K (Fin a) := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    by_cases h2 : a = 2
    · subst a
      exact ⟨blockTwo, blockTwo_kernel⟩
    by_cases h3 : a = 3
    · subst a
      exact ⟨blockThree, blockThree_kernel⟩
    have hlt : a-2 < a := by omega
    let E : Fin 2 ⊕ Fin (a-2) ≃ Fin a :=
      finSumFinEquiv.trans (finCongr (by omega))
    exact (HasBlocks.sum ⟨blockTwo, blockTwo_kernel⟩ (ih _ hlt (by omega))).of_equiv E

section Geometry

variable {I : Type*} [Fintype I]
abbrev Space (K : Type*) (I : Type*) := (I → K) × Triple K

/-- The graph for column `i` of a block array; entry `j` is its covector on the old basis. -/
def graphMap (u : I → I → Triple K) (i : I) : Triple K →ₗ[K] Space K I where
  toFun x := (fun j => ∑ t, u j i t * x t, x)
  map_add' x y := by
    ext j <;> simp [mul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    ext j <;> simp [smul_eq_mul, Finset.mul_sum, mul_left_comm]

omit [Fintype I] in
theorem graphMap_injective (u : I → I → Triple K) (i : I) :
    Function.Injective (graphMap u i) :=
  fun _ _ h => congrArg Prod.snd h

/-- The mixed component on a decomposable wedge. -/
def crossAlternating : Space K I [⋀^Fin 2]→ₗ[K] (I → Triple K) where
  toFun v i j := (v 0).1 i * (v 1).2 j - (v 1).1 i * (v 0).2 j
  map_update_add' v t a b := by
    funext i j
    fin_cases t <;> simp [Function.update_of_ne, add_mul, mul_add] <;> ring
  map_update_smul' v t r a := by
    funext i j
    fin_cases t <;> simp [Function.update_of_ne, smul_eq_mul] <;> ring
  map_eq_zero_of_eq' v a b he hn := by
    funext i j
    fin_cases a <;> fin_cases b <;> first
    | contradiction
    | change v (0 : Fin 2) = v 1 at he
      simp [he]
    | change v (1 : Fin 2) = v 0 at he
      simp [he]

noncomputable def crossDetector :
    (⋀[K]^2 (Space K I)) →ₗ[K] (I → Triple K) :=
  alternatingMapLinearEquiv crossAlternating

omit [Fintype I] in
theorem crossDetector_apply (v : Fin 2 → Space K I) (i : I) (j : Fin 3) :
    crossDetector (ιMulti K 2 v) i j =
      (v 0).1 i * (v 1).2 j - (v 1).1 i * (v 0).2 j := by
  rw [crossDetector, alternatingMapLinearEquiv_apply_ιMulti]
  rfl

def unitVector (t : Fin 3) : Triple K := fun j => if j = t then 1 else 0

def cyclic (t : Fin 3) : Fin 2 → Triple K :=
  ![![unitVector 1, unitVector 2], ![unitVector 2, unitVector 0], ![unitVector 0, unitVector 1]] t

noncomputable def graphWedge (u : I → I → Triple K) (i : I) (t : Fin 3) :
    ⋀[K]^2 (Space K I) :=
  ιMulti K 2 (graphMap u i ∘ cyclic t)

noncomputable def graphAssembly (u : I → I → Triple K) :
    (I → Triple K) →ₗ[K] (⋀[K]^2 (Space K I)) :=
  ∑ i, ∑ t, ((LinearMap.proj t : Triple K →ₗ[K] K).comp
    (LinearMap.proj i : (I → Triple K) →ₗ[K] Triple K)).smulRight (graphWedge u i t)

theorem crossDetector_graphAssembly (u : I → I → Triple K) (x : I → Triple K) :
    crossDetector (graphAssembly u x) = contractionSum u x := by
  funext i j
  simp only [graphAssembly, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, map_sum, map_smul, Finset.sum_apply]
  rw [contractionSum]
  apply Finset.sum_congr rfl
  intro k _
  change (∑ t, x k t * crossDetector (graphWedge u k t) i j) =
    contraction (u i k) (x k) j
  simp only [graphWedge, Fin.sum_univ_three, crossDetector_apply]
  fin_cases j <;> simp [Function.comp_apply, graphMap, cyclic, unitVector, contraction, Fin.sum_univ_three]
    <;> ring

theorem graphAssembly_injective_mod_cross {u : I → I → Triple K}
    (hu : ∀ x, contractionSum u x = 0 → x = 0) :
    Function.Injective (crossDetector.comp (graphAssembly u)) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro x hx
  exact hu _ ((crossDetector_graphAssembly u x).symm.trans hx)

theorem crossDetector_surjective (u : I → I → Triple K)
    (hu : ∀ x, contractionSum u x = 0 → x = 0) :
    Function.Surjective (crossDetector (K := K) (I := I)) := by
  have h := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := crossDetector.comp (graphAssembly u)) rfl).mp (graphAssembly_injective_mod_cross hu)
  exact Function.Surjective.of_comp h

noncomputable def oldPower : Submodule K (⋀[K]^2 (Space K I)) :=
  (map 2 (LinearMap.inl K (I → K) (Triple K))).range

noncomputable def basePower : Submodule K (⋀[K]^2 (Space K I)) :=
  (map 2 (LinearMap.inr K (I → K) (Triple K))).range

theorem powerPiece_range {X Y : Type*} [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] (f : X →ₗ[K] Y) (q : ℕ) :
    powerPiece f.range q = (map q f).range := by
  rw [powerPiece_eq_range]
  have hf : f.range.subtype.comp f.rangeRestrict = f := rfl
  conv_rhs => rw [← hf, map_comp, LinearMap.range_comp]
  rw [LinearMap.range_eq_top.mpr (map_surjective (n := q) f.surjective_rangeRestrict),
    Submodule.map_top]

omit [Fintype I] in
theorem oldPower_le_ker :
    (oldPower (K := K) (I := I)) ≤ (crossDetector (K := K) (I := I)).ker := by
  have h : crossDetector.comp (map 2 (LinearMap.inl K (I → K) (Triple K))) = 0 := by
    ext v i j
    change crossDetector (map 2 (LinearMap.inl K (I → K) (Triple K)) (ιMulti K 2 v)) i j = 0
    rw [map_apply_ιMulti, crossDetector_apply]
    simp
  exact LinearMap.range_le_ker_iff.mpr h

omit [Fintype I] in
theorem basePower_le_ker :
    (basePower (K := K) (I := I)) ≤ (crossDetector (K := K) (I := I)).ker := by
  have h : crossDetector.comp (map 2 (LinearMap.inr K (I → K) (Triple K))) = 0 := by
    ext v i j
    change crossDetector (map 2 (LinearMap.inr K (I → K) (Triple K)) (ιMulti K 2 v)) i j = 0
    rw [map_apply_ιMulti, crossDetector_apply]
    simp
  exact LinearMap.range_le_ker_iff.mpr h

omit [Fintype I] in
theorem disjoint_old_base : Disjoint (oldPower (K := K) (I := I)) basePower := by
  let p := map 2 (LinearMap.snd K (I → K) (Triple K))
  have h₁ : p.comp (map 2 (LinearMap.inl K (I → K) (Triple K))) = 0 := by
    rw [show p = _ from rfl, ← map_comp]
    have he : (LinearMap.snd K (I → K) (Triple K)).comp
        (LinearMap.inl K (I → K) (Triple K)) = 0 := by ext; rfl
    rw [he]
    ext v
    simp
  have h₂ : p.comp (map 2 (LinearMap.inr K (I → K) (Triple K))) = LinearMap.id := by
    rw [show p = _ from rfl, ← map_comp, LinearMap.snd_comp_inr, map_id]
  rw [Submodule.disjoint_def]
  rintro x ⟨v, rfl⟩ hx
  have hz : p (map 2 (LinearMap.inl K (I → K) (Triple K)) v) = 0 :=
    LinearMap.congr_fun h₁ v
  obtain ⟨w, hw⟩ := hx
  have hwp : p (map 2 (LinearMap.inr K (I → K) (Triple K)) w) = w :=
    LinearMap.congr_fun h₂ w
  rw [hw, hz] at hwp
  rw [← hw, ← hwp, map_zero]

omit [Fintype I] in
theorem finrank_basePower : finrank K (basePower (K := K) (I := I)) = 3 := by
  rw [basePower, LinearMap.finrank_range_of_inj (map_injective_field LinearMap.inr_injective),
    finrank_eq, Module.finrank_pi, Fintype.card_fin]
  decide

theorem graphAssembly_range_le (u : I → I → Triple K) :
    (graphAssembly u).range ≤ ⨆ i, powerPiece (graphMap u i).range 2 := by
  rintro _ ⟨x, rfl⟩
  rw [graphAssembly]
  simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.comp_apply,
    LinearMap.proj_apply]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j _
  apply Submodule.smul_mem
  apply (le_iSup (fun i => powerPiece (graphMap u i).range 2) i)
  rw [powerPiece_range, graphWedge, ← map_apply_ιMulti]
  exact LinearMap.mem_range_self _ _

/-- Adjoining the base plane and the graph planes contributes their full
nominal dimension even in the presence of any span in the old exterior square. -/
theorem finrank_graph_extension_le (u : I → I → Triple K)
    (hu : ∀ x, contractionSum u x = 0 → x = 0)
    (S : Submodule K (⋀[K]^2 (Space K I))) (hS : S ≤ oldPower) :
    finrank K S + 3 * (Fintype.card I + 1) ≤
      finrank K ↥(S ⊔ basePower ⊔ ⨆ i, powerPiece (graphMap u i).range 2) := by
  let T := S ⊔ basePower
  let F := graphAssembly u
  have ht : T ≤ crossDetector.ker :=
    sup_le (hS.trans oldPower_le_ker) basePower_le_ker
  have hi := graphAssembly_injective_mod_cross hu
  have hdis : Disjoint T F.range := by
    rw [Submodule.disjoint_def]
    rintro _ hz ⟨x,rfl⟩
    have hx : x = 0 := hi ((LinearMap.mem_ker.mp (ht hz)).trans (map_zero _).symm)
    simp [hx]
  have hTf : finrank K T = finrank K S + 3 := by
    have hh := Submodule.finrank_sup_add_finrank_inf_eq S (basePower (K := K) (I := I))
    rw [(disjoint_old_base.mono_left hS).eq_bot, finrank_bot, add_zero, finrank_basePower] at hh
    exact hh
  have hiF : Function.Injective F := fun _ _ hx => hi (congrArg crossDetector hx)
  have hF : finrank K F.range = Fintype.card I * 3 := by
    rw [LinearMap.finrank_range_of_inj hiF,
      Module.finrank_pi_fintype]
    simp [Triple]
  have he := Submodule.finrank_sup_add_finrank_inf_eq T F.range
  rw [hdis.eq_bot, finrank_bot, add_zero, hTf, hF] at he
  have hle := Submodule.finrank_mono (sup_le_sup_left (graphAssembly_range_le u) T)
  change finrank K ↥(T ⊔ F.range) ≤ finrank K ↥(T ⊔ ⨆ i, powerPiece (graphMap u i).range 2) at hle
  change finrank K S + 3 * (Fintype.card I + 1) ≤
    finrank K ↥(T ⊔ ⨆ i, powerPiece (graphMap u i).range 2)
  rw [he] at hle
  omega

/-- Universal graph extension, in coordinates on the old summand. -/
theorem exists_graph_extension (a : ℕ) (ha : 2 ≤ a) :
    ∃ u : Fin a → Fin a → Triple K,
      ∀ S : Submodule K (⋀[K]^2 (Space K (Fin a))), S ≤ oldPower →
        finrank K S + 3 * (a + 1) ≤
          finrank K ↥(S ⊔ basePower ⊔ ⨆ i, powerPiece (graphMap u i).range 2) := by
  obtain ⟨u, hu⟩ := hasBlocks_fin (K := K) a ha
  exact ⟨u, fun S hS => by
    simpa only [Fintype.card_fin] using finrank_graph_extension_le u hu S hS⟩

end Geometry

end

end ThreePlane
