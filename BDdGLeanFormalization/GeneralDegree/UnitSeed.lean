module

public import BDdGLeanFormalization.GeneralDegree.UnitTransfer
public import BDdGLeanFormalization.GeneralDegree.QuarticWitness
import BDdGLeanFormalization.TangentCoordinates
import Mathlib.Tactic

/-! # The coordinate planes and the diagonal graph in dimension eight -/

open Module exteriorPower Set
open scoped BigOperators

namespace BDD.GeneralDegree.UnitTransfer

@[expose] public section

variable (K : Type*) [Field K]

/-- Coordinate basis vectors in the first and second summands. -/
def seedE (i : Fin 4) : Fin 8 → K := Pi.single (Fin.castLE (by decide) i) 1

def seedF (i : Fin 4) : Fin 8 → K := Pi.single (Fin.natAdd 4 i) 1

/-- The three frames underlying the unit block. -/
def seedFrame (p : Fin 3) : Fin 4 → Fin 8 → K :=
  if p = 0 then seedE K else if p = 1 then seedF K else seedE K + seedF K

noncomputable def seedPlane (p : Fin 3) : Submodule K (Fin 8 → K) :=
  Submodule.span K (range (seedFrame K p))

private theorem seedFrame_eq_quartic :
    seedFrame K = fun i j k => (quarticFrame (Fin.castLE (by decide : 3 ≤ 5) i) j k : K) := by
  funext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [seedFrame, seedE, seedF, quarticFrame, Pi.add_apply, Pi.single_apply, Fin.ext_iff,
      Fin.castLE, Fin.natAdd]

/-- Exact tangent rank at the actual unit frames, using the previously
certified quartic rank bounds. -/
theorem seed_tangent_rank [CharZero K] :
    finrank K ↥(⨆ i, wedgePiece (seedPlane K i) 3) = 50 := by
  change finrank K (tangentSpan (seedFrame K)) = 50
  rw [← rank_frameMatrix, seedFrame_eq_quartic]
  exact le_antisymm (quartic_normal_three_upper K) (quartic_normal_three_lower K)

noncomputable def radial (p : Fin 3) : ⋀[K]^4 (Fin 8 → K) :=
  ιMulti K 4 (seedFrame K p)

noncomputable def replacement (p : Fin 3) (i : Fin 4) (v : Fin 8 → K) :
    ⋀[K]^4 (Fin 8 → K) :=
  ιMulti K 4 (Function.update (seedFrame K p) i v)

private theorem replacement_mem (p : Fin 3) (i : Fin 4) (v : Fin 8 → K) :
    replacement K p i v ∈ wedgePiece (seedPlane K p) 3 := by
  rw [seedPlane, wedgePiece_eq_span_replacements]
  exact Submodule.subset_span ⟨(i, v), rfl⟩

private theorem radial_mem (p : Fin 3) : radial K p ∈ wedgePiece (seedPlane K p) 3 := by
  simpa [radial, replacement] using replacement_mem K p 0 (seedFrame K p 0)

/-- An explicit tangent relation. Its third component is the sum of the four
graph-frame derivatives minus twice the graph's radial wedge. -/
noncomputable def seedRelation (p : Fin 3) : ⋀[K]^4 (Fin 8 → K) :=
  if p = 0 then radial K 0 + radial K 0 + ∑ i, replacement K 0 i (seedF K i)
  else if p = 1 then -(radial K 1 + radial K 1 + ∑ i, replacement K 1 i (seedE K i))
  else (∑ i, replacement K 2 i (seedF K i)) - (radial K 2 + radial K 2)

theorem seedRelation_mem (p : Fin 3) :
    seedRelation K p ∈ wedgePiece (seedPlane K p) 3 := by
  fin_cases p <;> norm_num [seedRelation]
  · exact Submodule.add_mem _ (Submodule.add_mem _ (radial_mem K 0) (radial_mem K 0))
      (Submodule.sum_mem _ fun i _ => replacement_mem K 0 i _)
  · exact Submodule.add_mem _ (Submodule.neg_mem _
      (Submodule.sum_mem _ fun i _ => replacement_mem K 1 i _))
      (Submodule.add_mem _ (Submodule.neg_mem _ (radial_mem K 1))
        (Submodule.neg_mem _ (radial_mem K 1)))
  · exact Submodule.sub_mem _ (Submodule.sum_mem _ fun i _ => replacement_mem K 2 i _)
      (Submodule.add_mem _ (radial_mem K 2) (radial_mem K 2))

/-- Verification of the signed relation by multilinear expansion in the
exterior algebra. Each of the sixteen ordered words cancels. -/
theorem seedRelation_sum : ∑ i, seedRelation K i = 0 := by
  apply Subtype.ext
  simp [Fin.sum_univ_three, Fin.sum_univ_four, seedRelation, radial, replacement, seedFrame,
    exteriorPower.ιMulti, ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply,
    Matrix.vecTail, Pi.add_apply, Function.update]
  noncomm_ring

/-- Select one coordinate from each pair of basis vectors with the same index. -/
private def seedIndex (f : Bool) (i : Fin 4) : Fin 8 :=
  if f then Fin.natAdd 4 i else Fin.castLE (by decide) i

private theorem seedIndex_eq {f g : Bool} {i j : Fin 4} :
    seedIndex f i = seedIndex g j ↔ f = g ∧ i = j := by
  cases f <;> cases g <;> simp [seedIndex, Fin.ext_iff] <;> omega

private theorem seedE_apply (f : Bool) (i j : Fin 4) :
    seedE K i (seedIndex f j) = if f = false ∧ j = i then 1 else 0 := by
  rw [seedE, Pi.single_apply]
  change (if seedIndex f j = seedIndex false i then 1 else 0) = _
  simp only [seedIndex_eq]

private theorem seedF_apply (f : Bool) (i j : Fin 4) :
    seedF K i (seedIndex f j) = if f = true ∧ j = i then 1 else 0 := by
  rw [seedF, Pi.single_apply]
  change (if seedIndex f j = seedIndex true i then 1 else 0) = _
  simp only [seedIndex_eq]

private def weightedFrame (a b : Fin 4 → K) (i : Fin 4) : Fin 8 → K :=
  a i • seedE K i + b i • seedF K i

private noncomputable def probe (mask : Fin 4 → Bool) :
    Module.Dual K (⋀[K]^4 (Fin 8 → K)) :=
  pairingDual K (Fin 8 → K) 4
    (ιMulti K 4 (fun j => LinearMap.proj (R := K) (seedIndex (mask j) j)))

private theorem probe_weighted (mask : Fin 4 → Bool) (a b : Fin 4 → K) :
    probe K mask (ιMulti K 4 (weightedFrame K a b)) =
      ∏ i, if mask i then b i else a i := by
  rw [probe, pairingDual_ιMulti_ιMulti, ← Matrix.det_diagonal]
  congr 1
  ext i j
  simp only [Matrix.of_apply, LinearMap.proj_apply, weightedFrame, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.diagonal_apply]
  rw [seedE_apply, seedF_apply]
  rcases eq_or_ne i j with rfl | hij
  · cases mask i <;> simp
  · simp [hij, Ne.symm hij]

private theorem weightedFrame_update_two (i : Fin 4) :
    Function.update (seedFrame K 2) i (seedF K i) =
      weightedFrame K (Function.update 1 i 0) 1 := by
  funext j
  rcases eq_or_ne j i with rfl | h
  · simp [weightedFrame]
  · simp [seedFrame, weightedFrame, Function.update_of_ne h]

private theorem radial_as_weighted (p : Fin 3) :
    seedFrame K p = weightedFrame K (if p = 1 then 0 else 1) (if p = 0 then 0 else 1) := by
  fin_cases p <;> funext i <;> simp [seedFrame, weightedFrame]

private theorem probe_radial (mask : Fin 4 → Bool) (p : Fin 3) :
    probe K mask (radial K p) =
      ∏ i, if mask i then (if p = 0 then 0 else 1) else (if p = 1 then 0 else 1) := by
  rw [radial, radial_as_weighted, probe_weighted]
  by_cases h₀ : p = 0 <;> by_cases h₁ : p = 1 <;> simp [h₀, h₁]

private theorem probe_replacement_two (mask : Fin 4 → Bool) (j : Fin 4) :
    probe K mask (replacement K 2 j (seedF K j)) = if mask j then 1 else 0 := by
  rw [replacement, weightedFrame_update_two, probe_weighted]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  have he : (∏ i ∈ Finset.univ.erase j,
      if mask i then (1 : K) else Function.update (1 : Fin 4 → K) j 0 i) = 1 := by
    apply Finset.prod_eq_one
    intro i hi
    simp [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  simp only [Pi.one_apply] at *
  rw [he, mul_one]
  cases mask j <;> simp

/-- Each frame consists of four independent vectors. -/
theorem seedPlane_finrank (p : Fin 3) : finrank K (seedPlane K p) = 4 := by
  have hl : LinearIndependent K (seedFrame K p) := by
    rw [Fintype.linearIndependent_iff]
    intro a ha j
    have h := congrFun ha (seedIndex (decide (p = 1)) j)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
    have he (i : Fin 4) : seedFrame K p i (seedIndex (decide (p = 1)) j) =
        if j = i then 1 else 0 := by
      fin_cases p <;> simp [seedFrame, Pi.add_apply, seedE_apply, seedF_apply]
    simp_rw [he, mul_ite, mul_one, mul_zero] at h
    simpa using h
  rw [seedPlane, finrank_span_eq_card hl, Fintype.card_fin]

private theorem radial_span (p : Fin 3) :
    powerPiece (seedPlane K p) 4 = K ∙ radial K p := by
  have hm : radial K p ∈ powerPiece (seedPlane K p) 4 := by
    rw [powerPiece_eq_range]
    let v (i : Fin 4) : seedPlane K p :=
      ⟨seedFrame K p i, Submodule.subset_span (mem_range_self i)⟩
    exact ⟨ιMulti K 4 v, map_apply_ιMulti _ _⟩
  have hn : radial K p ≠ 0 := by
    intro h
    have he := congrArg (probe K (fun _ => decide (p = 1))) h
    fin_cases p <;> simp [probe_radial] at he
  apply (Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hm) ?_).symm
  rw [finrank_radial _ (seedPlane_finrank K p), finrank_span_singleton hn]

private def singleMask (j : Fin 4) : Bool := decide (j = 0)

private def doubleMask (j : Fin 4) : Bool := decide (j = 0 ∨ j = 1)

/-- Two coefficient probes annihilate the radial sum after subtraction, but
on the graph component of the tangent relation their difference is `-1`. -/
theorem seedRelation_outside_radial :
    seedRelation K 2 ∉ ⨆ i, powerPiece (seedPlane K i) 4 := by
  let L := probe K singleMask - probe K doubleMask
  have hz (p : Fin 3) : L (radial K p) = 0 := by
    fin_cases p <;> norm_num [L, singleMask, doubleMask, probe_radial, Fin.prod_univ_four]
  have hle : (⨆ i, powerPiece (seedPlane K i) 4) ≤ LinearMap.ker L := by
    apply iSup_le
    intro p
    rw [radial_span, Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
    exact hz p
  intro hm
  have h := hle hm
  rw [LinearMap.mem_ker] at h
  simp only [seedRelation, Fin.reduceEq, ite_false, map_sub, map_add, map_sum, hz,
    add_zero, sub_zero] at h
  simp only [Fin.sum_univ_four, L, LinearMap.sub_apply, probe_replacement_two] at h
  norm_num [Fin.sum_univ_four, singleMask, doubleMask] at h

/-- The three radial lines are independent. -/
theorem seed_radial_rank :
    finrank K ↥(⨆ i, powerPiece (seedPlane K i) 4) = 3 := by
  have hi : LinearIndependent K (radial K) := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have he := congrArg (probe K fun _ => false) ha
    have hf := congrArg (probe K fun _ => true) ha
    have hm := congrArg (probe K singleMask) ha
    simp only [map_zero, Fin.sum_univ_three] at he hf hm
    have hz : a 2 = 0 := by
      simpa [probe_radial, singleMask, Fin.prod_univ_four] using hm
    have he' : a 0 = 0 := by simpa [probe_radial, hz] using he
    have hf' : a 1 = 0 := by simpa [probe_radial, hz] using hf
    intro j
    fin_cases j
    · exact he'
    · exact hf'
    · exact hz
  have hs : (⨆ i, powerPiece (seedPlane K i) 4) = Submodule.span K (range (radial K)) := by
    simp_rw [radial_span, Submodule.iSup_span, ← Set.iUnion_singleton_eq_range]
  rw [hs, finrank_span_eq_card hi, Fintype.card_fin]

/-- Tilting only the graph plane gives a direction in the true hyperplane
kernel, outside the span of the three ordinary cone pieces. -/
theorem seed_motion_transfer :
    let W := fun i => (seedPlane K i).map (LinearMap.inl K (Fin 8 → K) K)
    let u := fun i : Fin 3 => if i = 2 then ((0, 1) : (Fin 8 → K) × K) else 0
    let y := Hyperplane.join 4 (0, seedRelation K 2)
    y ∉ (⨆ i, wedgePiece (W i) 4) ∧
      Hyperplane.join 4 (y, 0) ∈ ⨆ i, wedgePiece (Hyperplane.outside (W i) (u i)) 4 :=
  relation_transfer_new_direction (seedPlane K) (seedRelation K) 2 (seedRelation_mem K)
    (seedRelation_sum K) (seedRelation_outside_radial K)

end

end BDD.GeneralDegree.UnitTransfer
