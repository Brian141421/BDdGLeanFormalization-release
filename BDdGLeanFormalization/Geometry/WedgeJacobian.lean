module

public import BDdGLeanFormalization.Geometry.ImageDimension
public import BDdGLeanFormalization.GeneralDegree.FrameRank
import Mathlib.Tactic

/-! # The polynomial wedge-sum map and its Jacobian -/

open Module MvPolynomial Matrix Set.powersetCard exteriorPower

namespace BDD.Geometry

@[expose] public section

variable {K : Type*} [Field K]

/-- Leibniz's formula with all but one potentially nonconstant factor. -/
private theorem pderiv_prod_single {σ T : Type*} [DecidableEq T]
    {i : σ} (s : Finset T) (t : T) (f : T → MvPolynomial σ K)
    (h : ∀ j ∈ s, j ≠ t → pderiv i (f j) = 0) (ht : t ∈ s) :
    pderiv i (∏ j ∈ s, f j) = pderiv i (f t) * ∏ j ∈ s.erase t, f j := by
  have hz : pderiv i (∏ j ∈ s.erase t, f j) = 0 := by
    have h' : ∀ j ∈ s.erase t, pderiv i (f j) = 0 := fun j hj =>
      h j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)
    generalize s.erase t = u at h' ⊢
    induction u using Finset.induction_on with
    | empty => simp
    | insert a u hau ih =>
      rw [Finset.prod_insert hau, pderiv_mul, h' a (Finset.mem_insert_self _ _),
        ih (fun j hj => h' j (Finset.mem_insert_of_mem hj)), zero_mul, mul_zero, add_zero]
  rw [← Finset.mul_prod_erase s f ht, pderiv_mul, hz, mul_zero, add_zero]

/-- Signed minors of one frame, in the ordered exterior basis. -/
noncomputable def framePlucker {p n r : ℕ} (l : Fin r) (s : Set.powersetCard (Fin n) (p+1)) :
    MvPolynomial (Fin r × Fin (p+1) × Fin n) K :=
  (Matrix.of fun i j : Fin (p+1) => X (l,i,ofFinEmbEquiv.symm s j)).det

/-- Coordinate polynomials of the sum of the decomposable wedges. -/
noncomputable def wedgeSum {p n r : ℕ} (s : Set.powersetCard (Fin n) (p+1)) :
    MvPolynomial (Fin r × Fin (p+1) × Fin n) K :=
  ∑ l, framePlucker l s

theorem eval_wedgeSum {p n r : ℕ} (x : Fin r × Fin (p+1) × Fin n → K)
    (s : Set.powersetCard (Fin n) (p+1)) :
    eval x (wedgeSum s) = ((Pi.basisFun K (Fin n)).exteriorPower (p+1)).repr
      (∑ l : Fin r, ιMulti K (p+1) (fun i j => x (l,i,j))) s := by
  rw [wedgeSum, map_sum, map_sum, Finset.sum_apply']
  apply Finset.sum_congr rfl
  intro l _
  rw [repr_ιMulti_eq_det, framePlucker, RingHom.map_det]
  congr 1
  ext i j
  simp

set_option maxHeartbeats 1200000 in
private theorem pderiv_framePlucker {p n r : ℕ} (s : Set.powersetCard (Fin n) (p+1))
    (l m : Fin r) (i : Fin (p+1)) (k : Fin n) :
    pderiv (m,i,k) (framePlucker (K := K) l s) =
      if l=m then GeneralDegree.polynomialMatrix K p n r s (m,i,k) else 0 := by
  classical
  let phi := ofFinEmbEquiv.symm s
  rw [framePlucker, Matrix.det_apply]
  simp only [map_sum, Units.smul_def, map_zsmul, Matrix.of_apply]
  by_cases hl : l = m
  · subst l
    rw [ite_eq_left rfl]
    change (∑ e : Equiv.Perm (Fin (p+1)), (Equiv.Perm.sign e : ℤ) •
        pderiv (m,i,k) (∏ j, X (m,e j,phi j))) =
      ((Matrix.of fun a b : Fin (p+1) =>
        if a=i then (if phi b=k then 1 else 0) else X (m,a,phi b))).det
    rw [Matrix.det_apply]
    apply Finset.sum_congr rfl
    intro e _
    congr 1
    let t := e.symm i
    have ht : e t = i := e.apply_symm_apply i
    have hne (j : Fin (p+1)) (hj : j ≠ t) : e j ≠ i := fun h => hj (e.injective (h.trans ht.symm))
    have hP (j : Fin (p+1)) (hj : j ≠ t) :
        pderiv (m,i,k) (X (m,e j,phi j) : MvPolynomial _ K) = 0 :=
      pderiv_X_of_ne (fun h => hne j hj (congrArg (fun v : Fin r × Fin (p+1) × Fin n => v.2.1) h))
    rw [pderiv_prod_single _ t _ (fun j _ hj => hP j hj) (Finset.mem_univ _)]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t)]
    simp only [Matrix.of_apply, ht, ite_true, pderiv_X, Pi.single_apply, Prod.mk.injEq,
      true_and]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [ite_eq_right (fun hh => hne j (Finset.ne_of_mem_erase hj) hh)]
  · rw [ite_eq_right hl]
    apply Finset.sum_eq_zero
    intro e _
    have h : pderiv (m,i,k) (∏ j : Fin (p+1), (X (l,e j,phi j) : MvPolynomial _ K)) = 0 := by
      let t := e.symm i
      have hz (j : Fin (p+1)) : pderiv (m,i,k) (X (l,e j,phi j) : MvPolynomial _ K) = 0 :=
        pderiv_X_of_ne (fun hh => hl (congrArg Prod.fst hh))
      rw [pderiv_prod_single _ t _ (fun j _ _ => hz j) (Finset.mem_univ _), hz, zero_mul]
    change (Equiv.Perm.sign e : ℤ) • _ = _
    rw [h, smul_zero]

/-- Differentiating by a coordinate of a frame row replaces precisely that
row by the corresponding basis vector. The full Jacobian is the tangent matrix. -/
theorem jacobian_wedgeSum_eq_tangentMatrix (K : Type*) [Field K] (p n r : ℕ) :
    jacobian (wedgeSum (K := K) (p := p) (n := n) (r := r)) =
      GeneralDegree.polynomialMatrix K p n r := by
  classical
  apply Matrix.ext
  intro s c
  obtain ⟨m,i,k⟩ := c
  change pderiv (m,i,k) (∑ l, framePlucker (K := K) l s) = _
  rw [map_sum]
  simp_rw [pderiv_framePlucker]
  simp

theorem wedgeSum_genericJacobian_rank (K : Type*) [Field K] (p n r : ℕ) :
    PolynomialRank.maxRank (jacobian (wedgeSum (K := K) (p := p) (n := n) (r := r))) =
      GeneralDegree.fullGenericRank K p n r := by
  rw [jacobian_wedgeSum_eq_tangentMatrix, GeneralDegree.fullGenericRank]

/-- The affine closure of sums of decomposable wedges has the generic tangent
rank as its Krull dimension. -/
theorem wedgeSum_image_dimension (K : Type*) [Field K] [CharZero K] (p n r : ℕ) :
    ringKrullDim (imageCoordinateRing (wedgeSum (K := K) (p := p) (n := n) (r := r))) =
      GeneralDegree.fullGenericRank K p n r := by
  rw [polynomialImage_dimension, wedgeSum_genericJacobian_rank]

end

end BDD.Geometry
