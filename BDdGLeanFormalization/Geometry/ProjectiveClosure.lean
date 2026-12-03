module

public import BDdGLeanFormalization.Geometry.SecantCone
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-! # Projective closure of scalar-stable affine point sets -/

open MvPolynomial Module exteriorPower

namespace BDD.Geometry

@[expose] public section

variable {K τ : Type*} [Field K]

/-- Stability under all scalar dilations, including the zero dilation. -/
def ScalarCone (S : Set (τ → K)) : Prop :=
  ∀ ⦃x⦄, x ∈ S → ∀ a : K, a • x ∈ S

/-- A polynomial equation on a cone yields its homogeneous equations. -/
theorem homogeneousComponent_mem_pointIdeal [Infinite K] {S : Set (τ → K)}
    (hS : ScalarCone S) {f : MvPolynomial τ K} (hf : f ∈ pointIdeal S) (n : ℕ) :
    homogeneousComponent n f ∈ pointIdeal S := by
  classical
  rw [mem_pointIdeal]
  intro x hx
  let coeffs := fun j : ℕ => eval x (homogeneousComponent j f)
  let P : Polynomial K := ∑ j ∈ Finset.range (f.totalDegree+1), Polynomial.monomial j (coeffs j)
  have he (a : K) : P.eval a = eval (a • x) f := by
    conv_rhs => rw [← sum_homogeneousComponent f]
    change (Polynomial.evalRingHom a) P = _
    simp only [P, map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_monomial]
    apply Finset.sum_congr rfl
    intro j _
    rw [(homogeneousComponent_isHomogeneous j f).eval_smul, mul_comm]
  have hp : P = 0 := Polynomial.funext fun a => by
    rw [he, Polynomial.eval_zero]
    exact mem_pointIdeal.mp hf _ (hS hx a)
  have hc := congrArg (fun g : Polynomial K => g.coeff n) hp
  by_cases hn : n < f.totalDegree+1
  · change (Polynomial.lcoeff K n) P = 0 at hc
    simpa only [P, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_monomial_apply,
      Finset.sum_ite_eq', Finset.mem_range, hn, ite_true, coeffs] using hc
  · rw [homogeneousComponent_eq_zero (φ := f) (n := n) (by omega), map_zero]

theorem pointZeroSet_scalarCone {S : Set (τ → K)} [Infinite K] (hS : ScalarCone S) :
    ScalarCone (pointZeroSet (pointIdeal S)) := by
  intro x hx a f hf
  rw [← sum_homogeneousComponent f, map_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [(homogeneousComponent_isHomogeneous j f).eval_smul,
    hx _ (homogeneousComponent_mem_pointIdeal hS hf j), mul_zero]

/-- Projective Zariski closure on rational points, given by homogeneous
equations in the ambient coordinates. -/
def projectiveClosure (T : Set (Projectivization K (τ → K))) :
    Set (Projectivization K (τ → K)) :=
  {z | ∀ (f : MvPolynomial τ K) (j : ℕ), f.IsHomogeneous j →
    (∀ y ∈ T, eval y.rep f = 0) → eval z.rep f = 0}

/-- Projectivize a scalar-stable set via its nonzero representatives. -/
def projectivize (S : Set (τ → K)) : Set (Projectivization K (τ → K)) :=
  {z | z.rep ∈ S}

theorem mem_projectivize_mk {S : Set (τ → K)} (hS : ScalarCone S)
    {x : τ → K} (hx : x ≠ 0) :
    Projectivization.mk K x hx ∈ projectivize S ↔ x ∈ S := by
  obtain ⟨a,ha⟩ := Projectivization.exists_smul_eq_mk_rep K x hx
  change (Projectivization.mk K x hx).rep ∈ S ↔ x ∈ S
  rw [← ha]
  constructor
  · intro h
    have he := hS h (↑a⁻¹ : K)
    simpa only [← Units.smul_def, inv_smul_smul] using he
  · intro h
    exact hS h (a : K)

/-- Closing a cone in affine coordinates and projectivizing gives the closure
defined by the homogeneous equations on its projective points. -/
theorem projectiveClosure_projectivize [Infinite K] {S : Set (τ → K)}
    (hS : ScalarCone S) (hpoint : ∃ x ∈ S, x ≠ 0) :
    projectiveClosure (projectivize S) = projectivize (pointZeroSet (pointIdeal S)) := by
  ext z
  change (∀ (f : MvPolynomial τ K) (j : ℕ), f.IsHomogeneous j →
    (∀ y ∈ projectivize S, eval y.rep f = 0) → eval z.rep f = 0) ↔
    ∀ f ∈ pointIdeal S, eval z.rep f = 0
  constructor
  · intro hz f hf
    rw [← sum_homogeneousComponent f, map_sum]
    apply Finset.sum_eq_zero
    intro j _
    apply hz _ j (homogeneousComponent_isHomogeneous j f)
    intro y hy
    exact mem_pointIdeal.mp (homogeneousComponent_mem_pointIdeal hS hf j) _ hy
  · intro hz f j hf hvan
    apply hz
    rw [mem_pointIdeal]
    have hnonzero (x : τ → K) (hx : x ∈ S) (hx' : x ≠ 0) : eval x f = 0 := by
      have hv := hvan (Projectivization.mk K x hx') ((mem_projectivize_mk hS hx').mpr hx)
      obtain ⟨a,ha⟩ := Projectivization.exists_smul_eq_mk_rep K x hx'
      rw [← ha, Units.smul_def, hf.eval_smul] at hv
      exact (mul_eq_zero.mp hv).resolve_left (pow_ne_zero _ a.ne_zero)
    intro x hx
    by_cases hx' : x = 0
    · obtain ⟨y,hy,hy'⟩ := hpoint
      rw [hx', ← zero_smul K y, hf.eval_smul, hnonzero y hy hy', mul_zero]
    · exact hnonzero x hx hx'

/-- Scalar stability of sums of decomposable wedges. -/
theorem smul_mem_wedgeSums {p n r : ℕ} {z : ⋀[K]^(p+1) (Fin n → K)}
    (hz : z ∈ wedgeSums K p n r) (a : K) : a • z ∈ wedgeSums K p n r := by
  obtain ⟨v,rfl⟩ := hz
  refine ⟨fun l => Function.update (v l) 0 (a • v l 0), ?_⟩
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [AlternatingMap.map_update_smul, Function.update_eq_self]

/-- The affine secant points in exterior coordinates, before closure. -/
noncomputable def affineSecantPoints (K : Type*) [Field K] (p n r : ℕ) :
    Set (Set.powersetCard (Fin n) (p+1) → K) :=
  polynomialImage (wedgeSum (K := K) (p := p) (n := n) (r := r))

theorem affineSecantPoints_scalarCone (K : Type*) [Field K] (p n r : ℕ) :
    ScalarCone (affineSecantPoints K p n r) := by
  unfold affineSecantPoints
  rw [polynomialImage_wedgeSum]
  rintro _ ⟨y,hy,rfl⟩ a
  refine ⟨a • y, smul_mem_wedgeSums hy a, ?_⟩
  ext j
  let E := (Pi.basisFun K (Fin n)).exteriorPower (p+1)
  change E.repr (a • y) j = a • E.repr y j
  rw [map_smul, Finsupp.smul_apply]

/-- Each exterior coordinate is nonzero on a coordinate wedge in the secant set. -/
theorem affineSecantPoints_coord_one (K : Type*) [Field K] {p n r : ℕ}
    (t : Set.powersetCard (Fin n) (p+1)) (hr : 0 < r) :
    ∃ x ∈ affineSecantPoints K p n r, x t = 1 := by
  classical
  let b := Pi.basisFun K (Fin n)
  let f := exteriorPower.ιMulti (M := Fin n → K) K (p+1)
  let e := Set.powersetCard.ofFinEmbEquiv.symm t
  let E := b.exteriorPower (p+1)
  let l₀ : Fin r := ⟨0,hr⟩
  let v : Fin r → Fin (p+1) → Fin n → K := fun l => if l = l₀ then b ∘ e else 0
  have he : f (b ∘ e) = E t := (exteriorPower.basis_apply K (p+1) b t).symm
  have hz (l : Fin r) (hl : l ≠ l₀) : f (v l) = 0 := by
    simp [v, hl, f]
  have hmem : E t ∈ wedgeSums K p n r := by
    refine ⟨v, ?_⟩
    change (∑ l, f (v l)) = E t
    rw [Finset.sum_eq_single l₀ (fun l _ hl => hz l hl) (by simp)]
    simpa [v] using he
  unfold affineSecantPoints
  rw [polynomialImage_wedgeSum]
  exact ⟨(fun j => E.repr (E t) j), ⟨E t,hmem,rfl⟩, by simp⟩

theorem affineSecantPoints_nonzero (K : Type*) [Field K] {p n r : ℕ}
    (hn : p+1 ≤ n) (hr : 0 < r) : ∃ x ∈ affineSecantPoints K p n r, x ≠ 0 := by
  let t : Set.powersetCard (Fin n) (p+1) := Set.powersetCard.ofFinEmbEquiv (Fin.castLEOrderEmb hn)
  obtain ⟨x,hx,he⟩ := affineSecantPoints_coord_one K t hr
  refine ⟨x,hx,fun h => ?_⟩
  simp [h] at he

/-- The closure of the projective union of the spans of at most `r` Plücker
points is obtained by projectivizing the affine secant cone. The earlier
weighted-frame theorem identifies the generating union. -/
theorem projectiveSecant_closure (K : Type*) [Field K] [Infinite K] {p n r : ℕ}
    (hn : p+1 ≤ n) (hr : 0 < r) :
    projectiveClosure (projectivize (affineSecantPoints K p n r)) =
      projectivize (pointZeroSet (pointIdeal (affineSecantPoints K p n r))) :=
  projectiveClosure_projectivize (affineSecantPoints_scalarCone K p n r)
    (affineSecantPoints_nonzero K hn hr)

end

end BDD.Geometry
