module

public import BDdGLeanFormalization.Geometry.HomogeneousChart
public import BDdGLeanFormalization.Geometry.ProjectiveClosure
import Mathlib.Tactic

/-! # Affine coordinate rings of the normalized projective charts -/

open MvPolynomial
open scoped IntermediateField.algebraAdjoinAdjoin

namespace BDD.Geometry

@[expose] public section

universe u v

variable {K : Type u} {σ τ : Type v} [Field K]

/-- The numerator obtained by clearing the homogeneous denominator on a chart. -/
noncomputable def chartNumerator (t : τ) (P : MvPolynomial τ K) : MvPolynomial τ K :=
  ∑ j ∈ Finset.range (P.totalDegree+1),
    X t ^ (P.totalDegree-j) * homogeneousComponent j P

theorem aeval_chartNumerator {L : Type*} [Field L] [Algebra K L]
    (t : τ) (P : MvPolynomial τ K) (x : τ → L) (ht : x t ≠ 0) :
    aeval x (chartNumerator t P) =
      (x t)^P.totalDegree * aeval (fun j => x j / x t) P := by
  classical
  calc
    aeval x (chartNumerator t P) =
        (x t)^P.totalDegree *
          aeval (fun j => x j / x t) (∑ i ∈ Finset.range (P.totalDegree+1), homogeneousComponent i P) := by
      rw [chartNumerator, map_sum, map_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i ≤ P.totalDegree := by simpa using hi
      let Q := homogeneousComponent i P
      have hQ : (map (algebraMap K L) Q).IsHomogeneous i := by
        intro d hd
        apply homogeneousComponent_isHomogeneous i P
        intro hz
        exact hd (by rw [coeff_map, show Q.coeff d = 0 from hz, map_zero])
      have hscale : aeval (fun j => x j / x t) Q =
          (x t)⁻¹^i * aeval x Q := by
        simp only [aeval_def, eval₂_eq_eval_map]
        rw [show (fun j => x j / x t) = (x t)⁻¹ • x by
          funext j
          simp [div_eq_mul_inv, mul_comm]]
        exact hQ.eval_smul _ _
      rw [map_mul, map_pow, aeval_X, hscale, ← mul_assoc]
      have he : (x t)^P.totalDegree = (x t)^(P.totalDegree-i) * (x t)^i := by
        rw [← pow_add, Nat.sub_add_cancel hi']
      rw [he]
      have hcancel : (x t)^i * (x t)⁻¹^i = 1 := by rw [← mul_pow, mul_inv_cancel₀ ht, one_pow]
      calc
        _ = (x t)^(P.totalDegree-i) * (((x t)^i * (x t)⁻¹^i) * aeval x Q) := by
          rw [hcancel, one_mul]
        _ = _ := by ring
    _ = _ := by rw [sum_homogeneousComponent]

/-- Normalize the points on the locus where the selected image coordinate is nonzero. -/
def normalizedChartPoints (f : τ → MvPolynomial σ K) (t : τ) : Set (τ → K) :=
  Set.range fun x : {x : σ → K // eval x (f t) ≠ 0} =>
    fun j => eval x.val (f j) / eval x.val (f t)

/-- The equations of the normalized affine chart are exactly the relations
between the rational functions obtained by dividing the image coordinates. -/
theorem normalizedChart_ideal [Infinite K] (f : τ → MvPolynomial σ K) (t : τ)
    (ht : f t ≠ 0) :
    pointIdeal (normalizedChartPoints f t) =
      RingHom.ker ((aeval (fun j =>
        algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (f j) /
        algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (f t))).toRingHom) := by
  classical
  ext P
  rw [mem_pointIdeal, RingHom.mem_ker]
  let Q := bind₁ f (chartNumerator t P)
  let L := FractionRing (MvPolynomial σ K)
  let e := algebraMap (MvPolynomial σ K) L
  have hcomp : (IsScalarTower.toAlgHom K (MvPolynomial σ K) L).comp (bind₁ f) =
      aeval (fun j => e (f j)) := by ext j; simp [e]
  have hlift : e Q = aeval (fun j => e (f j)) (chartNumerator t P) :=
    DFunLike.congr_fun hcomp _
  have hnonzero : e (f t) ≠ 0 := fun h =>
    ht ((IsFractionRing.injective _ _) (h.trans (map_zero e).symm))
  have hchart : e Q = (e (f t))^P.totalDegree *
      aeval (fun j => e (f j)/e (f t)) P :=
    hlift.trans (aeval_chartNumerator t P (fun j => e (f j)) hnonzero)
  have hpoint (x : σ → K) (hx : eval x (f t) ≠ 0) :
      eval x Q = (eval x (f t))^P.totalDegree * eval (fun j => eval x (f j)/eval x (f t)) P := by
    change eval x (bind₁ f _) = _
    rw [show eval x (bind₁ f (chartNumerator t P)) =
      eval (fun j => eval x (f j)) (chartNumerator t P) from eval₂Hom_bind₁ ..]
    exact aeval_chartNumerator t P (fun j => eval x (f j)) hx
  constructor
  · intro hz
    have hprod : f t * Q = 0 := by
      apply MvPolynomial.funext
      intro x
      rw [map_mul, map_zero]
      by_cases h : eval x (f t) = 0
      · rw [h, zero_mul]
      · rw [hpoint x h, hz _ ⟨⟨x,h⟩,rfl⟩, mul_zero, mul_zero]
    have he := (mul_eq_zero.mp hprod).resolve_left ht
    have hc := hchart.symm.trans (he ▸ map_zero e)
    exact (mul_eq_zero.mp hc).resolve_left (pow_ne_zero _ hnonzero)
  · intro hz y hy
    obtain ⟨x,rfl⟩ := hy
    have he : e Q = 0 := by rw [hchart]; exact mul_eq_zero_of_right _ hz
    have hQ : Q = 0 := (IsFractionRing.injective _ _) (he.trans (map_zero e).symm)
    have hp := (hpoint x.val x.property).symm.trans (hQ ▸ map_zero (eval x.val))
    exact (mul_eq_zero.mp hp).resolve_left (pow_ne_zero _ x.property)

abbrev normalizedChartCoordinateRing (f : τ → MvPolynomial σ K) (t : τ) :=
  MvPolynomial τ K ⧸ pointIdeal (normalizedChartPoints f t)

/-- The chart coordinate algebra embeds as the subalgebra generated by ratios. -/
noncomputable def chartCoordinateEquiv [Infinite K] (f : τ → MvPolynomial σ K) (t : τ)
    (ht : f t ≠ 0) :
    normalizedChartCoordinateRing f t ≃ₐ[K]
      Algebra.adjoin K (Set.range fun j =>
        algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (f j) /
        algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (f t)) := by
  let L := FractionRing (MvPolynomial σ K)
  let e := algebraMap (MvPolynomial σ K) L
  let v := fun j : τ => e (f j) / e (f t)
  let φ := aeval (R := K) v
  refine (Ideal.quotientEquivAlgOfEq K (normalizedChart_ideal f t ht)).trans
    ((Ideal.quotientKerEquivRange φ).trans (Subalgebra.equivOfEq _ _ ?_))
  exact (Algebra.adjoin_range_eq_range_aeval K v).symm

/-- The Krull dimension of the normalized affine chart is given by the
transcendence degree of its function field. -/
theorem normalizedChart_dimension [Infinite K] [Fintype τ] (f : τ → MvPolynomial σ K) (t : τ)
    (ht : f t ≠ 0) :
    ringKrullDim (normalizedChartCoordinateRing f t) = (Algebra.trdeg K (ratioField f t)).toNat := by
  let L := FractionRing (MvPolynomial σ K)
  let e := algebraMap (MvPolynomial σ K) L
  let v := fun j : τ => e (f j) / e (f t)
  let A := normalizedChartCoordinateRing f t
  let equiv := chartCoordinateEquiv f t ht
  have : IsDomain A := Function.Injective.isDomain equiv.toRingHom equiv.injective
  have h : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range v)) (IntermediateField.adjoin K (Set.range v)) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors _)
  have he := trdeg_add_eq K (Algebra.adjoin K (Set.range v)) (A := IntermediateField.adjoin K (Set.range v))
  rw [show Algebra.trdeg (Algebra.adjoin K (Set.range v)) (IntermediateField.adjoin K (Set.range v)) = 0 from
    trdeg_eq_zero, add_zero] at he
  rw [krullDim_eq_trdeg_toNat K]
  exact congrArg (fun x : Cardinal => (x.toNat : WithBot ℕ∞)) (equiv.trdeg_eq.trans he)

/-- The normalized image is the coordinate-one slice of the affine cone. -/
theorem normalizedChartPoints_eq_slice (f : τ → MvPolynomial σ K) (t : τ)
    (hS : ScalarCone (polynomialImage f)) :
    normalizedChartPoints f t = polynomialImage f ∩ {y | y t = 1} := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨?_, div_self x.property⟩
    have h := hS (x := fun j => eval x.val (f j)) ⟨x.val,rfl⟩ ((eval x.val (f t))⁻¹)
    simpa only [Pi.smul_def, smul_eq_mul, div_eq_mul_inv, mul_comm] using h
  · rintro ⟨⟨x,rfl⟩,hx⟩
    change eval x (f t) = 1 at hx
    refine ⟨⟨x, hx ▸ one_ne_zero⟩, ?_⟩
    funext j
    change eval x (f j) / eval x (f t) = eval x (f j)
    rw [hx, div_one]

/-- Taking the affine closure of the normalized image computes the basic
projective chart, represented by points with the chosen coordinate equal to one. -/
theorem normalizedChart_closure [Infinite K] (f : τ → MvPolynomial σ K) (t : τ)
    (ht : f t ≠ 0) (hS : ScalarCone (polynomialImage f)) :
    pointZeroSet (pointIdeal (normalizedChartPoints f t)) =
      pointZeroSet (pointIdeal (polynomialImage f)) ∩ {y | y t = 1} := by
  ext x
  constructor
  · intro hx
    refine ⟨?_, ?_⟩
    · intro P hP
      apply hx P
      rw [mem_pointIdeal, normalizedChartPoints_eq_slice f t hS]
      exact fun y hy => mem_pointIdeal.mp hP _ hy.1
    · have h : (X t - 1 : MvPolynomial τ K) ∈ pointIdeal (normalizedChartPoints f t) := by
        rw [normalizedChartPoints_eq_slice f t hS, mem_pointIdeal]
        intro y hy
        have he : y t = 1 := hy.2
        simp [he]
      simpa using sub_eq_zero.mp (by simpa using hx _ h)
  · rintro ⟨hx,hxt⟩ P hP
    let L := FractionRing (MvPolynomial σ K)
    let e := algebraMap (MvPolynomial σ K) L
    have hP' : aeval (fun j => e (f j)/e (f t)) P = 0 := by
      rw [normalizedChart_ideal f t ht] at hP
      exact hP
    have he : e (f t) ≠ 0 := fun h =>
      ht ((IsFractionRing.injective _ _) (h.trans (map_zero e).symm))
    have hcomp : (IsScalarTower.toAlgHom K (MvPolynomial σ K) L).comp (bind₁ f) =
        aeval (fun j => e (f j)) := by ext j; simp [e]
    have hz : bind₁ f (chartNumerator t P) = 0 := by
      apply IsFractionRing.injective (MvPolynomial σ K) L
      change e (bind₁ f (chartNumerator t P)) = e 0
      rw [show e (bind₁ f (chartNumerator t P)) =
          aeval (fun j => e (f j)) (chartNumerator t P) from DFunLike.congr_fun hcomp _,
        aeval_chartNumerator t P _ he, hP', mul_zero, map_zero]
    have hm : chartNumerator t P ∈ pointIdeal (polynomialImage f) := by
      rw [polynomialImage_ideal f]
      exact hz
    have hn : x t = 1 := hxt
    have hn0 : x t ≠ 0 := by rw [hn]; exact one_ne_zero
    have hnum := aeval_chartNumerator t P x hn0
    change eval x (chartNumerator t P) = x t ^ P.totalDegree * eval (fun j => x j / x t) P at hnum
    simpa [hn, hnum] using hx _ hm

/-- Adding one to the Krull dimension of a nonempty wedge-sum chart recovers
the affine generic tangent rank. -/
theorem wedgeSum_chart_dimension_add_one [CharZero K] {p n r : ℕ}
    (t : Set.powersetCard (Fin n) (p+1)) (ht : wedgeSum (K := K) (r := r) t ≠ 0) :
    ringKrullDim (normalizedChartCoordinateRing (wedgeSum (K := K) (r := r)) t)+1 =
      BDD.GeneralDegree.fullGenericRank K p n r := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  rw [normalizedChart_dimension _ t ht]
  have h := wedgeSum_chart_trdeg_add_one t ht
  have hc : Algebra.trdeg K (ratioField (wedgeSum (K := K) (r := r)) t) < Cardinal.aleph0 :=
    ((le_self_add).trans_eq h).trans_lt Cardinal.natCast_lt_aleph0
  have hnat := congrArg Cardinal.toNat h
  rw [Cardinal.toNat_add hc (by simp)] at hnat
  have hn : (Algebra.trdeg K (ratioField (wedgeSum (K := K) (r := r)) t)).toNat + 1 =
      BDD.GeneralDegree.fullGenericRank K p n r := by simpa using hnat
  exact_mod_cast hn

/-- The basic projective chart with the selected coordinate normalized to one. -/
noncomputable def projectiveChartImage (S : Set (Projectivization K (τ → K))) (t : τ) :
    Set (τ → K) :=
  Set.range fun x : {x : Projectivization K (τ → K) // x ∈ S ∧ x.rep t ≠ 0} =>
    fun j => x.val.rep j / x.val.rep t

theorem projectiveChartImage_projectivize {S : Set (τ → K)} (hS : ScalarCone S) (t : τ) :
    projectiveChartImage (projectivize S) t = S ∩ {x | x t = 1} := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨?_, div_self x.property.2⟩
    have h := hS x.property.1 (x.val.rep t)⁻¹
    simpa only [Pi.smul_def, smul_eq_mul, div_eq_mul_inv, mul_comm] using h
  · rintro ⟨hy,hyt⟩
    have ht : y t = 1 := hyt
    have hy0 : y ≠ 0 := by intro h; simp [h] at ht
    let z := Projectivization.mk K y hy0
    obtain ⟨b,hb⟩ := Projectivization.exists_smul_eq_mk_rep K y hy0
    have hrep (j : τ) : z.rep j = (b : K) * y j :=
      (congrFun hb j).symm
    have hz : z.rep t ≠ 0 := by rw [hrep, ht, mul_one]; exact b.ne_zero
    refine ⟨⟨z,(mem_projectivize_mk hS hy0).mpr hy,hz⟩,?_⟩
    funext j
    change z.rep j / z.rep t = y j
    rw [hrep, hrep, ht, mul_one, mul_div_cancel_left₀ _ b.ne_zero]

/-- Every exterior chart of the projective secant closure has dimension
one less than the generic tangent rank, stated without natural subtraction. -/
theorem projectiveSecant_chart_dimension_add_one (K : Type u) [Field K] [CharZero K]
    {p n r : ℕ} (hn : p+1 ≤ n) (hr : 0 < r) (t : Set.powersetCard (Fin n) (p+1)) :
    ringKrullDim (MvPolynomial (Set.powersetCard (Fin n) (p+1)) K ⧸
      pointIdeal (projectiveChartImage
        (projectiveClosure (projectivize (affineSecantPoints K p n r))) t)) + 1 =
      BDD.GeneralDegree.fullGenericRank K p n r := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  obtain ⟨y,hy,hy₁⟩ := affineSecantPoints_coord_one K t hr
  have ht : wedgeSum (K := K) (r := r) t ≠ 0 := by
    obtain ⟨x,rfl⟩ := hy
    change eval x (wedgeSum (K := K) (r := r) t) = 1 at hy₁
    intro h
    simp [h] at hy₁
  have hS := affineSecantPoints_scalarCone K p n r
  have hchart := normalizedChart_closure (wedgeSum (K := K) (r := r)) t ht hS
  change _ = pointZeroSet (pointIdeal (affineSecantPoints K p n r)) ∩ {x | x t = 1} at hchart
  rw [projectiveSecant_closure K hn hr,
    projectiveChartImage_projectivize (pointZeroSet_scalarCone hS), ← hchart, pointIdeal_zeroSet]
  exact wedgeSum_chart_dimension_add_one t ht

end

end BDD.Geometry
