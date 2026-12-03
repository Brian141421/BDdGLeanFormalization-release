module

public import BDdGLeanFormalization.Geometry.Dominance
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # The polynomial image and its coordinate algebra -/

open MvPolynomial

namespace BDD.Geometry

@[expose] public section

variable {K σ τ : Type*} [Field K]

/-- Evaluate all coordinate polynomials at the same source point. -/
def polynomialImage (f : τ → MvPolynomial σ K) : Set (τ → K) :=
  Set.range fun x : σ → K => fun j => eval x (f j)

/-- The ideal of polynomials vanishing on a set of affine points. -/
noncomputable def pointIdeal (S : Set (τ → K)) : Ideal (MvPolynomial τ K) :=
  ⨅ x : S, RingHom.ker (eval x.val)

theorem mem_pointIdeal {S : Set (τ → K)} {q : MvPolynomial τ K} :
    q ∈ pointIdeal S ↔ ∀ x ∈ S, eval x q = 0 := by
  simp only [pointIdeal, Ideal.mem_iInf, RingHom.mem_ker, Subtype.forall]

/-- Over an infinite field, the ideal of the polynomial image is the kernel
of substitution. -/
theorem polynomialImage_ideal [Infinite K] (f : τ → MvPolynomial σ K) :
    pointIdeal (polynomialImage f) = RingHom.ker (bind₁ f) := by
  ext q
  rw [mem_pointIdeal, RingHom.mem_ker]
  constructor
  · intro h
    apply MvPolynomial.funext
    intro x
    rw [map_zero, show eval x (bind₁ f q) = eval (fun j => eval x (f j)) q from eval₂Hom_bind₁ ..]
    exact h _ ⟨x,rfl⟩
  · rintro h _ ⟨x,rfl⟩
    rw [← show eval x (bind₁ f q) = eval (fun j => eval x (f j)) q from eval₂Hom_bind₁ .., h, map_zero]

/-- The affine zero set of an ideal in the coordinates. -/
def pointZeroSet (I : Ideal (MvPolynomial τ K)) : Set (τ → K) :=
  {x | ∀ q ∈ I, eval x q = 0}

/-- Taking the algebraic closure of a point set preserves all its vanishing
equations. Here closure is modeled by the common zero set of those equations. -/
theorem pointIdeal_zeroSet (S : Set (τ → K)) :
    pointIdeal (pointZeroSet (pointIdeal S)) = pointIdeal S := by
  ext q
  simp only [mem_pointIdeal (q := q), pointZeroSet, Set.mem_ofPred_eq]
  constructor
  · intro h x hx
    apply h
    intro p hp
    exact mem_pointIdeal.mp hp x hx
  · intro h x hx
    exact hx q (mem_pointIdeal.mpr h)

/-- The function field of the polynomial image, inside the source function field. -/
noncomputable def generatedField (f : τ → MvPolynomial σ K) :
    IntermediateField K (FractionRing (MvPolynomial σ K)) :=
  IntermediateField.adjoin K (Set.range (algebraMap (MvPolynomial σ K) _ ∘ f))

/-- A Jacobian rank gives a lower bound for the transcendence degree of the
polynomial image. Independent Jacobian rows select independent generators. -/
theorem maxJacobianRank_le_trdeg [Fintype σ] [Fintype τ] [CharZero K]
    (f : τ → MvPolynomial σ K) :
    (PolynomialRank.maxRank (jacobian f) : Cardinal) ≤ Algebra.trdeg K (generatedField f) := by
  classical
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  rw [RankCertificate.maxRank_eq_fractionRank]
  let L := FractionRing (MvPolynomial σ K)
  let e := algebraMap (MvPolynomial σ K) L
  let A := (jacobian f).map e
  change (A.rank : Cardinal) ≤ _
  have hrows : ∃ v : Fin A.rank → σ → L, (∀ j, v j ∈ Set.range A.row) ∧
      LinearIndependent L v := by
    rw [Matrix.rank_eq_finrank_span_row]
    obtain ⟨v,hv,_,hi⟩ := Submodule.exists_fun_fin_finrank_span_eq L (Set.range A.row)
    exact ⟨v,hv,hi⟩
  obtain ⟨v,hv,hi⟩ := hrows
  choose r hr using hv
  have hrow : ((jacobian (f ∘ r)).map e).row = v := by
    funext j i
    exact congrFun (hr j) i
  have hind := algebraicIndependent_of_genericJacobian (f ∘ r) (hrow.symm ▸ hi)
  let F := generatedField f
  let vF : Fin A.rank → F := fun j => ⟨e (f (r j)),
    IntermediateField.subset_adjoin K _ ⟨r j, rfl⟩⟩
  have hindF : AlgebraicIndependent K vF := AlgebraicIndependent.of_comp F.val
    (hind.map (f := IsScalarTower.toAlgHom K (MvPolynomial σ K) L)
      (IsFractionRing.injective _ _).injOn)
  simpa using hindF.lift_cardinalMk_le_trdeg

noncomputable def imageCoordinateEquiv [Infinite K] (f : τ → MvPolynomial σ K) :
    (MvPolynomial τ K ⧸ pointIdeal (pointZeroSet (pointIdeal (polynomialImage f)))) ≃ₐ[K]
      (bind₁ f).range :=
  (Ideal.quotientEquivAlgOfEq K ((pointIdeal_zeroSet _).trans (polynomialImage_ideal f))).trans
    (Ideal.quotientKerEquivRange (bind₁ f))

end

end BDD.Geometry
