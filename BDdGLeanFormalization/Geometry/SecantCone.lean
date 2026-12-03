module

public import BDdGLeanFormalization.Geometry.WedgeJacobian
public import BDdGLeanFormalization.GeneralDegree.Classification

/-! # Affine closures of sums of decomposable wedges -/

open Module exteriorPower

namespace BDD.Geometry

@[expose] public section

/-- The set of sums of (r) decomposable wedges in the exterior vector space.
A term can vanish, so this also allows configurations of fewer summands. -/
noncomputable def wedgeSums (K : Type*) [Field K] (p n r : ℕ) :
    Set (⋀[K]^(p+1) (Fin n → K)) :=
  Set.range fun frames : Fin r → Fin (p+1) → Fin n → K =>
    ∑ l, ιMulti K (p+1) (frames l)

/-- The wedge-sum set is the union of linear spans of full-frame Plücker
representatives. Zero coefficients allow fewer than the prescribed number. -/
theorem mem_wedgeSums_iff_weighted_frames {K : Type*} [Field K] {p n r : ℕ}
    (hn : p+1 ≤ n) {z : ⋀[K]^(p+1) (Fin n → K)} :
    z ∈ wedgeSums K p n r ↔
      ∃ (v : Fin r → Fin (p+1) → Fin n → K) (c : Fin r → K),
        (∀ l, LinearIndependent K (v l)) ∧ z = ∑ l, c l • ιMulti K (p+1) (v l) := by
  classical
  constructor
  · rintro ⟨v,rfl⟩
    let b := Pi.basisFun K (Fin n) ∘ Fin.castLE hn
    have hb : LinearIndependent K b := (Pi.basisFun K (Fin n)).linearIndependent.comp _
      (Fin.castLE_injective hn)
    let w := fun l => if LinearIndependent K (v l) then v l else b
    let c : Fin r → K := fun l => if LinearIndependent K (v l) then 1 else 0
    refine ⟨w,c,fun l => ?_,?_⟩
    · by_cases h : LinearIndependent K (v l) <;> simp [w,h,hb]
    · apply Finset.sum_congr rfl
      intro l _
      by_cases h : LinearIndependent K (v l)
      · simp [w,c,h]
      · simp [w,c,h,(ιMulti K (p+1)).map_linearDependent _ h]
  · rintro ⟨v,c,_,rfl⟩
    refine ⟨fun l => Function.update (v l) 0 (c l • v l 0), ?_⟩
    apply Finset.sum_congr rfl
    intro l _
    rw [AlternatingMap.map_update_smul, Function.update_eq_self]

/-- The exterior basis identifies the set of wedge sums with the image of the
polynomial map used for the Jacobian calculation. -/
theorem polynomialImage_wedgeSum (K : Type*) [Field K] (p n r : ℕ) :
    polynomialImage (wedgeSum (K := K) (p := p) (n := n) (r := r)) =
      (fun z s => ((Pi.basisFun K (Fin n)).exteriorPower (p+1)).repr z s) '' wedgeSums K p n r := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨_, ⟨fun l i j => x (l,i,j), rfl⟩, ?_⟩
    funext s
    exact (eval_wedgeSum x s).symm
  · rintro ⟨z,⟨v,rfl⟩,rfl⟩
    refine ⟨fun c => v c.1 c.2.1 c.2.2, ?_⟩
    funext s
    exact eval_wedgeSum _ s

/-- The coordinate ring of the affine Zariski closure of wedge sums. -/
abbrev secantConeCoordinateRing (K : Type*) [Field K] (p n r : ℕ) :=
  MvPolynomial (Set.powersetCard (Fin n) (p+1)) K ⧸
    pointIdeal (pointZeroSet (pointIdeal
      ((fun z s => ((Pi.basisFun K (Fin n)).exteriorPower (p+1)).repr z s) '' wedgeSums K p n r)))

/-- The affine secant-cone dimension is the generic tangent rank. -/
theorem secantCone_dimension (K : Type*) [Field K] [CharZero K] (p n r : ℕ) :
    ringKrullDim (secantConeCoordinateRing K p n r) = GeneralDegree.fullGenericRank K p n r := by
  unfold secantConeCoordinateRing
  rw [← polynomialImage_wedgeSum]
  exact wedgeSum_image_dimension K p n r

/-- The affine secant-cone dimension for Gr(4,8) in every order. -/
theorem quartic_secantCone_dimension (K : Type*) [Field K] [CharZero K] (r : ℕ) :
    ringKrullDim (secantConeCoordinateRing K 3 8 r) = GeneralDegree.expectedRank 4 4 r := by
  rw [secantCone_dimension, GeneralDegree.quartic_profile]

end

end BDD.Geometry
