module

public import BDdGLeanFormalization.Geometry.ChartCoordinateRing

/-! # The affine secant and normalized projective charts of Gr(4,9) -/

namespace BDD.Geometry

@[expose] public section

/-- All affine secant-cone dimensions for Gr(4,9) over characteristic zero. -/
theorem gr49_secantCone_dimension (K : Type*) [Field K] [CharZero K] (r : ℕ) :
    ringKrullDim (secantConeCoordinateRing K 3 9 r) = (min (r*21) 126 : ℕ) := by
  rw [secantCone_dimension, GeneralDegree.gr49_profile]

/-- The exact dimension on each normalized projective basic chart of the
Gr(4,9) secant closure, stated by adding one to the chart dimension. -/
theorem gr49_projective_chart_dimension_add_one (K : Type*) [Field K] [CharZero K]
    {r : ℕ} (hr : 0 < r) (t : Set.powersetCard (Fin 9) 4) :
    ringKrullDim (MvPolynomial (Set.powersetCard (Fin 9) 4) K ⧸
      pointIdeal (projectiveChartImage
        (projectiveClosure (projectivize (affineSecantPoints K 3 9 r))) t)) + 1 =
      (min (r*21) 126 : ℕ) := by
  rw [projectiveSecant_chart_dimension_add_one K (by decide) hr, GeneralDegree.gr49_profile]

end

end BDD.Geometry
