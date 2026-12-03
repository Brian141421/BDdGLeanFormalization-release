module

public import BDdGLeanFormalization.TangentCoordinates
public import BDdGLeanFormalization.Rank.Lifting

/-! # Integral and polynomial graph-chart tangent matrices -/

open Module Set Set.powersetCard

namespace RankCertificate

@[expose] public section

variable {k d : ℕ} {R K I : Type*} [CommRing R] [Field K]

/-- The rows of the chart `[I | A]`, with the two coordinate sets distinguished. -/
def graphFrame (A : Matrix (Fin k) (Fin d) R) : Fin k → (Fin k ⊕ Fin d) → R :=
  fun i => Sum.elim (fun j => if j = i then 1 else 0) (A i)

def graphGenerator (A : Matrix (Fin k) (Fin d) R) :
    Unit ⊕ (Fin k × Fin d) → Fin k → (Fin k ⊕ Fin d) → R :=
  Sum.elim (fun _ => graphFrame A) fun ij =>
    Function.update (graphFrame A) ij.1
      (fun t => if t = Sum.inr ij.2 then 1 else 0)

/-- Each column is the radial wedge or one complementary replacement, in increasing
exterior coordinates. The definition works over the integer polynomial ring. -/
def graphTangentMatrix [LinearOrder (Fin k ⊕ Fin d)]
    (A : I → Matrix (Fin k) (Fin d) R) :
    Matrix (powersetCard (Fin k ⊕ Fin d) k) (I × (Unit ⊕ (Fin k × Fin d))) R :=
  Matrix.of fun s u => (Matrix.of fun i j : Fin k =>
    graphGenerator (A u.1) u.2 i (ofFinEmbEquiv.symm s j)).det

theorem graphTangentMatrix_map [LinearOrder (Fin k ⊕ Fin d)]
    {S : Type*} [CommRing S] (f : R →+* S) (A : I → Matrix (Fin k) (Fin d) R) :
    (graphTangentMatrix A).map f = graphTangentMatrix (fun i => (A i).map f) := by
  ext s u
  change f (Matrix.of fun i j : Fin k =>
    graphGenerator (A u.1) u.2 i (ofFinEmbEquiv.symm s j)).det = _
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  ext i j
  change f (graphGenerator (A u.1) u.2 i (ofFinEmbEquiv.symm s j)) =
    graphGenerator ((A u.1).map f) u.2 i (ofFinEmbEquiv.symm s j)
  generalize ofFinEmbEquiv.symm s j = t
  rcases u.2 with _ | ⟨a, b⟩
  · cases t with
    | inl j => by_cases h : j = i <;> simp [graphGenerator, graphFrame, h]
    | inr j => rfl
  · by_cases hi : i = a
    · subst i
      by_cases h : t = Sum.inr b <;> simp [graphGenerator, h]
    · rw [graphGenerator, graphGenerator, Sum.elim_inr, Sum.elim_inr,
        Function.update_of_ne hi, Function.update_of_ne hi]
      cases t with
      | inl j => by_cases h : j = i <;> simp [graphFrame, h]
      | inr j => rfl

/-- The shear which carries the first coordinate vectors to the graph rows
and fixes the complementary coordinate vectors. -/
def graphShear (A : Matrix (Fin k) (Fin d) K) :
    ((Fin k ⊕ Fin d) → K) ≃ₗ[K] ((Fin k ⊕ Fin d) → K) where
  toFun x := Sum.elim (fun i => x (.inl i)) fun j =>
    x (.inr j) + ∑ i, x (.inl i) * A i j
  invFun x := Sum.elim (fun i => x (.inl i)) fun j =>
    x (.inr j) - ∑ i, x (.inl i) * A i j
  left_inv x := by funext j; cases j <;> simp
  right_inv x := by funext j; cases j <;> simp
  map_add' x y := by
    funext j
    cases j <;> simp [add_mul, Finset.sum_add_distrib, add_assoc, add_left_comm]
  map_smul' a x := by
    funext j
    cases j <;> simp [smul_eq_mul, mul_add, Finset.mul_sum, mul_assoc]

theorem graphShear_inl (A : Matrix (Fin k) (Fin d) K) (i : Fin k) :
    graphShear A (Pi.basisFun K _ (Sum.inl i)) = graphFrame A i := by
  classical
  funext t
  rcases t with j | j
  · simp [graphShear, graphFrame, Pi.basisFun_apply, Pi.single_apply, eq_comm]
  · simp [graphShear, graphFrame, Pi.basisFun_apply, Pi.single_apply, ite_mul]

theorem graphShear_inr (A : Matrix (Fin k) (Fin d) K) (j : Fin d) :
    graphShear A (Pi.basisFun K _ (Sum.inr j)) = Pi.basisFun K _ (Sum.inr j) := by
  classical
  funext t
  cases t <;> simp [graphShear, Pi.basisFun_apply, Pi.single_apply]

/-- The chart matrix spans the actual tangent pieces in exterior coordinates. -/
theorem span_col_graphTangentMatrix [LinearOrder (Fin (k+1) ⊕ Fin d)]
    (A : I → Matrix (Fin (k+1)) (Fin d) K) :
    Submodule.span K (range (graphTangentMatrix A).col) =
      (⨆ i, exteriorPower.wedgePiece (Submodule.span K (range (graphFrame (A i)))) k).map
        ((Pi.basisFun K (Fin (k+1) ⊕ Fin d)).exteriorPower (k+1)).equivFun.toLinearMap := by
  classical
  let b := Pi.basisFun K (Fin (k+1) ⊕ Fin d)
  let E := (b.exteriorPower (k+1)).equivFun
  let v i j := exteriorPower.ιMulti K (k+1) (graphGenerator (A i) j)
  have hv (i : I) : Submodule.span K (range (v i)) =
      exteriorPower.wedgePiece (Submodule.span K (range (graphFrame (A i)))) k := by
    let a := b.map (graphShear (A i))
    have hL : a ∘ Sum.inl = graphFrame (A i) := funext (graphShear_inl (A i))
    have hR j : a (Sum.inr j) = b (Sum.inr j) := graphShear_inr (A i) j
    have he : exteriorPower.adaptedTangentGenerators a = v i := by
      funext j
      rcases j with _ | ⟨p, q⟩
      · simp [exteriorPower.adaptedTangentGenerators, v, graphGenerator, hL]
      · simp only [exteriorPower.adaptedTangentGenerators, Sum.elim_inr, hL, hR, v, graphGenerator]
        congr 2
        funext j
        simp [b, Pi.basisFun_apply, Pi.single_apply]
    rw [← he, exteriorPower.span_adaptedTangentGenerators, exteriorPower.coordinateSpan,
      ← Set.range_comp, hL]
  have hm (ij : I × (Unit ⊕ (Fin (k+1) × Fin d))) :
      (graphTangentMatrix A).col ij = E (v ij.1 ij.2) := by
    funext s
    rw [show E (v ij.1 ij.2) s = (b.exteriorPower (k+1)).repr (v ij.1 ij.2) s from rfl,
      exteriorPower.repr_ιMulti_eq_det]
    change (Matrix.of fun i j : Fin (k+1) =>
      graphGenerator (A ij.1) ij.2 i (ofFinEmbEquiv.symm s j)).det = _
    apply congrArg Matrix.det
    ext i j
    simp [b, Basis.coord_apply]
  have hspan : Submodule.span K (range (graphTangentMatrix A).col) =
      (⨆ i, Submodule.span K (range (v i))).map E.toLinearMap := by
    rw [Submodule.map_iSup]
    simp_rw [Submodule.map_span, ← Set.range_comp]
    rw [← Submodule.span_iUnion]
    congr 1
    ext x
    simp only [Set.mem_range, Prod.exists, Set.mem_iUnion, hm, Function.comp_apply]
    rfl
  rw [hspan]
  simp_rw [hv]
  rfl

/-- The chart matrix measures the rank of the sum of the actual exterior tangent pieces. -/
theorem rank_graphTangentMatrix [LinearOrder (Fin (k+1) ⊕ Fin d)] [Fintype I]
    (A : I → Matrix (Fin (k+1)) (Fin d) K) :
    (graphTangentMatrix A).rank =
      finrank K ↥(⨆ i, exteriorPower.wedgePiece (Submodule.span K (range (graphFrame (A i)))) k) := by
  rw [Matrix.rank_eq_finrank_span_cols, span_col_graphTangentMatrix]
  exact (Submodule.equivMapOfInjective _ (LinearEquiv.injective _) _).finrank_eq.symm

/-- The universal graph-chart matrix with separate parameters for all seeds. -/
noncomputable def genericGraphMatrix [LinearOrder (Fin k ⊕ Fin d)] (I : Type*) :
    Matrix (powersetCard (Fin k ⊕ Fin d) k) (I × (Unit ⊕ (Fin k × Fin d)))
      (MvPolynomial (I × Fin k × Fin d) ℤ) :=
  graphTangentMatrix fun a => Matrix.of fun i j => MvPolynomial.X (a, i, j)

theorem eval_genericGraphMatrix [LinearOrder (Fin k ⊕ Fin d)]
    (A : I → Matrix (Fin k) (Fin d) K) :
    (genericGraphMatrix I).map (MvPolynomial.eval₂Hom (Int.castRingHom K)
      (fun p : I × Fin k × Fin d => A p.1 p.2.1 p.2.2)) = graphTangentMatrix A := by
  rw [genericGraphMatrix, graphTangentMatrix_map]
  congr 1
  funext a
  ext i j
  exact MvPolynomial.eval₂Hom_X' _ _ _

theorem rank_graphTangentMatrix_le_generic [LinearOrder (Fin k ⊕ Fin d)] [Fintype I]
    (A : I → Matrix (Fin k) (Fin d) K) :
    (graphTangentMatrix A).rank ≤
      ((genericGraphMatrix I).map (algebraMap (MvPolynomial (I × Fin k × Fin d) ℤ)
        (FractionRing (MvPolynomial (I × Fin k × Fin d) ℤ)))).rank := by
  classical
  have h := rank_eval₂_le_generic (genericGraphMatrix I)
    (fun p : I × Fin k × Fin d => A p.1 p.2.1 p.2.2)
  rw [eval_genericGraphMatrix A] at h
  exact h

end

end RankCertificate
