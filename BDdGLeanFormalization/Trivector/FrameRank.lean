module

public import BDdGLeanFormalization.Trivector.SupportQuotient
public import BDdGLeanFormalization.Trivector.Arithmetic
public import BDdGLeanFormalization.TangentCoordinates
public import BDdGLeanFormalization.Rank.Lifting

/-! # Polynomial full-frame coordinates for trivector tangent sums -/

open Module exteriorPower Set Set.powersetCard PolynomialRank MvPolynomial

namespace Trivector

@[expose] public section

variable {K I P σ : Type*}

abbrev Frame (K I : Type*) := Fin 3 → I → K

section IntegralCoordinates

variable {R S : Type*} [CommRing R] [CommRing S] [LinearOrder I]

/-- Exterior coordinates of all row replacements, also over an integral coefficient ring. -/
def frameMatrix (v : P → Frame R I) :
    Matrix (powersetCard I 3) (P × (Fin 3 × I)) R :=
  Matrix.of fun t c => (Matrix.of fun i j : Fin 3 =>
    if i = c.2.1 then (if ofFinEmbEquiv.symm t j = c.2.2 then 1 else 0)
    else v c.1 i (ofFinEmbEquiv.symm t j)).det

theorem frameMatrix_map (f : R →+* S) (v : P → Frame R I) :
    (frameMatrix v).map f = frameMatrix (fun p i j => f (v p i j)) := by
  ext t c
  unfold frameMatrix
  rw [Matrix.map_apply, Matrix.of_apply, Matrix.of_apply, RingHom.map_det]
  congr 1
  ext i j
  by_cases h : i = c.2.1
  · by_cases h' : ofFinEmbEquiv.symm t j = c.2.2 <;> simp [h,h']
  · simp [h]

end IntegralCoordinates

/-- A parameter pattern either supplies a free coordinate or fixes the corresponding entry at zero. -/
def patternFrame [Zero K] (e : P → Fin 3 → I → Option σ) (x : σ → K) : P → Frame K I :=
  fun p i j => (e p i j).elim 0 x

variable [Field K] [Fintype I] [LinearOrder I]

/-- The algebraic tangent span defined directly from the frame rows. -/
noncomputable def tangentSpan (v : P → Frame K I) : Submodule K (⋀[K]^3 (I → K)) :=
  ⨆ p, wedgePiece (Submodule.span K (Set.range (v p))) 2

theorem frameMatrix_eq_tangentMatrix (v : P → Frame K I) :
    frameMatrix v =
      (Matrix.of fun s (ij : P × (Fin 3 × I)) => tangentMatrix (Pi.basisFun K I) (v ij.1) s ij.2) := by
  ext s c
  unfold frameMatrix tangentMatrix
  simp only [Matrix.of_apply]
  congr 1
  ext i j
  rw [Matrix.of_apply, Matrix.of_apply]
  by_cases hi : i = c.2.1
  · subst i
    simp [Pi.basisFun_apply, Pi.single_apply, eq_comm]
  · simp [hi]

theorem rank_frameMatrix [Fintype P] (v : P → Frame K I) :
    (frameMatrix v).rank = finrank K (tangentSpan v) := by
  rw [frameMatrix_eq_tangentMatrix, rank_tangentMatrices]
  rfl

/-- Restrict the row set to the retained quotient supports. -/
def restrictRows {J : Set (powersetCard I 3)} {C : Type*} {R : Type*}
    (A : Matrix (powersetCard I 3) C R) : Matrix J C R :=
  A.submatrix Subtype.val id

theorem span_restrictFrameMatrix (v : P → Frame K I) (J : Set (powersetCard I 3)) :
    Submodule.span K (Set.range (restrictRows (J := J) (frameMatrix v)).col) =
      (tangentSpan v).map (keepCoordinates ((Pi.basisFun K I).exteriorPower 3) J) := by
  let E := (Pi.basisFun K I).exteriorPower 3
  let p : ((powersetCard I 3) → K) →ₗ[K] (J → K) :=
    LinearMap.pi fun i => LinearMap.proj i.val
  have hp : p.comp E.equivFun.toLinearMap = keepCoordinates E J := rfl
  have hc : (restrictRows (J := J) (frameMatrix v)).col = p ∘ (frameMatrix v).col := rfl
  have hs : Submodule.span K (Set.range (frameMatrix v).col) =
      (tangentSpan v).map E.equivFun.toLinearMap := by
    rw [frameMatrix_eq_tangentMatrix]
    have he : Set.range
        (Matrix.of fun s (ij : P × (Fin 3 × I)) =>
          tangentMatrix (Pi.basisFun K I) (v ij.1) s ij.2).col =
        ⋃ p, Set.range (tangentMatrix (Pi.basisFun K I) (v p)).col := by
      ext z
      simp only [Set.mem_range, Set.mem_iUnion, Prod.exists]
      rfl
    rw [he, Submodule.span_iUnion, tangentSpan, Submodule.map_iSup]
    exact iSup_congr fun i => span_tangentMatrix_col _ _
  rw [hc, Set.range_comp, ← Submodule.map_span, hs, ← Submodule.map_comp, hp]

theorem rank_restrictFrameMatrix [Fintype P] (v : P → Frame K I)
    (J : Set (powersetCard I 3)) [Fintype J] :
    (restrictRows (J := J) (frameMatrix v)).rank =
      finrank K ((tangentSpan v).map (keepCoordinates ((Pi.basisFun K I).exteriorPower 3) J)) := by
  rw [Matrix.rank_eq_finrank_span_cols, span_restrictFrameMatrix]

noncomputable def polynomialFrameMatrix (e : P → Fin 3 → I → Option σ) :
    Matrix (powersetCard I 3) (P × (Fin 3 × I)) (MvPolynomial σ K) :=
  frameMatrix (patternFrame e X)

omit [Fintype I] in
theorem eval_polynomialFrameMatrix (e : P → Fin 3 → I → Option σ) (x : σ → K) :
    (polynomialFrameMatrix e).map (eval x) = frameMatrix (patternFrame e x) := by
  rw [polynomialFrameMatrix, frameMatrix_map]
  congr 1
  funext p i j
  cases h : e p i j <;> simp [patternFrame, h]

theorem generic_frame_rank [Fintype P] (e : P → Fin 3 → I → Option σ)
    {k : ℕ} (h : ∃ x : σ → K, k ≤ (frameMatrix (patternFrame e x)).rank) :
    Generic (fun x : σ → K => k ≤ (frameMatrix (patternFrame e x)).rank) := by
  obtain ⟨x,hx⟩ := h
  have hx' : k ≤ ((polynomialFrameMatrix e).map (eval x)).rank := by
    rwa [eval_polynomialFrameMatrix]
  exact (generic_rank_ge _ hx').mono fun y hy => by
    rwa [eval_polynomialFrameMatrix] at hy

theorem generic_frame_rank_upper [Infinite K] [Fintype P] (e : P → Fin 3 → I → Option σ)
    {k : ℕ} (h : Generic (fun x : σ → K => (frameMatrix (patternFrame e x)).rank ≤ k))
    (x : σ → K) : (frameMatrix (patternFrame e x)).rank ≤ k := by
  have h' := h.mono fun y hy => show ((polynomialFrameMatrix e).map (eval y)).rank ≤ k by
    rwa [eval_polynomialFrameMatrix]
  simpa only [eval_polynomialFrameMatrix] using rank_le_of_generic _ h' x

/-- The ordinary full-frame parameters have one variable for every row entry. -/
def fullPattern : P → Fin 3 → I → Option (P × Fin 3 × I) :=
  fun p i j => some (p,i,j)

noncomputable def fullGenericRank (K : Type*) [Field K] (n r : ℕ) : ℕ :=
  PolynomialRank.maxRank (polynomialFrameMatrix (K := K) (fullPattern (P := Fin r) (I := Fin n)))

end

end Trivector
