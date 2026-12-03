module

public import BDdGLeanFormalization.PolynomialRank
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.Field.ZMod

/-! # Rank under coefficient maps and specialization -/

open Module Set MvPolynomial

namespace RankCertificate

@[expose] public section

variable {m n R K L : Type*} [Fintype m] [Fintype n] [CommRing R] [Field K] [Field L]

/-- A finite matrix over a field has a nonsingular square minor of order its rank. -/
theorem exists_rank_minor (A : Matrix m n K) :
    ∃ (r : Fin A.rank → m) (c : Fin A.rank → n), (A.submatrix r c).det ≠ 0 := by
  classical
  have hcols : ∃ v : Fin A.rank → m → K, (∀ j, v j ∈ range A.col) ∧
      LinearIndependent K v := by
    rw [Matrix.rank_eq_finrank_span_cols]
    obtain ⟨v, hv, _, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range A.col)
    exact ⟨v, hv, hli⟩
  obtain ⟨v, hv, hli⟩ := hcols
  choose c hc using hv
  have hcol : v = (A.submatrix id c).col := by
    funext j i
    exact congrFun (hc j).symm i
  let B := A.submatrix id c
  have hB : B.rank = A.rank := by
    rw [Matrix.rank_eq_finrank_span_cols, ← hcol, finrank_span_eq_card hli, Fintype.card_fin]
  have hrows : ∃ w : Fin A.rank → Fin A.rank → K, (∀ i, w i ∈ range B.row) ∧
      LinearIndependent K w := by
    have e : finrank K (Submodule.span K (range B.row)) = A.rank :=
      (Matrix.rank_eq_finrank_span_row B).symm.trans hB
    suffices (fun d => ∃ w : Fin d → Fin A.rank → K, (∀ i, w i ∈ range B.row) ∧
        LinearIndependent K w) (finrank K (Submodule.span K (range B.row))) by
      exact Eq.mp (congrArg (fun d => ∃ w : Fin d → Fin A.rank → K,
        (∀ i, w i ∈ range B.row) ∧ LinearIndependent K w) e) this
    obtain ⟨w, hw, _, hwi⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range B.row)
    exact ⟨w, hw, hwi⟩
  obtain ⟨w, hw, hwi⟩ := hrows
  choose r hr using hw
  let C := A.submatrix r c
  have hrow : w = C.row := by
    funext i j
    exact congrFun (hr i).symm j
  refine ⟨r, c, ?_⟩
  rw [hrow] at hwi
  have hfull : C.rank = Fintype.card (Fin A.rank) := by
    rw [C.rank_eq_finrank_span_row, finrank_span_eq_card hwi]
  have hinj : Function.Injective C.mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    apply Submodule.finrank_eq_zero.mp
    have h := LinearMap.finrank_range_add_finrank_ker C.mulVecLin
    rw [← Matrix.rank, hfull, Module.finrank_pi] at h
    omega
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det C).mp
    (Matrix.mulVec_injective_iff_isUnit.mp hinj))

/-- Rank can only decrease under a specialization of a matrix over a ring
that embeds into the field used for the upper rank. -/
theorem rank_map_le_of_injective (A : Matrix m n R) (f : R →+* K) (g : R →+* L)
    (hg : Function.Injective g) : (A.map f).rank ≤ (A.map g).rank := by
  classical
  obtain ⟨r, c, h⟩ := exists_rank_minor (A.map f)
  have hf : f (A.submatrix r c).det ≠ 0 := by
    rw [RingHom.map_det]
    exact h
  have hdet : ((A.map g).submatrix r c).det ≠ 0 := by
    change (g.mapMatrix (A.submatrix r c)).det ≠ 0
    rw [← RingHom.map_det]
    exact fun h₀ => hf (by rw [hg (h₀.trans g.map_zero.symm), map_zero])
  have hdim := Matrix.rank_of_det_ne_zero hdet
  rw [Fintype.card_fin] at hdim
  exact hdim.symm.le.trans (Matrix.rank_submatrix_le _ _ _)

/-- A field embedding preserves rank. -/
theorem rank_map_field (A : Matrix m n K) (f : K →+* L) :
    (A.map f).rank = A.rank := by
  simpa using le_antisymm
    (rank_map_le_of_injective A f (RingHom.id K) Function.injective_id)
    (rank_map_le_of_injective A (RingHom.id K) f f.injective)

/-- A modular rank is a lower bound in every characteristic-zero field. -/
theorem rank_zmod_le_charZero (A : Matrix m n ℤ) (p : ℕ) [Fact p.Prime] [CharZero L] :
    (A.map (Int.castRingHom (ZMod p))).rank ≤ (A.map (Int.castRingHom L)).rank :=
  rank_map_le_of_injective A (Int.castRingHom (ZMod p)) (Int.castRingHom L) Int.cast_injective

/-- Evaluation gives a lower bound for rank over the fraction field of the
integer polynomial ring, also when the evaluation field has positive characteristic. -/
theorem rank_eval₂_le_generic {σ : Type*} (A : Matrix m n (MvPolynomial σ ℤ)) (x : σ → K) :
    (A.map (eval₂Hom (Int.castRingHom K) x)).rank ≤
      (A.map (algebraMap (MvPolynomial σ ℤ) (FractionRing (MvPolynomial σ ℤ)))).rank :=
  rank_map_le_of_injective A _ _ (IsFractionRing.injective _ _)

/-- Over an infinite field the maximum evaluated rank agrees with the
fraction-field rank of the polynomial matrix. -/
theorem maxRank_eq_fractionRank {σ : Type*} [Infinite K]
    (A : Matrix m n (MvPolynomial σ K)) :
    PolynomialRank.maxRank A =
      (A.map (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)))).rank := by
  classical
  let f := algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K))
  have hu (x : σ → K) : (A.map (eval x)).rank ≤ (A.map f).rank :=
    rank_map_le_of_injective A (eval x) f (IsFractionRing.injective _ _)
  obtain ⟨x, hx⟩ := (PolynomialRank.generic_maxRank A).exists
  refine le_antisymm (hx ▸ hu x) ?_
  obtain ⟨r, c, h⟩ := exists_rank_minor (A.map f)
  have hd : (A.submatrix r c).det ≠ 0 := by
    intro hzero
    apply h
    change (f.mapMatrix (A.submatrix r c)).det = 0
    rw [← RingHom.map_det, hzero, map_zero]
  obtain ⟨y, hy⟩ := PolynomialRank.exists_eval_ne_zero hd
  have hm : ((A.map (eval y)).submatrix r c).det ≠ 0 := by
    change ((eval y).mapMatrix (A.submatrix r c)).det ≠ 0
    rwa [← RingHom.map_det]
  have hn := Matrix.rank_of_det_ne_zero hm
  rw [Fintype.card_fin] at hn
  exact hn.symm.le.trans ((Matrix.rank_submatrix_le _ _ _).trans (PolynomialRank.rank_le_maxRank A y))

/-- Two critical orders determine the whole rank profile once monotonicity,
the nominal upper bound, and the one-sided bound on growth are available. -/
theorem critical_rank_profile (f : ℕ → ℕ) {M D : ℕ} (hD : 0 < D)
    (hmono : Monotone f) (hu : ∀ r, f r ≤ min (r*D) M)
    (hgrowth : ∀ r s, r ≤ s → f s ≤ f r + (s-r)*D)
    (hlo : f (M/D) = (M/D)*D) (hhi : f ((M+D-1)/D) = M) (r : ℕ) :
    f r = min (r*D) M := by
  apply le_antisymm (hu r)
  by_cases hr : r ≤ M/D
  · have he : (M/D-r)*D + r*D = (M/D)*D := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hr]
    have h := hgrowth r (M/D) hr
    rw [hlo] at h
    exact (min_le_left _ _).trans (by omega)
  · have hle : (M+D-1)/D ≤ M/D+1 :=
      (Nat.div_le_div_right (by omega : M+D-1 ≤ M+D)).trans_eq (Nat.add_div_right M hD)
    have h := hmono (show (M+D-1)/D ≤ r by omega)
    rw [hhi] at h
    exact (min_le_right _ _).trans h

end

end RankCertificate
