module

public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! # Adding generators in quotient coordinates -/

open Module Set

namespace RankCertificate

@[expose] public section

variable {K E F G : Type*} [Field K] [AddCommGroup E] [Module K E]
  [AddCommGroup F] [Module K F] [AddCommGroup G] [Module K G]

/-- Successive quotient maps discard exactly the sum of the original kernels
and the new generators lifted from the first quotient. -/
theorem ker_comp_of_ker_eq_map (Q : E →ₗ[K] F) (P : F →ₗ[K] G)
    (T : Submodule K E) (hP : P.ker = T.map Q) :
    (P.comp Q).ker = Q.ker ⊔ T := by
  rw [LinearMap.ker_comp, hP, Submodule.comap_map_eq, sup_comm]

/-- Rank addition with an exact kernel, with no surjectivity assumption on the
map to the coordinate space. -/
theorem finrank_sup_eq_of_ker [FiniteDimensional K E] (Q : E →ₗ[K] F)
    (T : Submodule K E) :
    finrank K ↥(Q.ker ⊔ T) = finrank K Q.ker + finrank K (T.map Q) := by
  let S := Q.ker ⊔ T
  let f := Q.comp S.subtype
  have hR : f.range = T.map Q := by
    rw [show f = Q.comp S.subtype from rfl, LinearMap.range_comp, Submodule.range_subtype]
    change (Q.ker ⊔ T).map Q = _
    rw [Submodule.map_sup, LinearMap.le_ker_iff_map.mp (le_rfl : Q.ker ≤ Q.ker), bot_sup_eq]
  have hK : f.ker.map S.subtype = Q.ker := by
    rw [show f = Q.comp S.subtype from rfl, LinearMap.ker_comp,
      Submodule.map_comap_subtype, inf_eq_right.mpr le_sup_left]
  have hr := LinearMap.finrank_range_add_finrank_ker f
  rw [hR, ← Submodule.finrank_map_subtype_eq, hK, add_comm] at hr
  exact hr.symm

/-- The same rule for a matrix obtained by adjoining two families of columns. -/
theorem rank_fromCols_eq_of_ker {m n₁ n₂ d : Type*} [Fintype m] [Fintype n₁]
    [Fintype n₂] [Fintype d] (A : Matrix m n₁ K) (B : Matrix m n₂ K)
    (Q : (m → K) →ₗ[K] (d → K)) (hQ : Q.ker = Submodule.span K (range A.col)) :
    (Matrix.fromCols A B).rank =
      A.rank + (Matrix.of fun i j => Q (B.col j) i).rank := by
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols A,
    Matrix.rank_eq_finrank_span_cols (Matrix.of _)]
  have h : range (Matrix.fromCols A B).col = range A.col ∪ range B.col := by
    ext x
    change (∃ j, (Matrix.fromCols A B).col j = x) ↔
      (∃ j, A.col j = x) ∨ (∃ j, B.col j = x)
    rw [Sum.exists]
    rfl
  rw [h, Submodule.span_union, ← hQ, finrank_sup_eq_of_ker, Submodule.map_span]
  apply congrArg (fun s : Set (d → K) => finrank K Q.ker + finrank K (Submodule.span K s))
  exact (Set.range_comp Q B.col).symm

end

end RankCertificate
