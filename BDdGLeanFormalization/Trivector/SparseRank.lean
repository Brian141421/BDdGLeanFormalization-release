module

public import BDdGLeanFormalization.Rank.Lifting

/-! # Sparse certificates for exact rank -/

open Module Set

namespace Trivector

@[expose] public section

variable {R K I J P : Type*} [CommRing R] [Field K] [Fintype I] [Fintype J] [Fintype P]

/-- An integral linear combination recorded as a sparse list. -/
def sparseApply (l : List (I × R)) (f : I → R) : R :=
  (l.map fun p => p.2*f p.1).sum

omit [Fintype I] in
theorem sparseApply_map {S : Type*} [CommRing S] (e : R →+* S)
    (l : List (I × R)) (f : I → R) :
    e (sparseApply l f) = sparseApply (l.map fun p => (p.1,e p.2)) (e ∘ f) := by
  simp [sparseApply, map_list_sum, List.map_map, Function.comp_def]

private def sparseLinear (l : List (I × K)) : (I → K) →ₗ[K] K :=
  (l.map fun p => p.2 • LinearMap.proj p.1).sum

omit [Fintype I] in
private theorem sparseLinear_apply (l : List (I × K)) (x : I → K) :
    sparseLinear l x = sparseApply l x := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    change p.2 * x p.1 + sparseLinear ps x = p.2 * x p.1 + sparseApply ps x
    exact congrArg (p.2*x p.1 + ·) ih

omit [Fintype I] in
/-- Sparse rows reducing the selected columns to a nonsingular diagonal certify a rank lower bound. -/
theorem rank_ge_of_sparse_diagonal [DecidableEq P] (A : Matrix I J R) (f : R →+* K)
    (choose : P → J) (inverse : P → List (I × R)) (diagonal : P → R)
    (hn : ∀ p, f (diagonal p) ≠ 0)
    (h : ∀ p q, sparseApply (inverse p) (A.col (choose q)) = if p=q then diagonal p else 0) :
    Fintype.card P ≤ (A.map f).rank := by
  let B := (A.map f).submatrix id choose
  let L : (I → K) →ₗ[K] (P → K) :=
    LinearMap.pi fun p => (f (diagonal p))⁻¹ • sparseLinear ((inverse p).map fun i => (i.1,f i.2))
  have hcol (q : P) : L (B.col q) = Pi.single q 1 := by
    funext p
    change (f (diagonal p))⁻¹ * sparseLinear _ ((A.map f).col (choose q)) = _
    rw [sparseLinear_apply]
    change (f (diagonal p))⁻¹ * sparseApply _ (f ∘ A.col (choose q)) = _
    rw [← sparseApply_map f (inverse p) (A.col (choose q))]
    rw [h, Pi.single_apply, eq_comm]
    split <;> simp [hn]
  have hi : LinearIndependent K B.col := by
    apply LinearIndependent.of_comp L
    have he : L ∘ B.col = fun q => Pi.single q 1 := funext hcol
    rw [he]
    exact Pi.linearIndependent_single_one P K
  calc
    Fintype.card P = B.rank := by rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hi]
    _ ≤ (A.map f).rank := Matrix.rank_submatrix_le _ _ _

omit [Fintype I] in
/-- A left inverse on the selected columns certifies a rank lower bound. -/
theorem rank_ge_of_sparse_leftInverse [DecidableEq P] (A : Matrix I J R) (f : R →+* K)
    (choose : P → J) (inverse : P → List (I × R))
    (h : ∀ p q, sparseApply (inverse p) (A.col (choose q)) = if p=q then 1 else 0) :
    Fintype.card P ≤ (A.map f).rank :=
  rank_ge_of_sparse_diagonal A f choose inverse (fun _ => 1) (by simp) h

/-- Column relations give a rank upper bound, independent of the coefficient field. -/
theorem rank_le_of_sparse_span (A : Matrix I J R) (f : R →+* K)
    (choose : P → J) (coeff : J → List (P × R))
    (h : ∀ i j, sparseApply (coeff j) (fun p => A i (choose p)) = A i j) :
    (A.map f).rank ≤ Fintype.card P := by
  let B := (A.map f).submatrix id choose
  have hm : Submodule.span K (range (A.map f).col) ≤ Submodule.span K (range B.col) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    have he : (A.map f).col j = ((coeff j).map fun p => f p.2 • B.col p.1).sum := by
      funext i
      change f (A i j) = _
      rw [← h i j]
      rw [sparseApply_map]
      have hp := map_list_sum (LinearMap.proj i : (I → K) →ₗ[K] K)
        ((coeff j).map fun p => f p.2 • B.col p.1)
      rw [sparseApply, List.map_map]
      refine Eq.trans ?_ hp.symm
      rw [List.map_map]
      congr 1
    rw [he]
    apply list_sum_mem
    intro x hx
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p.1,rfl⟩)
  rw [Matrix.rank_eq_finrank_span_cols]
  exact (Submodule.finrank_mono hm).trans ((Matrix.rank_eq_finrank_span_cols B).symm.trans_le
    (Matrix.rank_le_card_width B))

end

end Trivector
