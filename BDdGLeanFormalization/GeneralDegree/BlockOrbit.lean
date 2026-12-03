module

public import BDdGLeanFormalization.GeneralDegree.CommonFrames

/-! # Simultaneous rank under independent blockwise changes of basis -/

open Module MvPolynomial PolynomialRank
open scoped Classical

namespace BDD.GeneralDegree

@[expose] public section

variable {K I ι H : Type*} [Field K] [Fintype I] [Fintype ι]

/-- One square matrix of independent coordinates per parent block. -/
def blockMatrix (x : I × ι × ι → K) (i : I) : Matrix ι ι K :=
  Matrix.of fun a b => x (i,a,b)

/-- The open locus where each block may act by an invertible change of basis. -/
theorem generic_invertible_block_matrices :
    Generic (fun x : I × ι × ι → K => ∀ i, (blockMatrix x i).det ≠ 0) := by
  apply Generic.forall_fintype
  intro i
  let A : Matrix ι ι (MvPolynomial (I × ι × ι) K) := Matrix.of fun a b => X (i,a,b)
  have he (x : I × ι × ι → K) : eval x A.det = (blockMatrix x i).det := by
    rw [RingHom.map_det]
    congr 1
    ext a b
    exact eval_X _
  let x₀ : I × ι × ι → K := fun x => (1 : Matrix ι ι K) x.2.1 x.2.2
  have h₀ : blockMatrix x₀ i = 1 := by ext; rfl
  refine ⟨A.det, ?_, fun x hx => by simpa only [← he x] using hx⟩
  intro h
  have hc := he x₀
  rw [h, map_zero, h₀, Matrix.det_one] at hc
  exact zero_ne_one hc

/-- Polynomial coordinates of fixed template rows acted on by a block matrix.
The templates for different outputs can use the same matrix variables. -/
noncomputable def orbitFrameSubstitution [AddCommGroup H] [Module K H]
    {d : I → ℕ} (b : Basis ι K H) (f : ∀ i, Fin (d i) → H) :
    (Σ i, Fin (d i) × ι) → MvPolynomial (I × ι × ι) K :=
  fun y => ∑ j, X (y.1, y.2.2, j) * C (b.equivFun (f y.1 y.2.1) j)

omit [Fintype I] in
theorem eval_orbitFrameSubstitution [AddCommGroup H] [Module K H]
    {d : I → ℕ} (b : Basis ι K H) (f : ∀ i, Fin (d i) → H)
    (x : I × ι × ι → K) (i : I) :
    exteriorPower.frameAt b (s := d i)
      (fun y => eval x (orbitFrameSubstitution b f ⟨i,y⟩)) =
    fun j => b.equivFun.symm ((blockMatrix x i).mulVec (b.equivFun (f i j))) := by
  funext j
  apply congrArg b.equivFun.symm
  funext a
  simp [orbitFrameSubstitution, blockMatrix,
    Matrix.mulVec, dotProduct]

/-- In the polynomial-matrix form of blockwise equivariant lifting, separate
rank witnesses suffice. Each determinant is included in the simultaneous
nonvanishing condition. The trace inequalities specify legality of the
particular specialized parent templates. -/
theorem rank_glue_of_block_orbit_witnesses [Infinite K]
    {L R m n m' n' : Type*} [AddCommGroup L] [Module K L] [FiniteDimensional K L]
    [AddCommGroup R] [Module K R] [FiniteDimensional K R]
    [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
    (A : Matrix m n (MvPolynomial (I × ι × ι) K))
    (B : Matrix m' n' (MvPolynomial (I × ι × ι) K))
    (S : (I × ι × ι → K) → Submodule K (L × R))
    {l r : ℕ}
    (hl : ∃ x, l ≤ (A.map (eval x)).rank)
    (hr : ∃ x, r ≤ (B.map (eval x)).rank)
    (htrace : ∀ x, (∀ i, (blockMatrix x i).det ≠ 0) →
      (A.map (eval x)).rank ≤ finrank K (PureCone.leftTrace (S x)) ∧
      (B.map (eval x)).rank ≤ finrank K (PureCone.rightTrace (S x))) :
    ∃ x, (∀ i, (blockMatrix x i).det ≠ 0) ∧ l+r ≤ finrank K (S x) :=
  PureCone.simultaneous_parent_rank A B S generic_invertible_block_matrices hl hr htrace

end

end BDD.GeneralDegree
