module

public import BDdGLeanFormalization.GeneralDegree.SmallBlocks.SeedData
public import BDdGLeanFormalization.ExteriorFiltration
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic

/-! # Verified signed coordinate matrices for exterior wedges -/

open Module Matrix Set Set.powersetCard exteriorPower

namespace BDD.GeneralDegree.SmallBlocks

@[expose] public section

def frameAt (n p : ℕ) (data : List (List ℤ)) (i : Fin p) (j : Fin n) : ℤ :=
  SeedData.intEntry data i.val j.val

def rowsAt {n p : ℕ} (hn : 0 < n) (rows : List (List ℕ)) (i : ℕ) (j : Fin p) : Fin n :=
  SeedData.finAt n hn (rows.getD i []) j.val

def coeffMatrix {n p r m : ℕ} (hn : 0 < n) (rows : List (List ℕ))
    (wedges : List (List (List ℤ))) : Matrix (Fin r) (Fin m) ℤ :=
  Matrix.of fun i j => certificateDet p
    (Matrix.of fun a b => frameAt n p (wedges.getD j.val []) a (rowsAt hn rows i.val b))

noncomputable def wedgeAt (K : Type*) [Field K] {n p : ℕ}
    (frame : Fin p → Fin n → ℤ) : ⋀[K]^p (Fin n → K) :=
  ιMulti K p (fun i j => (frame i j : K))

noncomputable def coordProbe (K : Type*) [Field K] {n p : ℕ}
    (row : Fin p ↪o Fin n) : (⋀[K]^p (Fin n → K)) →ₗ[K] K :=
  ((Pi.basisFun K (Fin n)).exteriorPower p).coord (ofFinEmbEquiv row)

theorem coordProbe_apply (K : Type*) [Field K] {n p : ℕ} (row : Fin p ↪o Fin n)
    (frame : Fin p → Fin n → ℤ) :
    coordProbe K row (wedgeAt K frame) =
      (certificateDet p (Matrix.of fun i j => frame i (row j)) : K) := by
  rw [coordProbe,wedgeAt, Basis.coord_apply, repr_ιMulti_eq_det, Equiv.symm_apply_apply,certificateDet_eq]
  let A : Matrix (Fin p) (Fin p) ℤ := Matrix.of fun i j => frame i (row j)
  suffices eq : Matrix.of (fun i j => (Pi.basisFun K (Fin n)).coord (row j)
      (fun t => (frame i t : K))) = A.map (Int.castRingHom K) by
    rw [eq]
    exact ((Int.castRingHom K).map_det A).symm
  ext i j
  simp [A]

variable (K : Type*) [Field K]

theorem rank_cast_of_left_inverse {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℤ} {B : Matrix n m ℤ} (h : B*A=1) :
    (A.map (Int.castRingHom K)).rank = Fintype.card n := by
  have he : B.map (Int.castRingHom K)*A.map (Int.castRingHom K)=1 := by
    rw [← Matrix.map_mul (f := Int.castRingHom K), h]
    exact map_one (Int.castRingHom K).mapMatrix
  have hl := rank_mul_le_right (B.map (Int.castRingHom K)) (A.map (Int.castRingHom K))
  rw [he,rank_one] at hl
  exact le_antisymm (rank_le_card_width _) hl

theorem rank_cast_le_of_relations {m n l : Type*} [Fintype m] [Fintype n] [Fintype l]
    [DecidableEq l] {A : Matrix m n ℤ} {R : Matrix n l ℤ} (free : l → n)
    (hz : A*R=0) (he : R.submatrix free id = 1) :
    (A.map (Int.castRingHom K)).rank ≤ Fintype.card n - Fintype.card l := by
  let C := A.map (Int.castRingHom K)
  let D := R.map (Int.castRingHom K)
  have hzero : C*D=0 := by
    change A.map (Int.castRingHom K) * R.map (Int.castRingHom K) = 0
    rw [← Matrix.map_mul (f := Int.castRingHom K),hz]
    ext i j
    simp
  have hsub : D.submatrix free id = (1 : Matrix l l K) := by
    change (Int.castRingHom K).mapMatrix (R.submatrix free id) = _
    rw [he,map_one]
  have hD : Fintype.card l ≤ D.rank := by
    rw [← rank_one (R := K),← hsub]
    exact rank_submatrix_le _ _ _
  have hker : LinearMap.range D.mulVecLin ≤ LinearMap.ker C.mulVecLin := by
    rintro _ ⟨x,rfl⟩
    have hc := congrArg (fun N : Matrix m l K => N.mulVecLin x) hzero
    simpa only [mulVecLin_mul,LinearMap.comp_apply,mulVecLin_zero,LinearMap.zero_apply,LinearMap.mem_ker] using hc
  have h₁ := Submodule.finrank_mono hker
  have h₂ := C.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at h₂
  change D.rank ≤ _ at h₁
  have h₂' : C.rank + finrank K C.mulVecLin.ker = Fintype.card n := h₂
  change C.rank ≤ _
  omega

set_option maxHeartbeats 1000000 in
/-- The first columns are signed coordinate vectors. The inverse of the
remaining quotient minor therefore suffices for the full rank lower bound. -/
theorem rank_cast_ge_of_quotient {m n i j : Type*} [Fintype m] [Fintype n]
    [Fintype i] [Fintype j] [DecidableEq i] [DecidableEq j]
    {A : Matrix m n ℤ} (r₁ : i → m) (r₂ : j → m) (c₁ : i → n) (c₂ : j → n)
    {X : Matrix i i ℤ} {Y : Matrix j j ℤ}
    (h₁ : X*A.submatrix r₁ c₁ = 1) (h₂ : A.submatrix r₂ c₁ = 0)
    (h₃ : Y*A.submatrix r₂ c₂ = 1) :
    Fintype.card i + Fintype.card j ≤ (A.map (Int.castRingHom K)).rank := by
  let B : Matrix (i ⊕ j) (i ⊕ j) ℤ := A.submatrix (Sum.elim r₁ r₂) (Sum.elim c₁ c₂)
  let P : Matrix i j ℤ := A.submatrix r₁ c₂
  have hb : B = Matrix.fromBlocks (A.submatrix r₁ c₁) P 0 (A.submatrix r₂ c₂) := by
    apply Matrix.ext
    intro x y
    cases x <;> cases y
    · rfl
    · rfl
    · rename_i x y
      exact congrFun (congrFun h₂ x) y
    · rfl
  have hx : IsUnit (A.submatrix r₁ c₁).det := by
    have h := congrArg Matrix.det h₁
    rw [Matrix.det_mul,Matrix.det_one] at h
    exact isUnit_of_mul_isUnit_right (by rw [h]; exact isUnit_one)
  have hy : IsUnit (A.submatrix r₂ c₂).det := by
    have h := congrArg Matrix.det h₃
    rw [Matrix.det_mul,Matrix.det_one] at h
    exact isUnit_of_mul_isUnit_right (by rw [h]; exact isUnit_one)
  have hd : IsUnit B.det := by
    rw [hb,Matrix.det_fromBlocks_zero₂₁]
    exact hx.mul hy
  have hdK : ((B.map (Int.castRingHom K)).det) ≠ 0 := by
    change ((Int.castRingHom K).mapMatrix B).det ≠ 0
    rw [← RingHom.map_det]
    exact (hd.map (Int.castRingHom K)).ne_zero
  have hr : (B.map (Int.castRingHom K)).rank ≤ (A.map (Int.castRingHom K)).rank :=
    rank_submatrix_le (A.map (Int.castRingHom K)) (Sum.elim r₁ r₂) (Sum.elim c₁ c₂)
  have he : (B.map (Int.castRingHom K)).rank = Fintype.card (i ⊕ j) :=
    Matrix.rank_of_det_ne_zero hdK
  exact (Fintype.card_sum.symm.trans he.symm).le.trans hr

/-- The signed probe columns are the exterior coordinates of the literal wedges. -/
theorem rank_wedge_span {n p r m : ℕ} (hn : 0 < n) (rows : List (List ℕ))
    (wedges : List (List (List ℤ)))
    (row : Fin r → Fin p ↪o Fin n) (hrow : ∀ i j, row i j = rowsAt hn rows i.val j)
    (hinj : Function.Surjective row) :
    finrank K (Submodule.span K (Set.range fun j : Fin m =>
      wedgeAt K (frameAt n p (wedges.getD j.val [])))) =
      (coeffMatrix (p := p) (r := r) (m := m) hn rows wedges |>.map (Int.castRingHom K)).rank := by
  let P := LinearMap.pi fun i => coordProbe K (row i)
  have hP : Function.Injective P := by
    intro x y hxy
    let b := (Pi.basisFun K (Fin n)).exteriorPower p
    apply b.repr.injective
    ext j
    obtain ⟨i,hi⟩ := hinj (ofFinEmbEquiv.symm j)
    have he := congrArg (fun v : Fin r → K => v i) hxy
    change b.repr x (ofFinEmbEquiv (row i)) = b.repr y (ofFinEmbEquiv (row i)) at he
    rwa [hi,Equiv.apply_symm_apply] at he
  have hcol (j : Fin m) : P (wedgeAt K (frameAt n p (wedges.getD j.val []))) =
      ((coeffMatrix (p := p) (r := r) (m := m) hn rows wedges).map (Int.castRingHom K)).col j := by
    funext i
    change coordProbe K (row i) _ = _
    rw [coordProbe_apply]
    rw [Matrix.col_apply,Matrix.map_apply,coeffMatrix,Matrix.of_apply]
    simp only [hrow]
    rfl
  rw [Matrix.rank_eq_finrank_span_cols]
  have eq : (Submodule.span K (Set.range fun j : Fin m =>
      wedgeAt K (frameAt n p (wedges.getD j.val [])))).map P =
      Submodule.span K (Set.range ((coeffMatrix (p := p) (r := r) (m := m) hn rows wedges).map
        (Int.castRingHom K)).col) := by
    rw [Submodule.map_span, ← Set.range_comp]
    congr 2
    exact funext hcol
  exact (Submodule.equivMapOfInjective _ hP _).finrank_eq.trans (congrArg (fun S : Submodule K (Fin r → K) => finrank K S) eq)

/-- A list of rows gives all exterior coordinates once it has the binomial
length and distinct ordered entries. -/
theorem rows_surjective {n p r : ℕ} (row : Fin r → Fin p ↪o Fin n)
    (hi : Function.Injective row) (hc : r = n.choose p) : Function.Surjective row := by
  apply ((Fintype.bijective_iff_injective_and_card row).mpr ⟨hi,?_⟩).2
  rw [Fintype.card_fin,hc, Fintype.card_congr (ofFinEmbEquiv : (Fin p ↪o Fin n) ≃ powersetCard (Fin n) p)]
  rw [← Nat.card_eq_fintype_card,Set.powersetCard.card,Nat.card_fin]

/-- A checked nonzero full-frame determinant supplies the ambient adapted basis. -/
noncomputable def frameBasis {n : ℕ} (f : Fin n → Fin n → ℤ)
    (hf : IsUnit (certificateDet n (Matrix.of f))) :
    Basis (Fin n) K (Fin n → K) := by
  let A : Matrix (Fin n) (Fin n) K := (Matrix.of f).transpose.map (Int.castRingHom K)
  have hd : IsUnit A.det := by
    change IsUnit ((Int.castRingHom K).mapMatrix (Matrix.of f).transpose).det
    rw [← RingHom.map_det,Matrix.det_transpose,← certificateDet_eq]
    exact hf.map (Int.castRingHom K)
  exact (Pi.basisFun K (Fin n)).map (A.toLinearEquiv (Pi.basisFun K (Fin n)) hd)

theorem frameBasis_apply {n : ℕ} (f : Fin n → Fin n → ℤ)
    (hf : IsUnit (certificateDet n (Matrix.of f))) (i j : Fin n) :
    frameBasis K f hf i j = (f i j : K) := by
  simp only [frameBasis,Basis.map_apply,Matrix.toLinearEquiv_apply,Matrix.toLin_eq_toLin',
    Pi.basisFun_apply, Matrix.toLin'_apply',Matrix.mulVecLin_apply,Matrix.mulVec_single_one,Matrix.col_apply,
    Matrix.map_apply,Matrix.transpose_apply,Matrix.of_apply]
  rfl


end
end BDD.GeneralDegree.SmallBlocks
