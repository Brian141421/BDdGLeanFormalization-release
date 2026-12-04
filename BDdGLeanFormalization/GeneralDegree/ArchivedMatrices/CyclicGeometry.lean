module

public import BDdGLeanFormalization.GeneralDegree.ArchivedMatrices.Basic
public import BDdGLeanFormalization.Rank.CyclicBlocks
import Mathlib.GroupTheory.OrderOfElement

/-! # Diagonal orbit semantics of the archived graph columns -/

namespace BDD.GeneralDegree.ArchivedMatrices

@[expose] public section

open RankCertificate Set Module

variable {K : Type*} [Field K] {q h m : Nat}

abbrev GraphColumn (q h : Nat) := Unit ⊕ (Fin (q+1) × Fin h)

/-- The frame after simultaneous coordinate scaling and chart normalization. -/
def diagonalGraph (d : Fin (q+1+h) → K) (f : Frame K (Fin (q+1+h)) q) :
    Frame K (Fin (q+1+h)) q :=
  fun i a => (d (i.castAdd h))⁻¹ * d a * f i a

/-- The diagonal row scalars for a fixed determinant column. A replacement
uses the inverse scalar of its new axis, so that its basis row stays normalized. -/
def graphRowScalars (d : Fin (q+1+h) → K) (c : GraphColumn q h) : Fin (q+1) → K :=
  fun i => match c with
  | .inl _ => (d (i.castAdd h))⁻¹
  | .inr (j,a) => if i = j then (d (a.natAdd (q+1)))⁻¹ else (d (i.castAdd h))⁻¹

def graphColumnVector (f : Frame K (Fin (q+1+h)) q) (c : GraphColumn q h) :
    powersetCard (Fin (q+1+h)) (q+1) → K :=
  (graphMatrix (fun (_ : Fin 1) => f)).col (0,c)

private def graphColumnFrame (f : Frame K (Fin (q+1+h)) q) (c : GraphColumn q h) :
    Frame K (Fin (q+1+h)) q :=
  match c with
  | .inl _ => f
  | .inr (i,j) => fun r a => if r = i then if a = j.natAdd (q+1) then 1 else 0 else f r a

private theorem graphColumnVector_apply (f : Frame K (Fin (q+1+h)) q) (c : GraphColumn q h)
    (s : powersetCard (Fin (q+1+h)) (q+1)) :
    graphColumnVector f c s =
      (Matrix.of fun i j => graphColumnFrame f c i (powersetCard.ofFinEmbEquiv.symm s j)).det := by
  cases c <;> rfl

theorem graphRowScalars_ne_zero (d : Fin (q+1+h) → K) (nonzero : ∀ a, d a ≠ 0)
    (c : GraphColumn q h) (i : Fin (q+1)) :
    graphRowScalars d c i ≠ 0 := by
  cases c
  · exact inv_ne_zero (nonzero _)
  · rename_i ij
    obtain ⟨j,a⟩ := ij
    by_cases same : i = j <;> simp [graphRowScalars, same, nonzero]

/-- Every radial or complementary replacement column transforms by the
exterior coordinate character and a nonzero scalar specific to that column. -/
theorem graphColumnVector_diagonal (d : Fin (q+1+h) → K) (nonzero : ∀ a, d a ≠ 0)
    (f : Frame K (Fin (q+1+h)) q) (c : GraphColumn q h)
    (s : powersetCard (Fin (q+1+h)) (q+1)) :
    graphColumnVector (diagonalGraph (q := q) d f) c s =
      (∏ i, graphRowScalars d c i) *
      (∏ j : Fin (q+1), d (powersetCard.ofFinEmbEquiv.symm s j)) * graphColumnVector f c s := by
  let scale := graphRowScalars d c
  let axes := powersetCard.ofFinEmbEquiv.symm s
  let A : Matrix (Fin (q+1)) (Fin (q+1)) K := Matrix.of fun i j => graphColumnFrame f c i (axes j)
  rw [graphColumnVector_apply, graphColumnVector_apply]
  have entry (i : Fin (q+1)) (a : Fin (q+1+h)) :
      graphColumnFrame (diagonalGraph (q := q) d f) c i a =
        scale i * (d a * graphColumnFrame f c i a) := by
    rcases c with _ | ⟨j,b⟩
    · simp [graphColumnFrame, scale, graphRowScalars, diagonalGraph, mul_assoc]
    · by_cases hi : i = j
      · by_cases ha : a = b.natAdd (q+1)
        · simp [graphColumnFrame, scale, graphRowScalars, hi, ha, nonzero]
        · simp [graphColumnFrame, scale, graphRowScalars, hi, ha]
      · simp [graphColumnFrame, scale, graphRowScalars, diagonalGraph, hi, mul_assoc]
  have mat : (Matrix.of fun i j => graphColumnFrame (diagonalGraph (q := q) d f) c i (axes j)) =
      Matrix.of (fun i j => scale i * (Matrix.of fun i j => d (axes j) * A i j) i j) := by
    ext i j
    exact entry i (axes j)
  change (Matrix.of fun i j => graphColumnFrame (diagonalGraph (q := q) d f) c i (axes j)).det = _
  rw [mat, Matrix.det_mul_column, Matrix.det_mul_row]
  simp only [scale, axes, A, mul_assoc]

/-- Exterior character of a support under diagonal weights modulo the period. -/
def graphCharacter (w : Fin (q+1+h) → Fin m) (hm : 0 < m)
    (s : powersetCard (Fin (q+1+h)) (q+1)) : Fin m :=
  ⟨(∑ j : Fin (q+1), (w (powersetCard.ofFinEmbEquiv.symm s j)).val)%m, Nat.mod_lt _ hm⟩

private theorem diagonalWeight_product (w : Fin (q+1+h) → Fin m) (hm : 0 < m)
    (ζ : K) (period : ζ^m = 1) (t : Fin m)
    (s : powersetCard (Fin (q+1+h)) (q+1)) :
    (∏ j : Fin (q+1), ζ^(t.val*(w (powersetCard.ofFinEmbEquiv.symm s j)).val)) =
      ζ^(t.val*(graphCharacter (q := q) w hm s).val) := by
  rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum]
  apply pow_eq_pow_of_modEq _ period
  exact Nat.ModEq.mul_left _ (Nat.mod_modEq _ _).symm

/-- The span of graph columns of normalized orbit frames is precisely the
coordinate orbit span of the seed graph columns. -/
theorem span_diagonalGraph_orbit {J : Type*} (w : Fin (q+1+h) → Fin m) (hm : 0 < m)
    (ζ : K) (period : ζ^m = 1) (ζne : ζ ≠ 0)
    (f : J → Frame K (Fin (q+1+h)) q) :
    Submodule.span K (range (fun a : Fin m × (J × GraphColumn q h) =>
      graphColumnVector (diagonalGraph (q := q) (fun j => ζ^(a.1.val*(w j).val)) (f a.2.1)) a.2.2)) =
      cyclicOrbitSpan (graphCharacter (q := q) w hm) ζ (fun a : J × GraphColumn q h =>
        graphColumnVector (f a.1) a.2) := by
  let raw (a : Fin m × (J × GraphColumn q h)) :=
    characterAction (graphCharacter (q := q) w hm) (fun c => ζ^(a.1.val*c.val))
      (graphColumnVector (f a.2.1) a.2.2)
  let d (a : Fin m × (J × GraphColumn q h)) (j : Fin (q+1+h)) :=
    ζ^(a.1.val*(w j).val)
  let scalar (a : Fin m × (J × GraphColumn q h)) := ∏ i, graphRowScalars (d a) a.2.2 i
  have nz (a : Fin m × (J × GraphColumn q h)) : scalar a ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => graphRowScalars_ne_zero _ (fun j => pow_ne_zero _ ζne) _ i)
  have aligns (a : Fin m × (J × GraphColumn q h)) :
      graphColumnVector (diagonalGraph (q := q) (d a) (f a.2.1)) a.2.2 = scalar a • raw a := by
    funext s
    rw [graphColumnVector_diagonal _ (fun _ => pow_ne_zero _ ζne)]
    change scalar a * (∏ j : Fin (q+1), ζ^(a.1.val*(w (powersetCard.ofFinEmbEquiv.symm s j)).val)) *
      graphColumnVector (f a.2.1) a.2.2 s =
        scalar a * (ζ^(a.1.val*(graphCharacter (q := q) w hm s).val) *
          graphColumnVector (f a.2.1) a.2.2 s)
    rw [diagonalWeight_product w hm ζ period a.1 s, mul_assoc]
  unfold cyclicOrbitSpan
  change Submodule.span K (range (fun a => graphColumnVector
    (diagonalGraph (q := q) (d a) (f a.2.1)) a.2.2)) = Submodule.span K (range raw)
  simp_rw [aligns]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    have mem : scalar a • raw a ∈ Submodule.span K (range (fun b => scalar b • raw b)) :=
      Submodule.subset_span ⟨a,rfl⟩
    simpa [smul_smul, inv_mul_cancel₀ (nz a)] using
      Submodule.smul_mem (Submodule.span K (range (fun b => scalar b • raw b))) (scalar a)⁻¹ mem

/-- Cyclic elimination appends the replacement axis after the retained
rows. Moving it back to the original slot changes only a column sign. -/
theorem det_append_replacement {R : Type*} [CommRing R] {k : Nat}
    (A : Matrix (Fin (k+1)) (Fin (k+1)) R) (row : Fin (k+1) → R) (i : Fin (k+1)) :
    (Matrix.of (fun r j => Fin.lastCases row (fun a => A (i.succAbove a)) r j)).det =
      (-1)^(k+i.val) * (Matrix.of (fun r j => if r = i then row j else A r j)).det := by
  rw [Matrix.det_succ_row _ (Fin.last k), Matrix.det_succ_row _ i, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.of_apply, Fin.lastCases_last, ite_true, Fin.val_last]
  have minor : (Matrix.of (fun r j => Fin.lastCases row (fun a => A (i.succAbove a)) r j)).submatrix
      (Fin.last k).succAbove j.succAbove =
      (Matrix.of (fun r j => if r = i then row j else A r j)).submatrix i.succAbove j.succAbove := by
    ext r a
    simp [Fin.succAbove_ne]
  have sign : (-1 : R)^(k+j.val) = (-1)^(k+i.val)*(-1)^(i.val+j.val) := by
    have even : (-1 : R)^(2*i.val) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
    rw [← pow_add, show k+i.val+(i.val+j.val) = k+j.val+2*i.val by omega,
      pow_add (-1 : R) (k+j.val) (2*i.val), even, mul_one]
  rw [minor, sign]
  ring

theorem graphColumnVector_append_replacement (f : Frame K (Fin (q+1+h)) q)
    (i : Fin (q+1)) (a : Fin h) (s : powersetCard (Fin (q+1+h)) (q+1)) :
    (Matrix.of fun r j =>
      Fin.lastCases (motive := fun _ => Fin (q+1) → K)
        (fun j => if powersetCard.ofFinEmbEquiv.symm s j = a.natAdd (q+1) then 1 else 0)
        (fun l j => f (i.succAbove l) (powersetCard.ofFinEmbEquiv.symm s j)) r j).det =
      (-1)^(q+i.val) * graphColumnVector f (.inr (i,a)) s := by
  rw [graphColumnVector_apply]
  let M : Matrix (Fin (q+1)) (Fin (q+1)) K :=
    Matrix.of fun r j => f r (powersetCard.ofFinEmbEquiv.symm s j)
  have keep : (fun l : Fin q => M (i.succAbove l)) =
      (fun l j => f (i.succAbove l) (powersetCard.ofFinEmbEquiv.symm s j)) := by
    funext l j
    rfl
  rw [← keep]
  simpa only [M, Matrix.of_apply, graphColumnFrame] using
    det_append_replacement M
      (fun j => if powersetCard.ofFinEmbEquiv.symm s j = a.natAdd (q+1) then 1 else 0) i

end
end BDD.GeneralDegree.ArchivedMatrices
