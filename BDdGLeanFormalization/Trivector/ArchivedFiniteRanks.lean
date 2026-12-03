module

public import BDdGLeanFormalization.Trivector.ArchivedCubicData
public import BDdGLeanFormalization.Trivector.FiniteMatrixLift
public import BDdGLeanFormalization.GeneralDegree.CubicCommonLine
import Mathlib.NumberTheory.LucasLehmer

/-! # Fixed archived matrices for the cubic finite inputs -/

namespace Trivector.Archived

@[expose] public section

open BDD.GeneralDegree

private theorem prime_rectModulus : Nat.Prime 2147483647 := by
  apply lucas_lehmer_sufficiency 31 (by decide)
  unfold LucasLehmerTest
  rw [LucasLehmer.residue_eq_zero_iff_sMod_eq_zero _ (by decide)]
  decide +kernel

instance : Fact (Nat.Prime 2147483647) := ⟨prime_rectModulus⟩

def ordinaryMatrix (n r : ℕ) :=
  (frameMatrix (archivedBitFrame (n := n) (ArchivedCubicData.ordinary[n-14]!)
    (Fin.val : Fin r → ℕ))).map (Int.castRingHom (ZMod 2))

def monitoredBase : BPoints 54 → ℕ
  | .inl _ => 27
  | .inr _ => 0

def monitoredIndex : BPoints 54 → ℕ
  | .inl i => i.val
  | .inr (.inl i) => 40+i.val
  | .inr (.inr i) => 80+i.val

noncomputable def monitoredMatrix :=
  (restrictRows (J := keepB 54) (frameMatrix
    (archivedGraphFrame (bAllowed 54) monitoredBase monitoredIndex ArchivedCubicData.monitored))).map
      (Int.castRingHom (ZMod 2))

def oneBlockBase {n e : ℕ} : FPoints n e → ℕ
  | .inl _ => 27
  | .inr _ => 0

def oneBlockIndex {n e : ℕ} : FPoints n e → ℕ
  | .inl i => if i.val < insideCount n 0 then i.val else insideCount n 0+freeCount n
  | .inr i => insideCount n 0+i.val

noncomputable def oneBlockMatrix (n : ℕ) (e : Fin 2) :=
  (restrictRows (J := keepF n) (frameMatrix
    (archivedGraphFrame (fAllowed n e.val) oneBlockBase oneBlockIndex
      (ArchivedCubicData.oneBlock[n-31]!)))).map (Int.castRingHom (ZMod 2))

def rectFrame (d g p : ℕ) {s t : ℕ} : RectFrame ℤ (Fin s) (Fin t) := fun i =>
  let row := (((ArchivedCubicData.rectangles[d-4]!)[g]!)[p]!)[i.val]!
  ((fun j => row[j.val]!), fun j => row[s+j.val]!)

def rectMinor {s t : ℕ} (ht : 0 < t) (d g p : ℕ) (i : Fin 3) : Fin s ⊕ Fin t :=
  let j := (((ArchivedCubicData.rectMinorColumns[d-4]!)[g]!)[p]!)[i.val]!
  if h : j < s then .inl ⟨j,h⟩ else .inr ⟨(j-s)%t, Nat.mod_lt _ ht⟩

def rectangleMatrix {d : ℕ} (hd : 0 < d) :=
  (rectCertificateMatrix hd (fun i => rectFrame d 0 i.val)
    (fun i => rectFrame d 1 i.val) (fun i => rectFrame d 2 i.val)).map
      (Int.castRingHom (ZMod 2147483647))

/-- Exactly the fixed rank conditions supplying the four finite cubic families.
Coincident ordinary floor and ceiling orders use the same matrix. -/
def CubicFiniteMatrixRanks : Prop :=
  (rectWidth 4 ≤ (rectangleMatrix (d := 4) (by decide)).rank) ∧
  (rectWidth 5 ≤ (rectangleMatrix (d := 5) (by decide)).rank) ∧
  (18954 ≤ monitoredMatrix.rank) ∧
  (∀ n, 31 ≤ n → n ≤ 57 → ∀ e : Fin 2,
    (if e.val = 0 then W n-H n else W n) ≤ (oneBlockMatrix n e).rank) ∧
  (∀ n, 14 ≤ n → n ≤ 43 →
    (M n/D n)*D n ≤ (ordinaryMatrix n (M n/D n)).rank ∧
    M n ≤ (ordinaryMatrix n ((M n+D n-1)/D n)).rank)

variable {K : Type*} [Field K] [CharZero K]

private theorem monitored_of_rank (h : 18954 ≤ monitoredMatrix.rank) : B K 54 := by
  refine mixed_of_archived_graph (bAllowed 54) monitoredBase monitoredIndex ArchivedCubicData.monitored
    ?_ ?_ (keepB 54) h
  · rintro (i | i | i) <;> simp [monitoredBase]
  · rintro (i | i | i) j <;> simp [monitoredBase, bAllowed, inLeftBlock, inRightBlock]; omega

private theorem oneBlock_of_rank {n : ℕ} (hn : 31 ≤ n) (e : Fin 2)
    (h : (if e.val = 0 then W n-H n else W n) ≤ (oneBlockMatrix n e).rank) : F K n e := by
  refine mixed_of_archived_graph (fAllowed n e.val) oneBlockBase oneBlockIndex
    (ArchivedCubicData.oneBlock[n-31]!) ?_ ?_ (keepF n) h
  · rintro (i | i) <;> simp [oneBlockBase] <;> omega
  · rintro (i | i) j <;> simp [oneBlockBase, fAllowed, inLeftBlock]

set_option maxRecDepth 4096 in
private theorem rect4_of_rank (h : rectWidth 4 ≤ (rectangleMatrix (d := 4) (by decide)).rank) :
    Rect K 4 := by
  apply rect_of_archived_matrix (d := 4) (p := 2147483647) (by decide)
    (fun i => rectFrame 4 0 i.val) (fun i => rectFrame 4 1 i.val) (fun i => rectFrame 4 2 i.val)
  · have hc : ∀ i : Fin 4, certificateDet 3 (rectFrameMinor (rectFrame 4 0 i.val)
        (rectMinor (s := 9) (t := 4) (by decide) 4 0 i.val)) ≠ 0 := by decide +kernel
    exact fun i => rectIndependent_of_minor _ _ (hc i)
  · have hc : ∀ i : Fin 4, certificateDet 3 (rectFrameMinor (rectFrame 4 1 i.val)
        (rectMinor (s := 9) (t := 4) (by decide) 4 1 i.val)) ≠ 0 := by decide +kernel
    exact fun i => rectIndependent_of_minor _ _ (hc i)
  · have hc : ∀ i : Fin 9, certificateDet 3 (rectFrameMinor (rectFrame 4 2 i.val)
        (rectMinor (s := 9) (t := 9) (by decide) 4 2 i.val)) ≠ 0 := by decide +kernel
    exact fun i => rectIndependent_of_minor _ _ (hc i)
  · exact h

set_option maxRecDepth 4096 in
private theorem rect5_of_rank (h : rectWidth 5 ≤ (rectangleMatrix (d := 5) (by decide)).rank) :
    Rect K 5 := by
  apply rect_of_archived_matrix (d := 5) (p := 2147483647) (by decide)
    (fun i => rectFrame 5 0 i.val) (fun i => rectFrame 5 1 i.val) (fun i => rectFrame 5 2 i.val)
  · have hc : ∀ i : Fin 5, certificateDet 3 (rectFrameMinor (rectFrame 5 0 i.val)
        (rectMinor (s := 9) (t := 5) (by decide) 5 0 i.val)) ≠ 0 := by decide +kernel
    exact fun i => rectIndependent_of_minor _ _ (hc i)
  · have hc : ∀ i : Fin 5, certificateDet 3 (rectFrameMinor (rectFrame 5 1 i.val)
        (rectMinor (s := 9) (t := 5) (by decide) 5 1 i.val)) ≠ 0 := by decide +kernel
    exact fun i => rectIndependent_of_minor _ _ (hc i)
  · have hc : ∀ i : Fin 9, certificateDet 3 (rectFrameMinor (rectFrame 5 2 i.val)
        (rectMinor (s := 9) (t := 9) (by decide) 5 2 i.val)) ≠ 0 := by decide +kernel
    exact fun i => rectIndependent_of_minor _ _ (hc i)
  · exact h

/-- The specified numerical ranks suffice for every remaining cubic base. -/
theorem finite_inputs_of_matrix_ranks (h : CubicFiniteMatrixRanks) : CubicFiniteInputs K := by
  obtain ⟨h4,h5,hB,hF,hO⟩ := h
  refine ⟨?_, monitored_of_rank hB, ?_, ?_⟩
  · intro d hd hd'
    have he : d = 4 ∨ d = 5 := by omega
    rcases he with rfl | rfl
    · exact rect4_of_rank h4
    · exact rect5_of_rank h5
  · exact fun n hn hn' e => oneBlock_of_rank hn e (hF n hn hn' e)
  · intro n hn hn'
    rw [OrdinaryCheckpoints, ite_eq_right (by omega : n ≠ 7), ite_eq_right (by omega : n ≠ 9)]
    exact ⟨ordinary_of_archived_matrix _ (hO n hn hn').1,
      ordinary_of_archived_matrix _ (hO n hn hn').2⟩

/-- Degree three is reduced to the ranks of the specified finite matrices. -/
theorem classification_of_matrix_ranks (h : CubicFiniteMatrixRanks) :
    ∀ n r, 6 ≤ n → fullGenericRank K n r = expectedRank n r :=
  (finite_inputs_of_matrix_ranks h).classification

/-- The ordinary cubic child needs only the same fixed matrices. -/
theorem archived_253_left_of_matrix_ranks (h : CubicFiniteMatrixRanks) :
    ∃ v : (s : PolynomialRank.Families.Slot (CubicPiece.count 2628 16 151503)) →
        Fin s.1.size → (Fin 250 → K),
      (∀ s, LinearIndependent K (v s)) ∧
      Module.finrank K ↥(⨆ s : PolynomialRank.Families.Slot (CubicPiece.count 2628 16 151503),
        s.1.space (Submodule.span K (Set.range (v s)))) = 2559956 :=
  archived_253_left_from_cubic_finite (finite_inputs_of_matrix_ranks h)

/-- Both historical children and their common parent attain the required
ranks, conditional only on the specified cubic matrices. -/
theorem archived_253_common_line_of_matrix_ranks (h : CubicFiniteMatrixRanks) :
    ∃ f : CommonLine.Frames (Fin 250 → K) 2628 15 1 151503 5401,
      (∀ i, LinearIndependent K (f i)) ∧
      LinearIndependent K (fun j : Fin 15 × Fin 2 => f (.inr (.inl j.1)) j.2) ∧
      2565357 ≤ Module.finrank K (CommonLine.left (K := K) f) ∧
      31123 ≤ Module.finrank K (CommonLine.right (K := K) f) ∧
      Module.finrank K (CommonLine.parent (K := K) f) = 2596480 :=
  archived_253_common_line_from_cubic_finite (finite_inputs_of_matrix_ranks h)

end
end Trivector.Archived
