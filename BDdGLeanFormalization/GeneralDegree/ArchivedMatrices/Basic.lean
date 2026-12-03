module

public import BDdGLeanFormalization.GeneralDegree.ReplayBatch
import Mathlib.Tactic

/-! # Literal archived graph frames and their tangent matrices -/

open Set

namespace BDD.GeneralDegree.ArchivedMatrices

@[expose] public section

/-- A seed frame and the order of its actual diagonal sign subgroup. -/
structure SignSeed where
  group : ℕ
  rows : Array (Array ℕ)

/-- Three ways to store ordered graph frames without storing the tangent matrices. -/
inductive Encoding
  | binary (rows : Array (Array ℕ))
  | packed (bits : ℕ) (rows : Array (Array ℕ))
  | nested (weights : Array ℕ) (seeds : List SignSeed)

/-- Look up a point in the concatenation of the sign orbits, returning its
seed and its local group element. -/
def signPoint : List SignSeed → ℕ → Option (SignSeed × ℕ)
  | [], _ => none
  | seed :: seeds, j => if j < seed.group then some (seed, j)
      else signPoint seeds (j - seed.group)

/-- The character of a low-bit sign group element at one coordinate. -/
def diagonalSign (g weight : ℕ) : ℤ :=
  (-1) ^ ((List.range (weight.log2 + 1)).countP fun b => g.testBit b && weight.testBit b)

/-- Entry of the integer lift. A sign orbit multiplies both the column and
the row's pivot coordinate signs, implementing the archived normalization. -/
def Encoding.entry : Encoding → ℕ → ℕ → ℕ → ℤ
  | .binary rows, t, i, j => if ((rows[t]!)[i]!).testBit j then 1 else 0
  | .packed bits rows, t, i, j => (((rows[t]!)[i]!) >>> (bits*j)) % 2^bits
  | .nested weights seeds, t, i, j =>
      match signPoint seeds t with
      | none => 0
      | some (seed, g) =>
          diagonalSign g weights[i]! * diagonalSign g weights[j]! * (seed.rows[i]!)[j]!

/-- The selected prefix must end at an actual point. A nested prefix must
also end at an accepted-seed boundary. -/
def Encoding.validPrefix : Encoding → ℕ → Bool
  | .binary rows, r | .packed _ rows, r => decide (r ≤ rows.size)
  | .nested _ seeds, r =>
    let rec boundary : List SignSeed → ℕ → Bool
      | [], j => j == 0
      | z :: zs, j => j == 0 || (decide (z.group ≤ j) && boundary zs (j - z.group))
    boundary seeds r

/-- The selected prefix of a literal archived coordinate source. Its exterior
degree is `predDegree + 1`. -/
structure Spec where
  predDegree : ℕ
  height : ℕ
  order : ℕ
  prime : ℕ
  frames : Encoding

def Spec.key (s : Spec) : RootKey := ⟨s.predDegree + 1, s.height, s.order⟩

def Spec.frame (s : Spec) :
    Fin s.order → Frame ℤ (Fin (s.predDegree + 1 + s.height)) s.predDegree :=
  fun t i j => s.frames.entry t.val i.val j.val

/-- The archived graph matrix uses the full-frame radial wedge and the
derivatives in nonpivot coordinates. Matrix entries are evaluated on demand. -/
def graphMatrix {R : Type*} [CommRing R] {q h r : ℕ}
    (v : Fin r → Frame R (Fin (q+1+h)) q) :
    Matrix (powersetCard (Fin (q+1+h)) (q+1)) (Fin r × (Unit ⊕ (Fin (q+1) × Fin h))) R :=
  Matrix.of fun S c => match c.2 with
    | .inl _ => (Matrix.of fun i j : Fin (q+1) => v c.1 i (powersetCard.ofFinEmbEquiv.symm S j)).det
    | .inr (i,j) => frameMatrix v S (c.1,i,j.natAdd (q+1))

theorem graphMatrix_map {R S : Type*} [CommRing R] [CommRing S] {q h r : ℕ}
    (f : R →+* S) (v : Fin r → Frame R (Fin (q+1+h)) q) :
    (graphMatrix v).map f = graphMatrix (fun t i j => f (v t i j)) := by
  ext s c
  obtain ⟨t,c⟩ := c
  cases c with
  | inl z =>
    simp only [graphMatrix, Matrix.map_apply, Matrix.of_apply, RingHom.map_det]
    congr 1
  | inr ij =>
    exact congrFun (congrFun (frameMatrix_map f v) s) (t,ij.1,ij.2.natAdd (q+1))

open exteriorPower Module in
/-- Each column is a signed derivative or the radial wedge of the actual
frame. This bounds the adapted rank by the rank of the full replacements. -/
theorem graphMatrix_rank_le_frameMatrix {K : Type*} [Field K] {q h r : ℕ}
    (v : Fin r → Frame K (Fin (q+1+h)) q) :
    (graphMatrix v).rank ≤ (frameMatrix v).rank := by
  let b := Pi.basisFun K (Fin (q+1+h))
  let e := (b.exteriorPower (q+1)).equivFun
  have hspan : Submodule.span K (range (graphMatrix v).col) ≤ (tangentSpan v).map e.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨t,z | ⟨i,j⟩⟩,rfl⟩
    · have hcol : (graphMatrix v).col (t,Sum.inl z) = e (ιMulti K (q+1) (v t)) := by
        funext s
        rw [show e (ιMulti K (q+1) (v t)) s =
          (b.exteriorPower (q+1)).repr (ιMulti K (q+1) (v t)) s by rfl, repr_ιMulti_eq_det]
        simp [graphMatrix, b, Matrix.col]
      rw [hcol]
      apply Submodule.mem_map_of_mem
      apply (le_iSup (fun t => wedgePiece (Submodule.span K (range (v t))) q) t)
      rw [wedgePiece_eq_span_replacements]
      refine Submodule.subset_span ⟨(0,v t 0),?_⟩
      simp
    · have hcol : (graphMatrix v).col (t,Sum.inr (i,j)) =
          e (ιMulti K (q+1) (Function.update (v t) i (b (j.natAdd (q+1))))) := by
        rw [show (graphMatrix v).col (t,Sum.inr (i,j)) =
          (tangentMatrix b (v t)).col (i,j.natAdd (q+1)) by
            funext s
            exact congrFun (congrFun (frameMatrix_eq_tangentMatrix v) s) (t,i,j.natAdd (q+1))]
        exact tangentMatrix_col b (v t) _
      rw [hcol]
      apply Submodule.mem_map_of_mem
      apply (le_iSup (fun t => wedgePiece (Submodule.span K (range (v t))) q) t)
      rw [wedgePiece_eq_span_replacements]
      exact Submodule.subset_span ⟨(i,b (j.natAdd (q+1))),rfl⟩
  rw [Matrix.rank_eq_finrank_span_cols,rank_frameMatrix,← e.finrank_map_eq (tangentSpan v)]
  exact Submodule.finrank_mono hspan

/-- A fixed archived matrix is given by a finite function of row and column
indices. Its width is exactly `order * (degree * height + 1)`. -/
def Spec.matrix (s : Spec) := graphMatrix s.frame

/-- The numerical premise consists of a rank inequality over the archived prime. -/
def Spec.rankOK (s : Spec) [Fact s.prime.Prime] : Prop :=
  min s.key.ambient s.key.nominal ≤ (s.matrix.map (Int.castRingHom (ZMod s.prime))).rank

theorem Spec.sound (s : Spec) [Fact s.prime.Prime] (K : Type*) [Field K] [CharZero K]
    (hr : s.rankOK) : AchievesRoot K s.key := by
  have h := hr.trans (RankCertificate.rank_zmod_le_charZero (L := K) s.matrix s.prime)
  rw [Spec.matrix,graphMatrix_map] at h
  exact h.trans ((graphMatrix_rank_le_frameMatrix _).trans (rank_le_fullGenericRank _))

/-- Prime and prefix checks for one fixed registry entry. -/
structure CheckedSpec where
  spec : Spec
  prime : spec.prime.Prime
  prefix_valid : spec.frames.validPrefix spec.order = true
  finite : InFiniteBand spec.key

def CheckedSpec.rankOK (s : CheckedSpec) : Prop :=
  letI : Fact s.spec.prime.Prime := ⟨s.prime⟩
  s.spec.rankOK

theorem CheckedSpec.sound (s : CheckedSpec) (K : Type*) [Field K] [CharZero K]
    (hr : s.rankOK) : AchievesRoot K s.spec.key :=
  letI : Fact s.spec.prime.Prime := ⟨s.prime⟩
  s.spec.sound K hr


end
end BDD.GeneralDegree.ArchivedMatrices
