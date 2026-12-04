module

public import BDdGLeanFormalization.GeneralDegree.ArchivedMatrices.BinaryDirectSound
public import BDdGLeanFormalization.GeneralDegree.ArchivedMatrices.Registry

/-! # Accepted direct binary jobs supply their exact archived rank assertions -/

namespace BDD.GeneralDegree.ArchivedMatrices

@[expose] public section

open BDD.NumericalReplay RankCertificate

/-- Identify the direct jobs by the encoding in the literal registry. -/
def Spec.isDirect (s : Spec) : Bool :=
  match s.frames with
  | .binary _ => true
  | _ => false

/-- The rank check can run on a registry entry without loading any external data. -/
def Spec.checkDirect (s : Spec) : Bool :=
  match s.frames with
  | .binary points =>
    let k := s.predDegree + 1
    let n := k + s.height
    let rows := masks n k
    s.prime == 2 && checkBinaryRows rows n k s.key.ambient &&
      decide (min s.key.ambient s.key.nominal ≤ directRank rows k n s.order points)
  | _ => false

private theorem binarySpec_matrix_map (q h r : Nat) (points : Array NumericalReplay.Frame) :
    (Spec.matrix ⟨q,h,r,2,.binary points⟩).map (Int.castRingHom (ZMod 2)) =
      graphMatrix (binaryFrames q h r points) := by
  rw [Spec.matrix, graphMatrix_map]
  congr 1
  funext t i a
  change ((if (points[t.val]!)[i.val]!.testBit a.val then (1 : ℤ) else 0 : ℤ) : ZMod 2) =
    bitValue ((points[t.val]!)[i.val]!.testBit a.val)
  cases ((points[t.val]!)[i.val]!.testBit a.val) <;> simp [bitValue]

theorem CheckedSpec.checkDirect_sound (entry : CheckedSpec)
    (accepted : entry.spec.checkDirect = true) : entry.rankOK := by
  rcases entry with ⟨⟨q,h,r,p,frames⟩,hp,prefixOK,finite⟩
  cases frames with
  | packed => simp [Spec.checkDirect] at accepted
  | nested => simp [Spec.checkDirect] at accepted
  | binary points =>
    simp only [Spec.checkDirect, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at accepted
    obtain ⟨⟨rfl, rows⟩, rank⟩ := accepted
    change min (Spec.key ⟨q,h,r,2,.binary points⟩).ambient
      (Spec.key ⟨q,h,r,2,.binary points⟩).nominal ≤
      ((Spec.matrix ⟨q,h,r,2,.binary points⟩).map (Int.castRingHom (ZMod 2))).rank
    rw [binarySpec_matrix_map]
    exact rank.trans (directRank_sound _ _ _ _ _ rows)

/-- Exactly the binary-encoded assertions in the published registry. -/
def directArchiveKeys : List ArchivedMatrixKey :=
  (List.finRange 200).filter (fun key => (archivedSpec key).spec.isDirect)

theorem directArchiveKeys_length : directArchiveKeys.length = 20 := by decide +kernel

/-- The rank checker for the 20 direct jobs uses the same rank kernel as the JSON runner. -/
def checkDirectArchive : Bool :=
  directArchiveKeys.all (fun key => (archivedSpec key).spec.checkDirect)

theorem checkDirectArchive_sound (accepted : checkDirectArchive = true)
    (key : ArchivedMatrixKey) (isDirect : (archivedSpec key).spec.isDirect = true) :
    archivedRankOK key := by
  have mem : key ∈ directArchiveKeys := by simp [directArchiveKeys, isDirect]
  exact (archivedSpec key).checkDirect_sound (List.all_eq_true.mp accepted key mem)

/-- The order-14 graph matrix of Gr(5,11) is the archived 462 by 434 pilot. -/
theorem gr5_11_order14_rank_of_checked_direct (accepted : checkDirectArchive = true) :
    archivedRankOK (59 : ArchivedMatrixKey) :=
  checkDirectArchive_sound accepted _ (by decide +kernel)

end
end BDD.GeneralDegree.ArchivedMatrices
