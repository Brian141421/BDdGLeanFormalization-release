module

public import BDdGLeanFormalization.GeneralDegree.ArchivedMatrices.BinaryDirectSound
public import BDdGLeanFormalization.Computations
public import BDdGLeanFormalization.Rank.NumericalReplay.OrdinaryReplay

/-! # Verified numerical checks for the 59 archived ordinary cubic inequalities -/

namespace BDD.GeneralDegree.ArchivedMatrices

@[expose] public section

open BDD.NumericalReplay BDD.Computations RankCertificate Set
open Trivector.Archived

/-- All replacement columns of a binary cubic frame, with an arbitrary row restriction. -/
theorem binaryCubicRun_rank_le {I : Type*} [Fintype I] (rows : Array Nat)
    (n r : Nat) (points : Array NumericalReplay.Frame) (target : Nat)
    (select : I → powersetCard (Fin n) 3)
    (label : Fin rows.size → I)
    (distinct : Function.Injective (fun i : Fin rows.size => rows[i.val]!))
    (mask : ∀ j, rows[j.val]! = exteriorMask (fun a =>
      (powersetCard.ofFinEmbEquiv.symm (select (label j)) a).val)) :
    (binaryGraphRun rows 3 n r points false target).rank ≤
      ((Trivector.frameMatrix (fun (t : Fin r) i (a : Fin n) =>
        bitValue ((points[t.val]!)[i.val]!.testBit a.val))).submatrix select id).rank := by
  let A := (Trivector.frameMatrix (fun (t : Fin r) i (a : Fin n) =>
        bitValue ((points[t.val]!)[i.val]!.testBit a.val))).submatrix select id
  let axes (j : Fin rows.size) (a : Fin 3) :=
    (powersetCard.ofFinEmbEquiv.symm (select (label j)) a).val
  have inj (j : Fin rows.size) : Function.Injective (axes j) := fun _ _ e =>
    (powersetCard.ofFinEmbEquiv.symm (select (label j))).injective (Fin.ext e)
  refine (binaryGraphRun_rank_le rows 2 n r points false target (A.submatrix label id)
    distinct axes inj mask (by simp) ?_).trans (Matrix.rank_submatrix_le A _ _)
  intro t replaced axis _ high
  let a : Fin n := ⟨axis, high⟩
  refine ⟨(t,replaced,a), ?_⟩
  intro j
  change (Trivector.frameMatrix (fun (t : Fin r) i (a : Fin n) =>
    bitValue ((points[t.val]!)[i.val]!.testBit a.val))) (select (label j)) (t,replaced,a) = _
  unfold Trivector.frameMatrix
  simp only [Matrix.of_apply]
  apply congrArg Matrix.det
  funext i z
  by_cases eq : i = replaced
  · have e : (axis = axes j z) ↔ powersetCard.ofFinEmbEquiv.symm (select (label j)) z = a :=
      ⟨fun h => Fin.ext h.symm, fun h => (congrArg Fin.val h).symm⟩
    simp [eq, bitValue, e]
  · simp [eq, axes]

theorem checkOrdinaryRank_sound (n r target : Nat)
    (accepted : checkOrdinaryRank n r (n.choose 3) target = true) :
    target ≤ (ordinaryMatrix n r).rank := by
  simp only [checkOrdinaryRank, Bool.and_eq_true, decide_eq_true_eq] at accepted
  obtain ⟨distinct, label, mask⟩ := checkBinaryRows_layout _ n 3 accepted.1
  have rank := binaryCubicRun_rank_le _ n r (Trivector.ArchivedCubicData.ordinary[n-14]!) target
    id label distinct mask
  rw [ordinaryMatrix, Trivector.frameMatrix_map]
  have frame : (fun (p : Fin r) i j => Int.castRingHom (ZMod 2)
        (Trivector.archivedBitFrame (Trivector.ArchivedCubicData.ordinary[n-14]!)
          (Fin.val : Fin r → Nat) p i j)) =
      (fun p i (j : Fin n) => bitValue
        (((Trivector.ArchivedCubicData.ordinary[n-14]!)[p.val]!)[i.val]!.testBit j.val)) := by
    funext p i j
    simp only [Trivector.archivedBitFrame]
    split <;> simp [bitValue, *]
  rw [frame]
  exact accepted.2.trans (rank.trans (Matrix.rank_submatrix_le _ _ _))

/-- Select the original inequalities that use the ordinary cubic recipe. -/
def CubicKey.isOrdinary : CubicKey → Bool
  | .ordinaryLower _ | .ordinaryUpper _ => true
  | _ => false

private theorem rowCount_on_band (n : Nat) (lo : 14 ≤ n) (hi : n ≤ 43) :
    ordinaryRowCount n = n.choose 3 := by
  have all : (List.range' 14 30).all (fun n => decide (ordinaryRowCount n = n.choose 3)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all n (by simp; omega))

theorem ordinaryArchive_count : (List.range 30).length + (List.range 29).length = 59 := by simp

theorem checkOrdinaryArchive_sound (accepted : checkOrdinaryArchive = true)
    (key : CubicKey) (ordinary : CubicKey.isOrdinary key = true) : cubicRankOK key := by
  obtain ⟨lower, upper⟩ := Bool.and_eq_true_iff.mp accepted
  cases key with
  | ordinaryLower i =>
    have ok := List.all_eq_true.mp lower i.val (List.mem_range.mpr i.isLt)
    dsimp only [checkOrdinaryLower] at ok
    rw [rowCount_on_band (i.val+14) (by omega) (by have := i.isLt; omega)] at ok
    exact checkOrdinaryRank_sound _ _ _ ok
  | ordinaryUpper i =>
    have ok := List.all_eq_true.mp upper i.val (List.mem_range.mpr i.isLt)
    dsimp only [checkOrdinaryUpper] at ok
    have low : 14 ≤ upperAmbient i := by unfold upperAmbient; omega
    have high : upperAmbient i ≤ 43 := by unfold upperAmbient; have := i.isLt; split <;> omega
    have eq := rowCount_on_band (upperAmbient i) low high
    unfold upperAmbient at eq
    rw [eq] at ok
    exact checkOrdinaryRank_sound _ _ _ ok
  | _ => simp [CubicKey.isOrdinary] at ordinary

end
end BDD.GeneralDegree.ArchivedMatrices
