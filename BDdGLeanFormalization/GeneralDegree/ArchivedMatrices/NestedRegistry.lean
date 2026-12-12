module

public import BDdGLeanFormalization.GeneralDegree.ArchivedMatrices.NestedDescent
public import BDdGLeanFormalization.GeneralDegree.ArchivedMatrices.CyclicRegistry
public import BDdGLeanFormalization.GeneralDegree.ArchivedMatrices.BinaryDirectRegistry

namespace BDD.GeneralDegree.ArchivedMatrices

@[expose] public section

open BDD.NumericalReplay BDD.NestedPilot SignDescent

/-- Only the exterior table is supplied. The frames, subgroup sizes and
integer weights are read from the registry itself. -/
structure NestedWitness where
  bits : Nat
  exterior : Exterior

def Spec.checkNested (s : Spec) (w : NestedWitness) : Bool :=
  match s.frames with
  | .nested weights seeds =>
    let k := s.predDegree+1
    let n := k+s.height
    s.prime == 3 && 0 < s.height &&
      checkParents w.exterior k &&
      checkSignRows w.exterior n k w.bits weights &&
      decide (min (Nat.fast_choose n k) s.key.nominal ≤
        nestedRank w.exterior k s.height w.bits (seedData seeds) s.order)
  | _ => false

theorem Spec.checkNested_sound (s : Spec) [Fact s.prime.Prime] (w : NestedWitness)
    (accepted : s.checkNested w = true) : s.rankOK := by
  unfold checkNested at accepted
  split at accepted
  · rename_i weights seeds enc
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at accepted
    obtain ⟨⟨⟨⟨prime, hh⟩, parents⟩, rows⟩, rank⟩ := accepted
    rw [← Nat.choose_eq_fast_choose] at rank
    unfold rankOK
    rw [nested_matrix_rank s weights seeds enc]
    rcases s with ⟨q,h,r,p,frames⟩
    change p = 3 at prime
    subst p
    exact rank.trans (nestedRank_le rows parents hh seeds r)
  · contradiction

def nestedArchiveKeys : List ArchivedMatrixKey :=
  (List.finRange 200).filter (fun key =>
    !(archivedSpec key).spec.isDirect && !(archivedSpec key).spec.isCyclic)

theorem nestedArchiveKeys_length : nestedArchiveKeys.length = 121 := by decide +kernel

def checkNestedArchive (w : ArchivedMatrixKey → NestedWitness) : Bool :=
  nestedArchiveKeys.all (fun key => (archivedSpec key).spec.checkNested (w key))

theorem checkNestedArchive_sound {w : ArchivedMatrixKey → NestedWitness}
    (accepted : checkNestedArchive w = true) (key : ArchivedMatrixKey)
    (direct : (archivedSpec key).spec.isDirect = false)
    (cyclic : (archivedSpec key).spec.isCyclic = false) : archivedRankOK key := by
  have mem : key ∈ nestedArchiveKeys := by simp [nestedArchiveKeys, direct, cyclic]
  let : Fact (archivedSpec key).spec.prime.Prime := ⟨(archivedSpec key).prime⟩
  exact (archivedSpec key).spec.checkNested_sound (w key) (List.all_eq_true.mp accepted key mem)

end
end BDD.GeneralDegree.ArchivedMatrices
