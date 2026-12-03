module

public import BDdGLeanFormalization.GeneralDegree.ArchivedMatrices.RegistryData
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.SeededOrdinaryPlans
import Mathlib.Tactic

/-! # The 200 fixed matrix-rank premises from the historical archive -/

namespace BDD.GeneralDegree.ArchivedMatrices

@[expose] public section

/-- Positions in the fixed registry, in the order of the supplied matrix manifest. -/
abbrev ArchivedMatrixKey := Fin 200

theorem entries_size : entries.size = 200 := by rfl

def archivedSpec (i : ArchivedMatrixKey) : CheckedSpec :=
  entries[i.val]'(entries_size.symm ▸ i.isLt)

def archivedRootKey (i : ArchivedMatrixKey) : RootKey := (archivedSpec i).spec.key

def archivedRankOK (i : ArchivedMatrixKey) : Prop := (archivedSpec i).rankOK

/-- All 200 individual inequalities, over their respective prime fields. -/
def ArchivedRanksOK : Prop := ∀ i : ArchivedMatrixKey, archivedRankOK i

theorem archivedRoot_sound (K : Type*) [Field K] [CharZero K]
    (i : ArchivedMatrixKey) (hi : archivedRankOK i) : AchievesRoot K (archivedRootKey i) :=
  (archivedSpec i).sound K hi

theorem archivedRoot_rank (K : Type*) [Field K] [CharZero K]
    (i : ArchivedMatrixKey) (hi : archivedRankOK i) :
    fullGenericRank K ((archivedRootKey i).degree-1)
        ((archivedRootKey i).degree+(archivedRootKey i).height) (archivedRootKey i).order =
      min (archivedRootKey i).ambient (archivedRootKey i).nominal := by
  let s := (archivedSpec i).spec
  change fullGenericRank K s.predDegree (s.predDegree+1+s.height) s.order = _
  apply le_antisymm _ (archivedRoot_sound K i hi)
  have hn : s.predDegree + 1 ≤ s.predDegree + 1 + s.height := by omega
  simpa only [s, archivedRootKey, Spec.key, RootKey.ambient, RootKey.nominal, capacity,
    tangentSize, Nat.add_sub_cancel_left, Nat.add_sub_cancel, min_comm] using rank_profile_upper (K := K) hn s.order

def archivedRootKeys : List RootKey := (List.finRange 200).map archivedRootKey

theorem mem_archivedRootKeys {key : RootKey} :
    key ∈ archivedRootKeys ↔ ∃ i, archivedRootKey i = key := by
  simp [archivedRootKeys]

theorem archivedRootKeys_in_finite {key : RootKey} (hk : key ∈ archivedRootKeys) :
    key ∈ finiteKeys := by
  obtain ⟨i,rfl⟩ := mem_archivedRootKeys.mp hk
  exact (mem_finiteKeys _).mpr (archivedSpec i).finite

def archivedRankChunk (K : Type*) [Field K] [CharZero K] (hr : ArchivedRanksOK) :
    RankChunk (AchievesRoot K) where
  keys := archivedRootKeys
  sound := fun _ h => by
    obtain ⟨i,rfl⟩ := mem_archivedRootKeys.mp h
    exact archivedRoot_sound K i (hr i)

def provedDirectRankChunk (K : Type*) [Field K] [CharZero K] : RankChunk (AchievesRoot K) :=
  ⟨provedDirectKeys,fun _ => provedDirectKeys_sound K⟩

end
end BDD.GeneralDegree.ArchivedMatrices
