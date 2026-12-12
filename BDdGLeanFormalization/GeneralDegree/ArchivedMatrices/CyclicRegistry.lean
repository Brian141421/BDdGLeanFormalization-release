module

public import BDdGLeanFormalization.GeneralDegree.ArchivedMatrices.CyclicQuotient
public import BDdGLeanFormalization.GeneralDegree.ArchivedMatrices.Registry
import Mathlib.Tactic

namespace BDD.GeneralDegree.ArchivedMatrices

@[expose] public section

open BDD.NumericalReplay BDD.NestedPilot

def Spec.isCyclic (s : Spec) : Bool :=
  match s.frames with
  | .packed .. => true
  | _ => false

/-- Neither the externally decoded frames nor the generated table are trusted. -/
structure CyclicWitness where
  input : CyclicInput
  exterior : Exterior

def Spec.checkCyclic (s : Spec) (w : CyclicWitness) : Bool :=
  match s.frames with
  | .packed bits packed =>
    let u := w.input
    let e := w.exterior
    let k := s.predDegree+1
    let h := s.height
    let n := k+h
    let p := s.prime
    let d := k*h+1
    let orbit := u.n*u.seeds.size
    let r := s.order-orbit
    let powers := cyclicPowers n p u.zeta
    (u.k == k && u.n == n && u.p == p && u.headerOK && h > 0 && p < 2^32) &&
      (orbit ≤ s.order && r ≤ u.points.size && u.packedPrefixOK s.order bits packed) &&
      ((Array.range u.seeds.size).all fun j =>
        sameOrbit u.seeds[j]! u.orbits[j]! u.weights powers p) &&
      (checkParents e k && checkCyclicRows e n k (choose n k) u.weights) &&
      (let piece := cyclicChunk e p k h (u.seeds.map (cofactors e p)) (u.points.map (cofactors e p))
       let t := joinChunks (u.points.size*d) piece n
       decide (min (Nat.fast_choose n k) s.key.nominal ≤ t.rank + t.prefixRank p (r*d)))
  | _ => false

private theorem pointSizes (u : CyclicInput) (ok : u.headerOK = true)
    (i : Fin u.points.size) : (u.points[i.val]!).size = u.k := by
  cases u with
  | mk n k p g z w seeds points orbits =>
    simp only [CyclicInput.headerOK, Bool.and_eq_true, Array.all_append] at ok
    have h := Array.all_eq_true.mp ok.2.2.2 i.val i.isLt
    simpa only [getElem!_pos points i.val i.isLt] using
      beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1

theorem Spec.checkCyclic_sound (s : Spec) [Fact s.prime.Prime] (w : CyclicWitness)
    (accepted : s.checkCyclic w = true) : s.rankOK := by
  unfold checkCyclic at accepted
  split at accepted
  · rename_i bits packed encoding
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at accepted
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨degree, dimension⟩, prime⟩, header⟩, hh⟩, bound⟩,
      ⟨⟨complete, limit⟩, packedOK⟩⟩, orbits⟩, parents, rows⟩, rank⟩ := accepted
    obtain ⟨width,bounds,root,charts⟩ := cyclicHeader_params w.input header
    rw [dimension] at width bounds root
    rw [prime] at root
    rw [degree] at charts
    have ps := pointSizes w.input header
    rw [degree] at ps
    rw [← Array.all_toList, Array.toList_range, List.all_eq_true] at orbits
    have prim := cyclicRootOK_sound _ _ _ (by omega) root
    unfold rankOK
    rw [Matrix.rank_eq_finrank_span_cols, packedCyclic_span s w.input bits packed encoding
      degree dimension complete packedOK width bounds root charts
      (fun j => orbits j.val (List.mem_range.mpr j.isLt))]
    rw [← Nat.choose_eq_fast_choose] at rank
    apply rank.trans
    exact cyclicAssembly_rank_le rows (decodedCyclicWeights _ bounds) (fun _ => rfl)
      bound parents hh _ _ charts ps _ prim.pow_eq_one
      (fun i j eq => Fin.ext (prim.pow_inj i.isLt j.isLt eq)) _ limit
  · contradiction

def cyclicArchiveKeys : List ArchivedMatrixKey :=
  (List.finRange 200).filter (fun key => (archivedSpec key).spec.isCyclic)

theorem cyclicArchiveKeys_length : cyclicArchiveKeys.length = 59 := by decide +kernel

def checkCyclicArchive (w : ArchivedMatrixKey → CyclicWitness) : Bool :=
  cyclicArchiveKeys.all (fun key => (archivedSpec key).spec.checkCyclic (w key))

theorem checkCyclicArchive_sound {w : ArchivedMatrixKey → CyclicWitness}
    (accepted : checkCyclicArchive w = true) (key : ArchivedMatrixKey)
    (cyclic : (archivedSpec key).spec.isCyclic = true) : archivedRankOK key := by
  have mem : key ∈ cyclicArchiveKeys := by simp [cyclicArchiveKeys, cyclic]
  let : Fact (archivedSpec key).spec.prime.Prime := ⟨(archivedSpec key).prime⟩
  exact (archivedSpec key).spec.checkCyclic_sound (w key) (List.all_eq_true.mp accepted key mem)

end
end BDD.GeneralDegree.ArchivedMatrices
