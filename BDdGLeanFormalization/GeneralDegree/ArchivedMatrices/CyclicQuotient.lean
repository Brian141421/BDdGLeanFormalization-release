module

public import BDdGLeanFormalization.GeneralDegree.ArchivedMatrices.CyclicTangentSound
public import BDdGLeanFormalization.Rank.NumericalReplay.CyclicAssemblySound
import Mathlib.Tactic

namespace BDD.GeneralDegree.ArchivedMatrices

@[expose] public section

open BDD.NumericalReplay BDD.NestedPilot Set RankCertificate

variable {q h p : Nat} {e : Exterior}

private theorem projectChunk_column (table : Array (Array (Option Term))) (rows : Array Nat)
    (p k h : Nat) (block : PrimeState) (points : Array Graph)
    (j : Fin (points.size*(k*h+1))) :
    let d := k*h+1
    let frame := points[j.val/d]!
    (projectChunk table rows p k h block (points.map (cofactors e p))).column j.val =
      block.project block.keep (tangent table rows p k h (cofactors e p frame))[j.val%d]! := by
  intro d frame
  have hj : j.val/d < points.size := (Nat.div_lt_iff_lt_mul (by unfold d; omega)).mpr j.isLt
  have ha := Nat.mod_lt j.val (show 0 < d by unfold d; omega)
  simp only [QuotientChunk.column, projectChunk]
  split
  · rename_i hz
    have empty : block.keep = #[] := Array.eq_empty_of_size_eq_zero (beq_iff_eq.mp hz)
    simp [PrimeState.project, empty]
  · have ts (c) : (tangent table rows p k h c).size = d := by simp [tangent,d]
    simp [frame, getElem!_pos, ts, show j.val / (k*h+1) < points.size from hj,
      show j.val % (k*h+1) < d from ha, d]

variable [Fact p.Prime]

def signedGraphColumn (p q h : Nat) [Fact p.Prime] (hh : 0 < h) (frame : Graph)
    (col : Fin ((q+1)*h+1)) :=
  if col.val = 0 then graphColumnVector (cyclicFrame p q h frame) (.inl ())
  else (-1 : ZMod p)^(q+(col.val-1)/h) • graphColumnVector (cyclicFrame p q h frame)
    (.inr (⟨(col.val-1)/h, (Nat.div_lt_iff_lt_mul hh).mpr (by
      have : 0 < (q+1)*h := Nat.mul_pos (by omega) hh
      omega)⟩, ⟨(col.val-1)%h, Nat.mod_lt _ hh⟩))

def pointColumn (p q h : Nat) [Fact p.Prime] (hh : 0 < h) (points : Array Graph)
    (j : Fin (points.size*((q+1)*h+1))) :=
  signedGraphColumn p q h hh points[j.val/((q+1)*h+1)]!
    ⟨j.val%((q+1)*h+1), Nat.mod_lt _ (by omega)⟩

theorem projected_column {rows : Array Nat}
    {label : Fin rows.size → powersetCard (Fin (q+1+h)) (q+1)}
    (bound : p < 2^32) (ok : checkParents e (q+1) = true)
    (layout : BlockRows e q h rows label) (hh : 0 < h)
    (seeds points : Array Graph)
    (sizes : ∀ i : Fin seeds.size, (seeds[i.val]!).size = q+1)
    (ps : ∀ i : Fin points.size, (points[i.val]!).size = q+1)
    (j : Fin (points.size*((q+1)*h+1))) :
    let table := axisTable e rows (q+1) h
    let block := seedBlock table rows p (q+1) h (seeds.map (cofactors e p))
    let x := (projectChunk table rows p (q+1) h block (points.map (cofactors e p))).column j.val
    ∀ dim : block.size = rows.size,
    Canonical p block.keep.size x ∧ decodePrime p block.keep.size x =
      block.quotientMap p rows.size dim (fun b => pointColumn p q h hh points j (label b)) := by
  intro table block x dim
  let d := (q+1)*h+1
  let i : Fin points.size := ⟨j.val/d, (Nat.div_lt_iff_lt_mul (by unfold d; omega)).mpr j.isLt⟩
  let a : Fin d := ⟨j.val%d, Nat.mod_lt _ (by unfold d; omega)⟩
  have tan := tangent_sound bound ok layout _ (ps i) hh a.val a.isLt
  have sound := seedBlock_sound bound ok layout hh seeds sizes
  have result := PrimeState.project_decode sound _ tan.1
  have eq : decodePrime p rows.size (blockTangent e rows p q h points[i.val]!)[a.val]! =
      fun b => pointColumn p q h hh points j (label b) := by
    funext b
    rw [tan.2 b]
    unfold pointColumn signedGraphColumn
    dsimp only [a,d,i]
    split <;> rfl
  rw [eq] at result
  unfold x
  rw [projectChunk_column table rows p (q+1) h block points j]
  exact result

/-- Shared by every character, so projections cannot silently use different
ordinary points or different column signs. -/
theorem pointColumn_mem (hh : 0 < h) (points : Array Graph) (r : Nat)
    (j : Fin (points.size*((q+1)*h+1))) (hj : j.val < r*((q+1)*h+1)) :
    pointColumn p q h hh points j ∈ Submodule.span (ZMod p)
      (range (fun a : Fin r × GraphColumn q h =>
        graphColumnVector (cyclicFrame p q h points[a.1.val]!) a.2)) := by
  let i : Fin r := ⟨j.val/((q+1)*h+1), (Nat.div_lt_iff_lt_mul (by omega)).mpr hj⟩
  unfold pointColumn signedGraphColumn
  split
  · exact Submodule.subset_span ⟨(i,.inl ()), rfl⟩
  · apply Submodule.smul_mem
    exact Submodule.subset_span ⟨(i,.inr (_, _)), rfl⟩

/-- The actual accumulated pivot count and the elimination rank of any
ordinary prefix give a lower bound for the full orbit plus ordinary span. -/
theorem cyclicAssembly_rank_le {weights : Array Nat}
    (checked : checkCyclicRows e (q+1+h) (q+1) (choose (q+1+h) (q+1)) weights = true)
    (w : Fin (q+1+h) → Fin (q+1+h))
    (hw : ∀ a, weights[a.val]! = (w a).val)
    (bound : p < 2^32) (ok : checkParents e (q+1) = true)
    (hh : 0 < h) (seeds points : Array Graph)
    (sizes : ∀ i : Fin seeds.size, (seeds[i.val]!).size = q+1)
    (ps : ∀ i : Fin points.size, (points[i.val]!).size = q+1)
    (ζ : ZMod p) (period : ζ^(q+1+h) = 1)
    (distinct : Function.Injective (fun c : Fin (q+1+h) => ζ^c.val))
    (r : Nat) (hr : r ≤ points.size) :
    let d := (q+1)*h+1
    let piece := cyclicChunk e p (q+1) h (seeds.map (cofactors e p)) (points.map (cofactors e p))
    let t := joinChunks (points.size*d) piece (q+1+h)
    let χ := graphCharacter (q := q) w (by omega)
    let v := fun a : Fin seeds.size × GraphColumn q h =>
      graphColumnVector (cyclicFrame p q h seeds[a.1.val]!) a.2
    let T := Submodule.span (ZMod p) (range (fun a : Fin r × GraphColumn q h =>
      graphColumnVector (cyclicFrame p q h points[a.1.val]!) a.2))
    t.rank + t.prefixRank p (r*d) ≤ Module.finrank (ZMod p)
      (cyclicOrbitSpan χ ζ v ⊔ T : Submodule (ZMod p) _) := by
  intro d piece t χ v T
  let rs := fun i : Fin (q+1+h) => characterRows e (q+1) i.val
  let block := fun i => seedBlock (axisTable e (rs i) (q+1) h) (rs i) p (q+1) h
    (seeds.map (cofactors e p))
  choose idx dim spec using fun i => characterBlock_sound checked w hw i bound ok hh seeds sizes
  let Q := fun i => ((block i).quotientMap p (rs i).size (dim i)).comp
    (LinearEquiv.funCongrLeft (ZMod p) (ZMod p) (idx i)).toLinearMap
  let A := assembleBlocks χ Q
  have rest : t.prefixRank p (r*d) ≤ Module.finrank (ZMod p) (T.map A) := by
    refine joinChunks_rank_le piece (fun j => A (pointColumn p q h hh points j))
      (T.map A) bound (Nat.mul_le_mul_right d hr) ?_ ?_
    · intro j hj
      exact ⟨_, pointColumn_mem hh points r j hj, rfl⟩
    · intro i
      refine ⟨LinearMap.proj i, fun j => ?_⟩
      exact projected_column bound ok (spec i).1 hh seeds points sizes ps j (dim i)
  unfold t
  rw [joinChunks_rank]
  exact rank_add_cyclicOrbit χ (by omega) ζ period distinct v T Q
    (fun i => (spec i).2.1) (fun i => (piece i.val).rank)
    (fun i => (spec i).2.2.le) _ rest

end
end BDD.GeneralDegree.ArchivedMatrices
