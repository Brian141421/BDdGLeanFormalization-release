module

public import BDdGLeanFormalization.GeneralDegree.ArchivedMatrices.BinaryConeSound
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.PacketData.SeedColumns
public import BDdGLeanFormalization.Rank.NumericalReplay.SeedReplay

import Mathlib.Combinatorics.Colex

namespace BDD.GeneralDegree.ArchivedMatrices

@[expose] public section

open BDD.NumericalReplay RankCertificate Set
open CubicAlternative.PacketData

private abbrev seedMatrix (s : SeedLiteral) :=
  (seedMatrixInt s).map (Int.castRingHom (ZMod 2))

private theorem seedMatrix_adapted (s : SeedLiteral) (t : SeedRow s) (c : AdaptedColumn s) :
    seedMatrix s t c.full =
      (Matrix.of fun i j => (adaptedFrame s c i (rowCoords t j).val : ZMod 2)).det := by
  change (seedEntry s t c.full : ZMod 2) = _
  rw [adaptedEntry, Matrix.det_fin_three]
  simp [detEntry, rowCoords]
  ring

private theorem cast_bitVec (v : Array Nat) (i j : Nat) :
    (bitVec v i j : ZMod 2) = bitValue (v[i]!.testBit j) := by
  cases h : v[i]!.testBit j <;> simp [bitVec, bitValue, h]

private theorem cast_axisVec (axis j : Nat) :
    (axisVec axis j : ZMod 2) = bitValue (decide (axis = j)) := by
  by_cases h : axis = j <;> simp [axisVec, bitValue, h]

private theorem cofactor_entry (s : SeedLiteral) (i : Fin s.b) (omitted : Fin 4)
    (l : Fin 3) (axis : Nat) :
    (adaptedFrame s (.inr (.inr (i,omitted))) l axis : ZMod 2) =
      bitValue ((s.cofactors[i.val]!)[(omitted.succAbove l).val]!.testBit axis) := by
  fin_cases omitted <;> fin_cases l <;> exact cast_bitVec _ _ _

private def seedRowMask {s : SeedLiteral} (t : SeedRow s) : Nat :=
  exteriorMask (fun i => (rowCoords t i).val)

private theorem seedRowMask_injective (s : SeedLiteral) :
    Function.Injective (seedRowMask (s := s)) := by
  intro t z h
  apply (rowEquiv s).injective
  change rowSupport t = rowSupport z
  apply Subtype.ext
  ext i
  have membership (u : SeedRow s) :
      i ∈ (rowSupport u).val ↔ i.val ∈ (seedRowMask u).bitIndices.toFinset := by
    rw [seedRowMask, exteriorMask_bitIndices]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    change i ∈ rowSupport u ↔ _
    rw [← powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem]
    simp [rowSupport_coords, Fin.ext_iff, eq_comm]
  rw [membership t, membership z, h]

private theorem seedExtraMask_eq {s : SeedLiteral} (t : SeedRow s) :
    seedExtraMask (t.val.1.val,t.val.2.1.val,t.val.2.2.val) = seedRowMask t := by
  apply Finset.equivBitIndices.injective
  change (seedExtraMask _).bitIndices.toFinset = (seedRowMask t).bitIndices.toFinset
  rw [seedRowMask, exteriorMask_bitIndices]
  ext i
  simp only [List.mem_toFinset, Nat.mem_bitIndices, seedExtraMask, Nat.shiftLeft_eq, Nat.one_mul,
    Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq,
    Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ((h | h) | h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  · rintro ⟨a,rfl⟩
    fin_cases a <;> simp [rowCoords]

private theorem seedExtra_column (s : SeedLiteral) (rows : Array Nat)
    (label : Fin rows.size → SeedRow s)
    (mask : ∀ j, rows[j.val]! = seedRowMask (label j))
    (distinct : Function.Injective (fun i : Fin rows.size => rows[i.val]!))
    (u : BinaryState) (hs : BinaryInSpan rows ((seedMatrix s).submatrix label id) u)
    (e : Fin s.extras.size) (valid : validSeedExtra s.n s.extras[e] = true) :
    decodeBinary rows.size (u.packColumn #[seedExtraMask s.extras[e]] none) =
      ((seedMatrix s).submatrix label id).col (.inr (.inr (.inr e))) := by
  let t := s.extras[e]
  have hvalid : t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < s.n := of_decide_eq_true valid
  obtain ⟨le₁, le₂, hi⟩ := hvalid
  let z : SeedRow s := ⟨(⟨t.1, by omega⟩, ⟨t.2.1, by omega⟩, ⟨t.2.2, hi⟩), le₁, le₂⟩
  have code : seedExtraMask t = seedRowMask z := seedExtraMask_eq z
  funext j
  change bitValue ((u.packColumn #[seedExtraMask t] none).testBit j.val) =
    (seedEntry s (label j) (.inr (.inr (.inr e))) : ZMod 2)
  calc
    _ = bitValue (decide (z = label j)) := congrArg bitValue ?_
    _ = _ := ?_
  · apply Bool.eq_iff_iff.mpr
    rw [u.packColumn_entry rows _ hs.2 hs.1.size_eq distinct, mask j, decide_eq_true_eq]
    simp [(show seedExtraMask t = seedRowMask z from code), (seedRowMask_injective s).eq_iff]
  · have eq : t = ((label j).val.1.val,(label j).val.2.1.val,(label j).val.2.2.val) ↔ z = label j := by
      constructor
      · intro h
        exact Subtype.ext (Prod.ext (Fin.ext (congrArg Prod.fst h))
          (Prod.ext (Fin.ext (congrArg (fun w => w.2.1) h)) (Fin.ext (congrArg (fun w => w.2.2) h))))
      · intro h
        exact congrArg (fun (v : SeedRow s) => (v.val.1.val,v.val.2.1.val,v.val.2.2.val)) h
    simp only [seedEntry, getElem!_pos s.extras e.val e.isLt]
    rw [show s.extras[e.val] = t from rfl]
    by_cases h : z = label j <;> simp [bitValue, eq, h]

set_option maxHeartbeats 180000 in
private theorem seedRun_rank_le (s : SeedLiteral) (rows : Array Nat)
    (checked : checkBinaryRows rows s.n 3 rows.size = true)
    (extraValid : s.extras.all (validSeedExtra s.n) = true) :
    (seedRun rows s).rank ≤ (seedMatrix s).rank := by
  obtain ⟨distinct, exterior, mask⟩ := checkBinaryRows_embedding rows _ _ _ checked
  let label (j : Fin rows.size) := (rowEquiv s).symm (exterior j)
  let A := (seedMatrix s).submatrix label id
  let axes (j : Fin rows.size) (r : Fin 3) := (rowCoords (label j) r).val
  have axes_eq (j : Fin rows.size) :
      (exterior j |> powersetCard.ofFinEmbEquiv.symm : Fin 3 → Fin s.n) = rowCoords (label j) := by
    rw [← rowSupport_coords (label j)]
    exact congrArg (fun x : powersetCard (Fin s.n) 3 => ⇑(powersetCard.ofFinEmbEquiv.symm x))
      ((rowEquiv s).apply_symm_apply (exterior j)).symm
  have injective (j : Fin rows.size) : Function.Injective (axes j) := fun _ _ h =>
    (rowCoords_strict (label j)).injective (Fin.ext h)
  have codes (j : Fin rows.size) : rows[j.val]! = exteriorMask (axes j) := by
    have eq (a : Fin 3) := congrFun (axes_eq j) a
    simp only [axes, ← eq]
    exact mask j
  have start : BinaryInSpan rows A (BinaryState.empty rows) := ⟨BinaryState.empty_soundAt rows _, rfl⟩
  let afterExtras := s.extras.foldl (fun u t => u.push s.target #[seedExtraMask t])
    (BinaryState.empty rows)
  have extras : BinaryInSpan rows A afterExtras := by
    apply Array.foldl_induction (fun _ u => BinaryInSpan rows A u) start
    intro e u hu
    apply push_inSpan hu
    intro _
    exact ⟨.inr (.inr (.inr e)), seedExtra_column s rows label codes distinct u hu e
      (Array.all_eq_true.mp extraValid e.val e.isLt)⟩
  let afterCones := (Array.range s.c).foldl (fun u i =>
    u.cubicSeed s.target s.n "A" (seedFrameWords 2 s.cones i)) afterExtras
  have cones : BinaryInSpan rows A afterCones := by
    apply Array.foldl_induction (fun _ u => BinaryInSpan rows A u) extras
    intro t u hu
    let i : Fin s.c := ⟨(Array.range s.c)[t], by simpa using t.isLt⟩
    let v (k : Fin 2) := (s.cones[i.val]!)[k.val]!
    change BinaryInSpan rows A (u.cubicSeed s.target s.n "A" (Array.ofFn v))
    simp only [BinaryState.cubicSeed, BinaryState.cone, Array.size_ofFn, Bool.false_eq_true, ite_false]
    apply coneAxes_inSpan hu
    intro st hst axis low high
    let e : Fin (s.n-2) := ⟨axis-2, by omega⟩
    have ax : e.val+2 = axis := by dsimp [e]; omega
    let c : AdaptedColumn s := .inr (.inl (i,e))
    refine ⟨c.full, ?_⟩
    funext j
    change bitValue ((st.packColumn (binaryWedge (Array.ofFn v)) (some axis)).testBit j.val) =
      seedMatrix s (label j) c.full
    rw [pack_axis_det _ _ hst.2 hst.1.size_eq distinct j v axis (axes j) (injective j) (codes j),
      seedMatrix_adapted]
    congr 1
    ext k a
    rw [Matrix.of_apply, Matrix.of_apply, bitValue_append_axis]
    fin_cases k
    · exact (cast_bitVec _ 0 _).symm
    · exact (cast_bitVec _ 1 _).symm
    · have eq : decide (axes j a = axis) = decide (axis = axes j a) := by
        apply Bool.eq_iff_iff.mpr
        simpa only [decide_eq_true_eq] using (eq_comm : axes j a = axis ↔ axis = axes j a)
      change bitValue (decide (axes j a = axis)) = (axisVec (e.val+2) (axes j a) : ZMod 2)
      rw [eq, ax, cast_axisVec]
  let afterCofactors := (Array.range s.b).foldl (fun u i =>
    u.cubicSeed s.target s.n "B" (seedFrameWords 4 s.cofactors i)) afterCones
  have cofactors : BinaryInSpan rows A afterCofactors := by
    apply Array.foldl_induction (fun _ u => BinaryInSpan rows A u) cones
    intro t u hu
    let i : Fin s.b := ⟨(Array.range s.b)[t], by simpa using t.isLt⟩
    let v (k : Fin 4) := (s.cofactors[i.val]!)[k.val]!
    change BinaryInSpan rows A ((Array.range 4).foldl (fun st k =>
      st.push s.target (if st.rank < s.target then binaryWedge (without (Array.ofFn v) k) else #[])) u)
    apply Array.foldl_induction (fun _ st => BinaryInSpan rows A st) hu
    intro k st hst
    let omitted : Fin 4 := ⟨(Array.range 4)[k], by simpa using k.isLt⟩
    apply push_inSpan hst
    intro active
    let c : AdaptedColumn s := .inr (.inr (i,omitted))
    refine ⟨c.full, ?_⟩
    funext j
    change bitValue ((st.packColumn (if st.rank < s.target then
      binaryWedge (without (Array.ofFn v) omitted.val) else #[]) none).testBit j.val) =
      seedMatrix s (label j) c.full
    rw [ite_eq_left active, without_ofFn, pack_radial_det _ _ hst.2 hst.1.size_eq distinct j _
      (axes j) (injective j) (codes j), seedMatrix_adapted]
    congr 1
    ext l a
    exact (cofactor_entry s i omitted l (axes j a)).symm
  have result : BinaryInSpan rows A (seedRun rows s) := by
    unfold seedRun
    apply Array.foldl_induction (fun _ u => BinaryInSpan rows A u) cofactors
    intro t u hu
    let i : Fin s.a := ⟨(Array.range s.a)[t], by simpa using t.isLt⟩
    let v (k : Fin 3) := (s.tangents[i.val]!)[k.val]!
    change BinaryInSpan rows A (u.graph s.target s.n (Array.ofFn v) true)
    apply graph_inSpan hu s.target s.n 2 v true distinct axes injective codes
    · intro _
      let c : AdaptedColumn s := .inl (i,.inl ())
      refine ⟨c.full, fun j => ?_⟩
      change seedMatrix s (label j) c.full = _
      rw [seedMatrix_adapted]
      congr 1
      ext k a
      fin_cases k <;> exact cast_bitVec _ _ _
    · intro omitted axis low high
      have low' : 3 ≤ axis := low
      let e : Fin (s.n-3) := ⟨axis-3, by omega⟩
      have ax : e.val+3 = axis := by dsimp [e]; omega
      let c : AdaptedColumn s := .inl (i,.inr (Fin.rev omitted,e))
      refine ⟨c.full, fun j => ?_⟩
      change seedMatrix s (label j) c.full = _
      rw [seedMatrix_adapted]
      let M : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
        fun k a => bitValue ((v k).testBit (axes j a))
      rw [← det_replace_binary M (fun a => bitValue (decide (axis = axes j a))) omitted]
      congr 1
      ext k a
      fin_cases omitted <;> fin_cases k <;>
        (first
          | exact cast_bitVec _ _ _
          | change (axisVec (e.val+3) (axes j a) : ZMod 2) =
              bitValue (decide (axis = axes j a))
            rw [ax, cast_axisVec])
  exact (by
    rw [Matrix.rank_eq_finrank_span_cols]
    exact result.1.rank_le : _ ≤ A.rank).trans (Matrix.rank_submatrix_le _ _ _)

/-- The packed rank check is sound for the literal matrix of any cubic seed. -/
theorem seedCheck_sound (s : SeedLiteral) (checked : seedCheck s = true) :
    s.target ≤ ((seedMatrixInt s).map (Int.castRingHom (ZMod 2))).rank := by
  simp only [seedCheck, Bool.and_eq_true, decide_eq_true_eq] at checked
  exact checked.2.trans (seedRun_rank_le s _ checked.1.1 checked.1.2)

/-- The exact Boolean from checking the selected 48 cubic-seed matrices. -/
def checkSeedArchive : Bool := seedBatch finishingSeedIds

theorem checkSeedArchive_sound (checked : checkSeedArchive = true)
    (i : Fin 54) (used : i.val ∈ finishingSeedIds) : SeedRankOK i := by
  have h := List.all_eq_true.mp checked i.val used
  exact seedCheck_sound _ (by simpa only [dite_eq_left i.isLt] using h)

end
end BDD.GeneralDegree.ArchivedMatrices
