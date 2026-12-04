module

public import BDdGLeanFormalization.GeneralDegree.ArchivedMatrices.BinaryDirectSound
public import BDdGLeanFormalization.PureConeArchived
public import BDdGLeanFormalization.Rank.NumericalReplay.ConeReplay

namespace BDD.GeneralDegree.ArchivedMatrices

@[expose] public section

open BDD.NumericalReplay PureCone.Archived Set RankCertificate

private def InSpan {C : Type*} (rows : Array Nat)
    (A : Matrix (Fin rows.size) C (ZMod 2)) (s : BinaryState) : Prop :=
  s.SoundAt (Submodule.span (ZMod 2) (Set.range A.col)) ∧
    s.indices = (BinaryState.empty rows).indices

private theorem push_inSpan {C : Type*} {rows : Array Nat}
    {A : Matrix (Fin rows.size) C (ZMod 2)} {s : BinaryState}
    (hs : InSpan rows A s) (target : Nat) (terms : Array Nat) (axis : Option Nat)
    (column : s.rank < target → ∃ c, decodeBinary rows.size (s.packColumn terms axis) = A.col c) :
    InSpan rows A (s.push target terms axis) := by
  refine ⟨BinaryState.push_sound hs.1 _ _ _ ?_, by simpa using hs.2⟩
  intro active
  obtain ⟨c, eq⟩ := column active
  exact ⟨s.packColumn_lt_of_layout rows terms hs.2 hs.1.size_eq axis,
    eq ▸ Submodule.subset_span ⟨c, rfl⟩⟩

private theorem coneAxes_inSpan {C : Type*} {rows : Array Nat}
    {A : Matrix (Fin rows.size) C (ZMod 2)} {s : BinaryState}
    (hs : InSpan rows A s) (target start n : Nat) (cofactor : NumericalReplay.Frame)
    (column : ∀ (u : BinaryState), InSpan rows A u → ∀ axis, start ≤ axis → axis < n →
      ∃ c, decodeBinary rows.size (u.packColumn (binaryWedge cofactor) (some axis)) = A.col c) :
    InSpan rows A (s.coneAxes target start n cofactor) := by
  unfold BinaryState.coneAxes
  split
  · apply Array.foldl_induction (fun _ u => InSpan rows A u) hs
    intro i u hu
    have mem := Array.getElem_mem (xs := Array.range' start (n-start)) i.isLt
    have bounds : start ≤ (Array.range' start (n-start))[i] ∧
        (Array.range' start (n-start))[i] < start+(n-start) := by
      simpa [Array.mem_range'_1] using mem
    exact push_inSpan hu _ _ _ (fun _ => column _ hu _ bounds.1 (by omega))
  · rename_i inactive
    have done : target ≤ s.rank := by omega
    suffices h : InSpan rows A
        ((Array.range' start (n-start)).foldl (fun u j => u.push target #[] (some j)) s) ∧
        target ≤ ((Array.range' start (n-start)).foldl
          (fun u j => u.push target #[] (some j)) s).rank from h.1
    apply Array.foldl_induction (fun _ u => InSpan rows A u ∧ target ≤ u.rank) ⟨hs, done⟩
    intro i u hu
    exact ⟨push_inSpan hu.1 _ _ _ (fun active => False.elim (by omega)), by
      simp [BinaryState.push, hu.2]⟩

private theorem array_ofFn_words {k : Nat} (words : NumericalReplay.Frame) (size : words.size = k) :
    Array.ofFn (fun i : Fin k => words[i.val]!) = words := by
  apply Array.ext
  · simpa using size.symm
  · intro i hi hj
    simp [getElem!_pos words i hj]

private theorem castBitEntry (word column : Nat) :
    (bitEntry word column : ZMod 2) = bitValue (word.testBit column) := by
  cases h : word.testBit column <;> simp [bitEntry, bitValue, h]

private theorem auxMatrix_apply (key : OpenConeKey) (r) (c : Columns key) :
    auxMatrix key r c =
      (Matrix.of fun i j => Int.castRingHom (ZMod 2)
        (columnFrame key c i (powersetCard.ofFinEmbEquiv.symm r j))).det := by
  change Int.castRingHom (ZMod 2) ((Matrix.of _).det) = _
  exact (RingHom.map_det (Int.castRingHom (ZMod 2))
    (Matrix.of fun i j => columnFrame key c i (powersetCard.ofFinEmbEquiv.symm r j)))

private theorem bitValue_append_axis {k : Nat} (v : Fin k → Nat) (axis t : Nat)
    (i : Fin (k+1)) :
    bitValue ((Fin.lastCases (motive := fun _ => Nat) (1 <<< axis) v i).testBit t) =
      Fin.snoc (α := fun _ => ZMod 2) (fun j => bitValue ((v j).testBit t)) (bitValue (decide (t = axis))) i := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [Nat.shiftLeft_eq, Nat.testBit_two_pow, eq_comm]
  · simp

private theorem side_eq_succAbove {k : Nat} {V : Type*} (v : Fin (k+2) → V)
    (b : Bool) :
    side v b = fun j =>
      v ((if b then (Fin.last k).castSucc else Fin.last (k+1)).succAbove j) := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · cases b <;> simp [side, Fin.succAbove, Fin.lt_def]
  · cases b <;> simp [side, Fin.succAbove, Fin.lt_def, i.isLt]

private theorem chartSizes (key : OpenConeKey) :
    (∀ x ∈ (ordinaryBlocks key).toList, x.size = degree key+1) ∧
    (∀ x ∈ (pairedBlocks key).toList, x.size = degree key+2) ∧
    target key = (ordinaryBlocks key).size*(height key+1) +
      (pairedBlocks key).size*(2*height key+1) ∧
    ambient key = key.val.1+key.val.2-1 ∧ degree key+2 = key.val.1-1 := by
  have min : 4 ≤ key.val.1 := by
    exact of_decide_eq_true (List.all_eq_true.mp (show
      openStates.all (fun k => decide (4 ≤ k.1)) = true by decide) _ key.property)
  have ok := archive_valid key
  simp only [validData, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  obtain ⟨⟨⟨ordinary, paired⟩, ov⟩, pv⟩ := ok
  have sizes : degree key+1 = key.val.1-2 ∧ degree key+2 = key.val.1-1 ∧
      ambient key = key.val.1+key.val.2-1 := by
    unfold ambient degree height
    omega
  refine ⟨?_, ?_, ?_, sizes.2.2, sizes.2.1⟩
  · intro x hx
    rw [sizes.1]
    exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp (ov x hx)).1
  · intro x hx
    rw [sizes.2.1]
    exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp (pv x hx)).1
  · change PureCone.projectedBudget key.val.1 key.val.2 =
      (ordinaryData _ _).size * _ + (pairedData _ _).size * _
    rw [ordinary, paired]
    unfold PureCone.projectedBudget height
    ac_rfl

set_option maxHeartbeats 600000 in
private theorem coneRun_rank_le (key : OpenConeKey) (rows : Array Nat)
    (accepted : checkBinaryRows rows (ambient key) (degree key+2) rows.size = true) :
    (coneRun rows (ambient key) (target key) (ordinaryBlocks key) (pairedBlocks key)).rank ≤
      (auxMatrix key).rank := by
  obtain ⟨distinct, label, mask⟩ := checkBinaryRows_embedding rows _ _ _ accepted
  obtain ⟨ordinarySize, pairedSize, _, _, _⟩ := chartSizes key
  let A := (auxMatrix key).submatrix label id
  let axes (j : Fin rows.size) (r : Fin (degree key+2)) :=
    (powersetCard.ofFinEmbEquiv.symm (label j) r).val
  have inj (j : Fin rows.size) : Function.Injective (axes j) := fun _ _ e =>
    (powersetCard.ofFinEmbEquiv.symm (label j)).injective (Fin.ext e)
  have initialized : InSpan rows A (BinaryState.empty rows) := ⟨BinaryState.empty_soundAt rows _, rfl⟩
  have ordinary : InSpan rows A ((ordinaryBlocks key).foldl
      (fun state words => state.cone (target key) (ambient key) words false)
      (BinaryState.empty rows)) := by
    apply Array.foldl_induction (fun _ s => InSpan rows A s) initialized
    intro i s hs
    let words := (ordinaryBlocks key)[i]
    have size : words.size = degree key+1 :=
      ordinarySize _ (by simp [words])
    change InSpan rows A (s.cone _ _ words false)
    simp only [BinaryState.cone, Bool.false_eq_true, ite_false, size]
    apply coneAxes_inSpan hs
    intro u hu axis low high
    let jaxis : Fin (height key+1) := ⟨axis-(degree key+1), by
      unfold ambient at high
      omega⟩
    have eqaxis : degree key+1+jaxis.val = axis := by dsimp [jaxis]; omega
    refine ⟨.inl (i,jaxis), ?_⟩
    funext j
    let v (t : Fin (degree key+1)) := words[t.val]!
    change bitValue ((u.packColumn (binaryWedge words) (some axis)).testBit j.val) =
      auxMatrix key (label j) (.inl (i,jaxis))
    rw [← array_ofFn_words words size, pack_axis_det _ _ hu.2 hu.1.size_eq distinct j v axis
      (axes j) (inj j) (mask j), auxMatrix_apply]
    congr 1
    ext t r
    rw [Matrix.of_apply, Matrix.of_apply, bitValue_append_axis]
    refine Fin.lastCases ?_ (fun a => ?_) t
    · simp [columnFrame, eqaxis, coordinate, bitValue, axes, Fin.snoc_last]
    · simp [columnFrame, frame, castBitEntry, v, words, axes]
  have result : InSpan rows A (coneRun rows (ambient key) (target key)
      (ordinaryBlocks key) (pairedBlocks key)) := by
    unfold coneRun
    apply Array.foldl_induction (fun _ s => InSpan rows A s) ordinary
    intro i s hs
    let words := (pairedBlocks key)[i]
    have size : words.size = degree key+2 :=
      pairedSize _ (by simp [words])
    let v (r : Fin (degree key+2)) := words[r.val]!
    have words_eq : Array.ofFn v = words := array_ofFn_words words size
    change InSpan rows A (s.cone _ _ words true)
    simp only [BinaryState.cone, ite_true, size]
    have radial : InSpan rows A (s.push (target key) (binaryWedge words) none) := by
      apply push_inSpan hs
      intro _
      refine ⟨.inr (i,.inl ()), ?_⟩
      funext j
      change bitValue ((s.packColumn (binaryWedge words) none).testBit j.val) =
        auxMatrix key (label j) (.inr (i,.inl ()))
      rw [← words_eq, pack_radial_det _ _ hs.2 hs.1.size_eq distinct j v
        (axes j) (inj j) (mask j), auxMatrix_apply]
      congr 1
      ext t r
      simp [columnFrame, frame, castBitEntry, v, words, axes]
    apply Array.foldl_induction (fun _ u => InSpan rows A u) radial
    intro j u hu
    let omitted := (Array.range' (degree key+2-2) (degree key+2-(degree key+2-2)))[j]
    have mem := Array.getElem_mem
      (xs := Array.range' (degree key+2-2) (degree key+2-(degree key+2-2))) j.isLt
    have bounds : degree key ≤ omitted ∧ omitted < degree key+2 := by
      simpa [omitted, Array.mem_range'_1] using mem
    let b := omitted == degree key
    let replaced : Fin (degree key+2) :=
      if b then (Fin.last (degree key)).castSucc else Fin.last (degree key+1)
    have val : replaced.val = omitted := by
      by_cases h : omitted = degree key
      · simp [replaced, b, h]
      · have last : degree key+1 = omitted := by omega
        simp [replaced, b, h, last]
    change InSpan rows A (u.coneAxes _ _ _ (without words omitted))
    apply coneAxes_inSpan hu
    intro s' hs' axis low high
    let jaxis : Fin (height key) := ⟨axis-(degree key+2), by
      unfold ambient at high
      omega⟩
    have eqaxis : degree key+2+jaxis.val = axis := by dsimp [jaxis]; omega
    refine ⟨.inr (i,.inr (b,jaxis)), ?_⟩
    funext r
    change bitValue ((s'.packColumn (binaryWedge (without words omitted)) (some axis)).testBit r.val) =
      auxMatrix key (label r) (.inr (i,.inr (b,jaxis)))
    rw [← words_eq, ← val, without_ofFn, pack_axis_det _ _ hs'.2 hs'.1.size_eq distinct r _
      axis (axes r) (inj r) (mask r), auxMatrix_apply]
    congr 1
    ext t a
    rw [Matrix.of_apply, Matrix.of_apply, bitValue_append_axis]
    refine Fin.lastCases ?_ (fun l => ?_) t
    · simp [columnFrame, eqaxis, coordinate, bitValue, axes, Fin.snoc_last]
    · simp [columnFrame, side_eq_succAbove, frame, castBitEntry, v, words, axes, replaced]
  exact (by
    rw [Matrix.rank_eq_finrank_span_cols]
    exact result.1.rank_le : _ ≤ A.rank).trans (Matrix.rank_submatrix_le _ _ _)

/-- The single packed checker proves the precise rank premise for any open cone key. -/
theorem coneCheck_sound (key : OpenConeKey)
    (checked : coneCheck key.val.1 key.val.2 = true) :
    target key ≤ (auxMatrix key).rank := by
  obtain ⟨_, _, target_eq, ambient_eq, degree_eq⟩ := chartSizes key
  unfold coneCheck at checked
  dsimp only at checked
  change target key = (ordinaryBlocks key).size * (key.val.2+1) +
    (pairedBlocks key).size * (2*key.val.2+1) at target_eq
  rw [← target_eq, ← ambient_eq, ← degree_eq] at checked
  obtain ⟨rows, rank⟩ := Bool.and_eq_true_iff.mp checked
  exact (of_decide_eq_true rank).trans (coneRun_rank_le key _ rows)

/-- The exact Boolean from checking all 23 open auxiliary cone witnesses. -/
def checkConeArchive : Bool := coneBatch openStates

/-- Acceptance of the literal cone archive implies all 23 original cone rank premises. -/
theorem checkConeArchive_sound (checked : checkConeArchive = true) : FiniteMatrixRanks := by
  intro key
  exact coneCheck_sound key (List.all_eq_true.mp checked _ key.property)

end
end BDD.GeneralDegree.ArchivedMatrices
