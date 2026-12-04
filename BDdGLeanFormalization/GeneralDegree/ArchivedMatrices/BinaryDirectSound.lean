module

public import BDdGLeanFormalization.GeneralDegree.ArchivedMatrices.Basic
public import BDdGLeanFormalization.Rank.NumericalReplay.BinaryWedgeSound
import Mathlib.Combinatorics.Colex

/-! # Soundness of the direct binary graph matrix computation -/

namespace BDD.GeneralDegree.ArchivedMatrices

@[expose] public section

open BDD.NumericalReplay RankCertificate Set

private def rowSet (n mask : Nat) : Finset (Fin n) :=
  Finset.univ.filter (fun i => mask.testBit i.val)

private theorem rowSet_card (n mask : Nat) :
    (rowSet n mask).card = (List.finRange n).countP (fun i => mask.testBit i.val) := by
  let l := (List.finRange n).filter (fun i => mask.testBit i.val)
  have he : l.toFinset = rowSet n mask := by
    ext i
    simp [l, rowSet]
  rw [← he, List.toFinset_card_of_nodup (List.Nodup.filter _ (List.nodup_finRange _))]
  exact (List.countP_eq_length_filter ..).symm

private theorem rowSet_mask {n k mask : Nat} (width : mask < 2 ^ n) (card : (rowSet n mask).card = k) :
    exteriorMask (fun a : Fin k =>
      (powersetCard.ofFinEmbEquiv.symm (⟨rowSet n mask, card⟩ : powersetCard (Fin n) k) a).val) =
        mask := by
  apply Finset.equivBitIndices.injective
  change (exteriorMask _).bitIndices.toFinset = mask.bitIndices.toFinset
  rw [exteriorMask_bitIndices]
  ext i
  simp only [Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset, Nat.mem_bitIndices]
  constructor
  · rintro ⟨j, rfl⟩
    have := (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
      (⟨rowSet n mask, card⟩ : powersetCard (Fin n) k) _).1 ⟨j, rfl⟩
    simpa [rowSet] using this
  · intro hit
    have hi : i < n := by
      by_contra hn
      have hpow : mask < 2 ^ i := width.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      exact Bool.false_ne_true ((Nat.testBit_lt_two_pow hpow).symm.trans hit)
    have mem : (⟨i, hi⟩ : Fin n) ∈ (⟨rowSet n mask, card⟩ : powersetCard (Fin n) k) := by
      simp [rowSet, hit]
    obtain ⟨a, ha⟩ := (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
      (⟨rowSet n mask, card⟩ : powersetCard (Fin n) k) _).2 mem
    exact ⟨a, congrArg Fin.val ha⟩

private theorem increasingMasks_pairwise (xs : List Nat) (ok : increasingMasks xs = true) :
    xs.Pairwise (· < ·) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases xs with
    | nil => simp
    | cons b tail =>
      simp only [increasingMasks, Bool.and_eq_true] at ok
      obtain ⟨step, rest⟩ := ok
      have ab : a < b := of_decide_eq_true step
      have h := ih rest
      refine h.cons ?_
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ab
      · exact ab.trans (List.pairwise_cons.mp h |>.1 _ hc)

/-- Validated packed rows label actual exterior coordinates, even for row restrictions. -/
theorem checkBinaryRows_embedding (rows : Array Nat) (n k expected : Nat)
    (checked : checkBinaryRows rows n k expected = true) :
    Function.Injective (fun i : Fin rows.size => rows[i.val]!) ∧
      ∃ label : Fin rows.size ↪ powersetCard (Fin n) k, ∀ i,
        rows[i.val]! = exteriorMask (fun a => (powersetCard.ofFinEmbEquiv.symm (label i) a).val) := by
  simp only [checkBinaryRows, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    Array.all_eq_true] at checked
  obtain ⟨⟨_, increasing⟩, valid⟩ := checked
  have distinct := (increasingMasks_pairwise rows.toList increasing).nodup
  have inj : Function.Injective (fun i : Fin rows.size => rows[i.val]!) := by
    intro i j eq
    apply Fin.ext
    apply distinct.eq_of_getElem_eq (by simp) (by simp)
    simpa [getElem!_pos rows i.val i.isLt, getElem!_pos rows j.val j.isLt] using eq
  have hv (i : Fin rows.size) := valid i.val i.isLt
  have hr (i : Fin rows.size) : rows[i.val]! < 2 ^ n ∧ (rowSet n rows[i.val]!).card = k := by
    simpa only [getElem!_pos rows i.val i.isLt, rowSet_card, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq] using hv i
  let label (i : Fin rows.size) : powersetCard (Fin n) k := ⟨_, (hr i).2⟩
  have code (i : Fin rows.size) :
      exteriorMask (fun a => (powersetCard.ofFinEmbEquiv.symm (label i) a).val) =
        rows[i.val]! := rowSet_mask (hr i).1 (hr i).2
  have labelInj : Function.Injective label := by
    intro i j eq
    apply inj
    change rows[i.val]! = rows[j.val]!
    rw [← code i, ← code j, eq]
  exact ⟨inj, ⟨⟨label,labelInj⟩, fun i => (code i).symm⟩⟩

/-- At the full exterior dimension, the validated row labels give a bijection. -/
theorem checkBinaryRows_layout (rows : Array Nat) (n k : Nat)
    (checked : checkBinaryRows rows n k (n.choose k) = true) :
    Function.Injective (fun i : Fin rows.size => rows[i.val]!) ∧
      ∃ label : Fin rows.size ≃ powersetCard (Fin n) k, ∀ i,
        rows[i.val]! = exteriorMask (fun a => (powersetCard.ofFinEmbEquiv.symm (label i) a).val) := by
  obtain ⟨inj, label, mask⟩ := checkBinaryRows_embedding rows n k _ checked
  have hsize : rows.size = n.choose k := by
    simp only [checkBinaryRows, Bool.and_eq_true, beq_iff_eq] at checked
    exact checked.1.1
  have bij : Function.Bijective label := by
    apply (Fintype.bijective_iff_injective_and_card label).mpr
    refine ⟨label.injective, ?_⟩
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.card_fin]
    exact hsize
  exact ⟨inj, ⟨Equiv.ofBijective label bij, mask⟩⟩

/-- The arithmetic frame obtained by decoding the binary archive coordinates. -/
def binaryFrames (q h r : Nat) (points : Array NumericalReplay.Frame) :
    Fin r → BDD.GeneralDegree.Frame (ZMod 2) (Fin (q+1+h)) q :=
  fun t i a => bitValue ((points[t.val]!)[i.val]!.testBit a.val)

private theorem foldPreserves {α β : Type*} (xs : Array α) (step : β → α → β)
    (P : β → Prop) (s : β) (hs : P s)
    (preserve : ∀ t ∈ xs.toList, ∀ b, P b → P (step b t)) :
    P (xs.foldl step s) := by
  rw [← Array.foldl_toList]
  revert preserve
  induction xs.toList generalizing s with
  | nil => exact fun _ => hs
  | cons a xs ih =>
    intro h
    exact ih _ (h a (List.mem_cons_self ..) s hs) fun t ht => h t (List.mem_cons_of_mem _ ht)

def BinaryInSpan {C : Type*} (rows : Array Nat)
    (A : Matrix (Fin rows.size) C (ZMod 2)) (s : BinaryState) : Prop :=
  s.SoundAt (Submodule.span (ZMod 2) (Set.range A.col)) ∧
    s.indices = (BinaryState.empty rows).indices

theorem push_inSpan {C : Type*} {rows : Array Nat}
    {A : Matrix (Fin rows.size) C (ZMod 2)} {s : BinaryState}
    (hs : BinaryInSpan rows A s) (target : Nat) (terms : Array Nat) (axis : Option Nat)
    (column : s.rank < target → ∃ c, decodeBinary rows.size (s.packColumn terms axis) = A.col c) :
    BinaryInSpan rows A (s.push target terms axis) := by
  refine ⟨BinaryState.push_sound hs.1 _ _ _ ?_, by simpa using hs.2⟩
  intro active
  obtain ⟨c, eq⟩ := column active
  exact ⟨s.packColumn_lt_of_layout rows terms hs.2 hs.1.size_eq axis,
    eq ▸ Submodule.subset_span ⟨c, rfl⟩⟩

/-- The adapted or unrestricted graph generator preserves a column-span witness. -/
theorem graph_inSpan {C : Type*} {rows : Array Nat}
    {A : Matrix (Fin rows.size) C (ZMod 2)} {s : BinaryState}
    (hs : BinaryInSpan rows A s) (target n q : Nat)
    (v : Fin (q+1) → Nat) (adapted : Bool)
    (distinct : Function.Injective (fun i : Fin rows.size => rows[i.val]!))
    (axes : Fin rows.size → Fin (q+1) → Nat)
    (injective : ∀ j, Function.Injective (axes j))
    (mask : ∀ j, rows[j.val]! = exteriorMask (axes j))
    (radial : adapted = true → ∃ c, ∀ j, A j c =
      (Matrix.of (fun (i a : Fin (q+1)) => bitValue ((v i).testBit (axes j a)))).det)
    (replacement : ∀ (replaced : Fin (q+1)) (axis : Nat),
      (if adapted then q+1 else 0) ≤ axis → axis < n → ∃ c, ∀ j, A j c =
        (Matrix.of (fun (i a : Fin (q+1)) => if i = replaced then bitValue (decide (axis = axes j a))
          else bitValue ((v i).testBit (axes j a)))).det) :
    BinaryInSpan rows A (s.graph target n (Array.ofFn v) adapted) := by
  let frame := Array.ofFn v
  have start : BinaryInSpan rows A (if adapted then s.push target (binaryWedge frame) else s) := by
    split
    · rename_i h
      obtain ⟨c, hc⟩ := radial h
      apply push_inSpan hs
      intro _
      refine ⟨c, ?_⟩
      funext j
      exact (pack_radial_det s rows hs.2 hs.1.size_eq distinct j v
        (axes j) (injective j) (mask j)).trans (hc j).symm
    · exact hs
  simp only [BinaryState.graph, Array.size_ofFn]
  apply foldPreserves _ _ (BinaryInSpan rows A) _ start
  intro i hi state stateOK
  let replaced : Fin (q+1) := ⟨i, by simpa using hi⟩
  split
  · exact ⟨⟨stateOK.1.size_eq, stateOK.1.rank_eq, stateOK.1.valid⟩, stateOK.2⟩
  · apply foldPreserves _ _ (BinaryInSpan rows A) _ stateOK
    intro axis ha current currentOK
    have bounds : (if adapted then q+1 else 0) ≤ axis ∧
        axis < (if adapted then q+1 else 0) + (n-(if adapted then q+1 else 0)) := by
      simpa [Array.mem_range'_1] using ha
    obtain ⟨c, hc⟩ := replacement replaced axis bounds.1 (by omega)
    apply push_inSpan currentOK
    intro _
    refine ⟨c, ?_⟩
    funext j
    exact (pack_replacement_det current rows currentOK.2 currentOK.1.size_eq distinct j
      v (axes j) axis replaced (injective j) (mask j)).trans (hc j).symm

/-- Rank soundness for either replacement recipe, including a projection to
any distinct row masks. The two span witnesses identify the relevant columns
of the intended matrix in the packed row order. -/
theorem binaryGraphRun_rank_le {C : Type*} [Fintype C]
    (rows : Array Nat) (q n r : Nat) (points : Array NumericalReplay.Frame)
    (adapted : Bool) (target : Nat) (A : Matrix (Fin rows.size) C (ZMod 2))
    (distinct : Function.Injective (fun i : Fin rows.size => rows[i.val]!))
    (axes : Fin rows.size → Fin (q+1) → Nat)
    (injective : ∀ j, Function.Injective (axes j))
    (mask : ∀ j, rows[j.val]! = exteriorMask (axes j))
    (radial : adapted = true → ∀ t : Fin r, ∃ c, ∀ j, A j c =
      (Matrix.of (fun (i a : Fin (q+1)) => bitValue ((points[t.val]!)[i.val]!.testBit (axes j a)))).det)
    (replacement : ∀ (t : Fin r) (replaced : Fin (q+1)) (axis : Nat),
      (if adapted then q+1 else 0) ≤ axis → axis < n → ∃ c, ∀ j, A j c =
        (Matrix.of (fun (i a : Fin (q+1)) => if i = replaced then bitValue (decide (axis = axes j a))
          else bitValue ((points[t.val]!)[i.val]!.testBit (axes j a)))).det) :
    (binaryGraphRun rows (q+1) n r points adapted target).rank ≤ A.rank := by
  have initialized : BinaryInSpan rows A (BinaryState.empty rows) :=
    ⟨BinaryState.empty_soundAt rows _, rfl⟩
  have result : BinaryInSpan rows A ((Array.range r).foldl (fun s i =>
    s.graph target n (Array.ofFn (n := q+1) (fun j => (points[i]!)[j.val]!)) adapted)
      (BinaryState.empty rows)) := by
    apply foldPreserves _ _ (BinaryInSpan rows A) _ initialized
    intro t ht s hs
    let i : Fin r := ⟨t, by simpa using ht⟩
    exact graph_inSpan hs target n q _ adapted distinct axes injective mask
      (fun h => radial h i) (replacement i)
  rw [Matrix.rank_eq_finrank_span_cols]
  exact result.1.rank_le

/-- Soundness of the direct binary executable on the graph matrix of its typed input. -/
theorem directRank_sound (rows : Array Nat) (q h r : Nat)
    (points : Array NumericalReplay.Frame)
    (checked : checkBinaryRows rows (q+1+h) (q+1) ((q+1+h).choose (q+1)) = true) :
    directRank rows (q+1) (q+1+h) r points ≤ (graphMatrix (binaryFrames q h r points)).rank := by
  obtain ⟨distinct, label, mask⟩ := checkBinaryRows_layout rows _ _ checked
  let A := (graphMatrix (binaryFrames q h r points)).submatrix label id
  let axes (j : Fin rows.size) (a : Fin (q+1)) :=
    (powersetCard.ofFinEmbEquiv.symm (label j) a).val
  have inj (j : Fin rows.size) : Function.Injective (axes j) := fun _ _ e =>
    (powersetCard.ofFinEmbEquiv.symm (label j)).injective (Fin.ext e)
  refine (binaryGraphRun_rank_le rows q (q+1+h) r points true rows.size A
    distinct axes inj mask ?_ ?_).trans (Matrix.rank_submatrix_le _ _ _)
  · intro _ t
    exact ⟨(t,.inl ()), fun _ => rfl⟩
  · intro t replaced axis low high
    have lower : q+1 ≤ axis := low
    let jaxis : Fin h := ⟨axis-(q+1), by omega⟩
    have eqaxis : (jaxis.natAdd (q+1)).val = axis := by
      change q+1 + (axis-(q+1)) = axis
      omega
    refine ⟨(t, .inr (replaced,jaxis)), ?_⟩
    intro j
    change (graphMatrix (binaryFrames q h r points)) (label j) (t, .inr (replaced,jaxis)) = _
    simp only [graphMatrix, Matrix.of_apply, frameMatrix, binaryFrames]
    congr 1
    ext i a
    by_cases ii : i = replaced
    · simp only [Matrix.of_apply, ii, ite_true, bitValue, decide_eq_true_eq]
      rw [← eqaxis]
      have e : ((jaxis.natAdd (q+1)).val = axes j a) ↔
          powersetCard.ofFinEmbEquiv.symm (label j) a = jaxis.natAdd (q+1) :=
        ⟨fun h => Fin.ext h.symm, fun h => (congrArg Fin.val h).symm⟩
      simp only [e]
    · simp [ii, axes]

end
end BDD.GeneralDegree.ArchivedMatrices
