module

public import BDdGLeanFormalization.Rank.NumericalReplay.BinarySound
import Std.Data.HashSet.Lemmas
import Mathlib.Combinatorics.Colex
public import Mathlib.Data.Nat.BitIndices

/-! # Parity semantics of the executable sparse exterior product -/

namespace BDD.NumericalReplay

@[expose] public section

open RankCertificate

/-- The contribution of a single admissible axis to a selected output mask. -/
def extensionEntry (vector term key axis : Nat) : ZMod 2 :=
  bitValue (wedgeEligible vector term axis && ((term ||| (1 <<< axis)) == key))

/-- Extending a term accumulates exactly the parity of the contributions to the output mask. -/
theorem extendMask_coeff (vector term key : Nat) (support : Std.HashSet Nat) :
    bitValue ((extendMask vector term support).contains key) =
      bitValue (support.contains key) +
        ((List.range (vector.log2 + 1)).map (extensionEntry vector term key)).sum := by
  let step (next : Std.HashSet Nat) (axis : Nat) :=
    if wedgeEligible vector term axis then toggleMask next (term ||| (1 <<< axis)) else next
  have fold (axes : List Nat) (next : Std.HashSet Nat) :
      bitValue ((axes.foldl step next).contains key) =
        bitValue (next.contains key) + (axes.map (extensionEntry vector term key)).sum := by
    induction axes generalizing next with
    | nil => simp
    | cons axis axes ih =>
      rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
      cases he : wedgeEligible vector term axis with
      | false => simp [step, extensionEntry, he, bitValue]
      | true =>
        simp only [step, he, ite_true, toggleMask_contains,
          bitValue_xor, extensionEntry, Bool.true_and, add_assoc]
  simpa only [extendMask, ← Array.foldl_toList, Array.toList_range] using
    fold (List.range (vector.log2 + 1)) support

/-- The coefficient of any mask after one runtime wedge step is the sum
of contributions from the old support and all possible extension axes. -/
theorem wedgeStep_coeff (terms : Array Nat) (vector key : Nat) :
    bitValue ((wedgeStep terms vector).contains key) =
      (terms.toList.map (fun term =>
        ((List.range (vector.log2 + 1)).map (extensionEntry vector term key)).sum)).sum := by
  let coeff (term : Nat) :=
    ((List.range (vector.log2 + 1)).map (extensionEntry vector term key)).sum
  have fold (ts : List Nat) (support : Std.HashSet Nat) :
      bitValue ((ts.foldl (fun next term => extendMask vector term next) support).contains key) =
        bitValue (support.contains key) + (ts.map coeff).sum := by
    induction ts generalizing support with
    | nil => simp
    | cons t ts ih =>
      rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, extendMask_coeff, add_assoc]
  rw [wedgeStep, Std.HashSet.contains_toArray, ← Array.foldl_toList]
  simpa [coeff, bitValue] using fold terms.toList ∅

/-- An eligible axis has a unique predecessor mask, obtained by clearing its bit. -/
theorem extension_key_iff (term key axis : Nat) :
    (term.testBit axis = false ∧ term ||| (1 <<< axis) = key) ↔
      (key.testBit axis = true ∧ term = key ^^^ (1 <<< axis)) := by
  have one (i : Nat) : (1 <<< axis).testBit i = decide (axis = i) := by
    simp [Nat.shiftLeft_eq, Nat.testBit_two_pow]
  constructor
  · rintro ⟨absent, rfl⟩
    constructor
    · simp [Nat.testBit_or, one]
    · apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_xor, Nat.testBit_or, one]
      by_cases h : axis = i
      · subst i
        simp [absent]
      · simp [h]
  · rintro ⟨present, rfl⟩
    constructor
    · simp [Nat.testBit_xor, one, present]
    · apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_or, Nat.testBit_xor, one]
      by_cases h : axis = i
      · subst i
        simp [present]
      · simp [h]

private theorem extensionEntry_eq (vector term key axis : Nat) :
    extensionEntry vector term key axis =
      if term = key ^^^ (1 <<< axis) then bitValue (vector.testBit axis && key.testBit axis) else 0 := by
  have h : (wedgeEligible vector term axis && ((term ||| (1 <<< axis)) == key)) =
      (vector.testBit axis && key.testBit axis && decide (term = key ^^^ (1 <<< axis))) := by
    apply Bool.eq_iff_iff.mpr
    simp only [wedgeEligible, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
      decide_eq_true_eq, and_assoc, extension_key_iff]
  rw [extensionEntry, h]
  split <;> simp [*, bitValue]

private theorem sum_indicator {α : Type*} [DecidableEq α] (ts : List α)
    (distinct : ts.Nodup) (key : α) (value : ZMod 2) :
    (ts.map (fun t => if t = key then value else 0)).sum =
      if key ∈ ts then value else 0 := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp distinct
    rw [List.map_cons, List.sum_cons, ih tail]
    by_cases h : t = key
    · subst t
      simp [fresh]
    · simp [h, Ne.symm h]

private theorem sum_swap (f : Nat → Nat → ZMod 2) (xs ys : List Nat) :
    (xs.map (fun x => (ys.map (f x)).sum)).sum =
      (ys.map (fun y => (xs.map fun x => f x y).sum)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.sum_map_add, ih]

/-- The runtime wedge step follows the unsigned cofactor recurrence on masks. -/
theorem wedgeStep_coeff_by_axes (terms : Array Nat) (vector key : Nat)
    (distinct : terms.toList.Nodup) :
    bitValue ((wedgeStep terms vector).contains key) =
      ((List.range (vector.log2 + 1)).map (fun axis =>
        if key ^^^ (1 <<< axis) ∈ terms.toList
        then bitValue (vector.testBit axis && key.testBit axis) else 0)).sum := by
  rw [wedgeStep_coeff, sum_swap]
  congr 1
  apply List.map_congr_left
  intro axis _
  simp only [extensionEntry_eq]
  exact sum_indicator _ distinct _ _

/-- The hash set returned by the extension loop contains each mask once. -/
theorem wedgeStep_nodup (terms : Array Nat) (vector : Nat) :
    (wedgeStep terms vector).toList.Nodup := by
  let support := terms.foldl (fun next term => extendMask vector term next) (∅ : Std.HashSet Nat)
  change support.toArray.toList.Nodup
  rw [← Std.HashSet.toArray_toList, List.toList_toArray]
  simpa [List.Nodup] using support.distinct_toList

/-- All intermediate exterior supports, including the empty wedge, have no repeated masks. -/
theorem binaryWedge_nodup (vs : Frame) : (binaryWedge vs).toList.Nodup := by
  rw [binaryWedge, ← Array.foldl_toList]
  have h (xs : List Nat) (terms : Array Nat) (ht : terms.toList.Nodup) :
      (xs.foldl wedgeStep terms).toList.Nodup := by
    induction xs generalizing terms with
    | nil => exact ht
    | cons v xs ih => exact ih _ (wedgeStep_nodup terms v)
  exact h vs.toList #[0] (by simp)

/-- Toggling a set bit removes its index from the output row. -/
theorem clearAxis_bitIndices (key axis : Nat) (present : key.testBit axis = true) :
    (key ^^^ (1 <<< axis)).bitIndices.toFinset = key.bitIndices.toFinset.erase axis := by
  ext i
  simp only [List.mem_toFinset, Nat.mem_bitIndices, Finset.mem_erase, Nat.testBit_xor,
    Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
  by_cases same : i = axis
  · subst i
    simp [present]
  · have ne := Ne.symm same
    simp [same, ne]

/-- The mask recurrence can be summed directly over the axes in the output
row, with one predecessor obtained by deleting each such axis. -/
theorem wedgeStep_coeff_row (terms : Array Nat) (vector key : Nat)
    (distinct : terms.toList.Nodup) :
    bitValue ((wedgeStep terms vector).contains key) =
      ∑ axis ∈ key.bitIndices.toFinset,
        if key ^^^ (1 <<< axis) ∈ terms.toList then bitValue (vector.testBit axis) else 0 := by
  classical
  let f (axis : Nat) : ZMod 2 :=
    if key ^^^ (1 <<< axis) ∈ terms.toList
    then bitValue (vector.testBit axis && key.testBit axis) else 0
  let axes := key.bitIndices.toFinset
  let bound := Finset.range (vector.log2 + 1)
  have he : bitValue ((wedgeStep terms vector).contains key) = ∑ axis ∈ bound, f axis := by
    rw [wedgeStep_coeff_by_axes terms vector key distinct, ← List.sum_toFinset _ (List.nodup_range)]
    simp only [List.toFinset_range, bound, f]
  rw [he]
  have h1 : (∑ axis ∈ axes ∩ bound, f axis) = ∑ axis ∈ bound, f axis := by
    refine Finset.sum_subset Finset.inter_subset_right ?_
    intro axis hb ha
    have hn : key.testBit axis = false := by
      cases ht : key.testBit axis with
      | false => rfl
      | true => exact (ha (Finset.mem_inter.mpr ⟨by simpa [axes] using ht, hb⟩)).elim
    simp [f, hn, bitValue]
  have h2 : (∑ axis ∈ axes ∩ bound, f axis) = ∑ axis ∈ axes, f axis := by
    refine Finset.sum_subset Finset.inter_subset_left ?_
    intro axis ha hb
    have high : vector.log2 < axis := by
      have hh : axis ∉ bound := fun h => hb (Finset.mem_inter.mpr ⟨ha, h⟩)
      simpa [bound] using hh
    have hz : vector.testBit axis = false := by
      by_cases zero : vector = 0
      · simp [zero]
      · exact Nat.testBit_lt_two_pow ((Nat.log2_lt zero).mp high)
    simp [f, hz, bitValue]
  rw [← h1, h2]
  apply Finset.sum_congr rfl
  intro axis ha
  have hp : key.testBit axis = true := by simpa [axes] using ha
  simp [f, hp]

/-- In characteristic two the determinant satisfies the unsigned
last-row recurrence matching the executable's exterior extension. -/
theorem det_binary_last_row {k : Nat} (A : Matrix (Fin (k+1)) (Fin (k+1)) (ZMod 2)) :
    A.det = ∑ j : Fin (k+1),
      A (Fin.last k) j * (A.submatrix (Fin.last k).succAbove j.succAbove).det := by
  rw [Matrix.det_succ_row A (Fin.last k)]
  simp [ZMod.neg_eq_self_mod_two]

/-- Encode a finite set of row axes by its characteristic mask. -/
def exteriorMask {k : Nat} (axes : Fin k → Nat) : Nat :=
  ∑ i ∈ Finset.univ.image axes, 2 ^ i

theorem exteriorMask_bitIndices {k : Nat} (axes : Fin k → Nat) :
    (exteriorMask axes).bitIndices.toFinset = Finset.univ.image axes :=
  Finset.toFinset_bitIndices_sum_two_pow _

theorem exteriorMask_clear {k : Nat} (axes : Fin (k+1) → Nat)
    (injective : Function.Injective axes) (j : Fin (k+1)) :
    exteriorMask axes ^^^ (1 <<< axes j) = exteriorMask (axes ∘ j.succAbove) := by
  have hbit : (exteriorMask axes).testBit (axes j) = true := by
    rw [← Nat.mem_bitIndices, ← List.mem_toFinset, exteriorMask_bitIndices]
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  apply Finset.equivBitIndices.injective
  change (exteriorMask axes ^^^ (1 <<< axes j)).bitIndices.toFinset =
    (exteriorMask (axes ∘ j.succAbove)).bitIndices.toFinset
  rw [clearAxis_bitIndices _ _ hbit, exteriorMask_bitIndices, exteriorMask_bitIndices]
  ext i
  simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
  constructor
  · rintro ⟨ne, q, rfl⟩
    obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq (fun h => ne (congrArg axes h))
    exact ⟨z, rfl⟩
  · rintro ⟨z, rfl⟩
    exact ⟨fun h => Fin.succAbove_ne j z (injective h), j.succAbove z, rfl⟩

/-- The executable mask support gives exactly the exterior determinant coefficients over F₂. -/
theorem binaryWedge_det {k : Nat} (vectors axes : Fin k → Nat)
    (injective : Function.Injective axes) :
    bitValue ((binaryWedge (Array.ofFn vectors)).contains (exteriorMask axes)) =
      (Matrix.of (fun i j => bitValue ((vectors i).testBit (axes j)))).det := by
  induction k with
  | zero =>
    simp [binaryWedge, exteriorMask, bitValue]
  | succ k ih =>
    let prev := binaryWedge (Array.ofFn (fun (i : Fin k) => vectors i.castSucc))
    have step : binaryWedge (Array.ofFn vectors) = wedgeStep prev (vectors (Fin.last k)) := by
      rw [Array.ofFn_succ, binaryWedge, Array.foldl_push]
      rfl
    rw [step, wedgeStep_coeff_row _ _ _ (binaryWedge_nodup _), exteriorMask_bitIndices,
      Finset.sum_image (fun _ _ _ _ eq => injective eq), det_binary_last_row]
    apply Finset.sum_congr rfl
    intro j _
    rw [exteriorMask_clear axes injective]
    have minor := ih (fun i => vectors i.castSucc) (axes ∘ j.succAbove)
      (injective.comp j.succAbove_right_injective)
    have hdet :
        ((Matrix.of (fun i j => bitValue ((vectors i).testBit (axes j)))).submatrix
            (Fin.last k).succAbove j.succAbove).det =
          bitValue (prev.contains (exteriorMask (axes ∘ j.succAbove))) := by
      rw [Fin.succAbove_last]
      exact minor.symm
    rw [hdet]
    change (if exteriorMask (axes ∘ j.succAbove) ∈ prev.toList
      then bitValue ((vectors (Fin.last k)).testBit (axes j)) else 0) = _
    rw [← Array.contains_toList]
    simp only [Matrix.of_apply]
    by_cases mem : exteriorMask (axes ∘ j.succAbove) ∈ prev.toList
    · have h := List.contains_iff_mem.mpr mem
      rw [ite_eq_left mem, h]
      simp [bitValue]
    · have h : prev.toList.contains (exteriorMask (axes ∘ j.succAbove)) = false :=
        Bool.eq_false_iff.mpr (fun he => mem (List.contains_iff_mem.mp he))
      rw [ite_eq_right mem, h]
      simp [bitValue]

/-- Packing a radial wedge puts the determinant coefficient in its declared row. -/
theorem pack_radial_det {k : Nat} (s : BinaryState) (rows : Array Nat)
    (indices_eq : s.indices = (BinaryState.empty rows).indices)
    (size_eq : s.pivots.size = rows.size)
    (distinct : Function.Injective (fun i : Fin rows.size => rows[i.val]!))
    (j : Fin rows.size) (vectors axes : Fin k → Nat) (injective : Function.Injective axes)
    (row : rows[j.val]! = exteriorMask axes) :
    bitValue ((s.packColumn (binaryWedge (Array.ofFn vectors)) none).testBit j.val) =
      (Matrix.of (fun i a => bitValue ((vectors i).testBit (axes a)))).det := by
  rw [← binaryWedge_det vectors axes injective]
  apply congrArg bitValue
  apply Bool.eq_iff_iff.mpr
  rw [s.packColumn_entry rows _ indices_eq size_eq distinct, row, ← Array.contains_toList,
    List.contains_iff_mem]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ht
  · intro hm
    exact ⟨_, hm, rfl⟩

/-- Extending by a basis vector is one mask insertion, with the repeated-axis term zero. -/
theorem wedgeStep_axis_coeff (terms : Array Nat) (axis key : Nat)
    (distinct : terms.toList.Nodup) :
    bitValue ((wedgeStep terms (1 <<< axis)).contains key) =
      if key.testBit axis = true ∧ key ^^^ (1 <<< axis) ∈ terms.toList then 1 else 0 := by
  classical
  rw [wedgeStep_coeff_row _ _ _ distinct]
  have hb (i : Nat) : (1 <<< axis).testBit i = decide (axis = i) := by
    simp [Nat.shiftLeft_eq, Nat.testBit_two_pow]
  simp_rw [hb]
  by_cases present : key.testBit axis = true
  · have hm : axis ∈ key.bitIndices.toFinset := by simpa using present
    rw [Finset.sum_eq_single axis]
    · simp [bitValue, present]
    · intro i _ ne
      simp [bitValue, Ne.symm ne]
    · exact fun hn => False.elim (hn hm)
  · have hm : axis ∉ key.bitIndices.toFinset := by simpa using present
    rw [Finset.sum_eq_zero]
    · simp [present]
    · intro i hi
      have ne : axis ≠ i := fun e => hm (e ▸ hi)
      simp [bitValue, ne]

/-- Packing a wedge with an appended coordinate equals the coefficient
obtained by wedging with that coordinate's basis vector. -/
theorem pack_axis_coeff (s : BinaryState) (rows terms : Array Nat)
    (indices_eq : s.indices = (BinaryState.empty rows).indices)
    (size_eq : s.pivots.size = rows.size)
    (distinct : Function.Injective (fun i : Fin rows.size => rows[i.val]!))
    (terms_distinct : terms.toList.Nodup) (j : Fin rows.size) (axis : Nat) :
    bitValue ((s.packColumn terms (some axis)).testBit j.val) =
      bitValue ((wedgeStep terms (1 <<< axis)).contains rows[j.val]!) := by
  classical
  rw [wedgeStep_axis_coeff _ _ _ terms_distinct]
  have h := s.packColumn_entry rows terms indices_eq size_eq distinct (some axis) j
  simp only [extension_key_iff] at h
  have he : (∃ t ∈ terms.toList, rows[j.val]!.testBit axis = true ∧
      t = rows[j.val]! ^^^ (1 <<< axis)) ↔
      (rows[j.val]!.testBit axis = true ∧ rows[j.val]! ^^^ (1 <<< axis) ∈ terms.toList) := by
    constructor
    · rintro ⟨t, ht, hb, rfl⟩
      exact ⟨hb, ht⟩
    · rintro ⟨hb, ht⟩
      exact ⟨_, ht, hb, rfl⟩
  simp only [bitValue, h, he]

/-- Packing a cofactor with a coordinate axis gives the determinant of
the corresponding appended-basis-vector frame. -/
theorem pack_axis_det {k : Nat} (s : BinaryState) (rows : Array Nat)
    (indices_eq : s.indices = (BinaryState.empty rows).indices)
    (size_eq : s.pivots.size = rows.size)
    (distinct : Function.Injective (fun i : Fin rows.size => rows[i.val]!))
    (j : Fin rows.size) (vectors : Fin k → Nat) (axis : Nat)
    (axes : Fin (k+1) → Nat) (injective : Function.Injective axes)
    (row : rows[j.val]! = exteriorMask axes) :
    bitValue ((s.packColumn (binaryWedge (Array.ofFn vectors)) (some axis)).testBit j.val) =
      (Matrix.of (fun i a => bitValue
        ((Fin.lastCases (motive := fun _ => Nat) (1 <<< axis) vectors i).testBit (axes a)))).det := by
  let extended : Fin (k+1) → Nat := Fin.lastCases (1 <<< axis) vectors
  have step : binaryWedge (Array.ofFn extended) =
      wedgeStep (binaryWedge (Array.ofFn vectors)) (1 <<< axis) := by
    rw [Array.ofFn_succ, binaryWedge, Array.foldl_push]
    change wedgeStep (binaryWedge (Array.ofFn (fun (i : Fin k) => extended i.castSucc)))
      (extended (Fin.last k)) = _
    simp [extended]
  rw [pack_axis_coeff _ _ _ indices_eq size_eq distinct (binaryWedge_nodup _) j axis,
    row, ← step, binaryWedge_det extended axes injective]

/-- Moving a replacement row to the end does not change the determinant over F₂. -/
theorem det_replace_binary {k : Nat} (A : Matrix (Fin (k+1)) (Fin (k+1)) (ZMod 2))
    (replacement : Fin (k+1) → ZMod 2) (replaced : Fin (k+1)) :
    (Matrix.of (fun i j => Fin.lastCases replacement (fun r => A (replaced.succAbove r)) i j)).det =
      (Matrix.of (fun i j => if i = replaced then replacement j else A i j)).det := by
  rw [det_binary_last_row, Matrix.det_succ_row _ replaced]
  simp only [Matrix.of_apply, Fin.lastCases_last, ite_true, ZMod.neg_eq_self_mod_two,
    one_pow, one_mul]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  congr 1
  ext i a
  simp [Fin.succAbove_ne]

/-- The runtime array omission uses the same row order as the cofactor minor. -/
theorem without_ofFn {α : Type*} {k : Nat} (v : Fin (k+1) → α) (replaced : Fin (k+1)) :
    without (Array.ofFn v) replaced.val = Array.ofFn (fun (i : Fin k) => v (replaced.succAbove i)) := by
  have bound : replaced.val ≤ k := by omega
  apply Array.ext
  · simp [without]
    omega
  · intro j hl hr
    have hj : j < k := by simpa using hr
    let i : Fin k := ⟨j, hj⟩
    by_cases h : j < replaced.val
    · have left : j < ((Array.ofFn v).extract 0 replaced.val).size := by simp; omega
      simp only [without, Array.getElem_append_left left, Array.getElem_extract,
        Nat.zero_add, Array.getElem_ofFn]
      have hfin := Fin.succAbove_of_castSucc_lt replaced i (show i.castSucc < replaced from h)
      exact congrArg v hfin.symm
    · have right : ((Array.ofFn v).extract 0 replaced.val).size ≤ j := by simp; omega
      simp only [without, Array.getElem_append_right right, Array.getElem_extract,
        Array.getElem_ofFn]
      have hfin := Fin.succAbove_of_le_castSucc replaced i (show replaced ≤ i.castSucc from Nat.le_of_not_gt h)
      apply congrArg v
      apply Fin.ext
      rw [hfin]
      simp [i]
      omega

/-- The runtime replacement column has the exact determinant coefficient
for the row replacement in the graph matrix. -/
theorem pack_replacement_det {k : Nat} (s : BinaryState) (rows : Array Nat)
    (indices_eq : s.indices = (BinaryState.empty rows).indices)
    (size_eq : s.pivots.size = rows.size)
    (distinct : Function.Injective (fun i : Fin rows.size => rows[i.val]!))
    (j : Fin rows.size) (vectors axes : Fin (k+1) → Nat) (axis : Nat)
    (replaced : Fin (k+1)) (injective : Function.Injective axes)
    (row : rows[j.val]! = exteriorMask axes) :
    bitValue ((s.packColumn (binaryWedge (without (Array.ofFn vectors) replaced.val))
        (some axis)).testBit j.val) =
      (Matrix.of (fun i a => if i = replaced then bitValue (decide (axis = axes a))
        else bitValue ((vectors i).testBit (axes a)))).det := by
  rw [without_ofFn, pack_axis_det _ _ indices_eq size_eq distinct j _ axis axes injective row]
  let A : Matrix (Fin (k+1)) (Fin (k+1)) (ZMod 2) :=
    fun i a => bitValue ((vectors i).testBit (axes a))
  have eqrow :
      (Matrix.of (fun i a => bitValue
        ((Fin.lastCases (motive := fun _ => Nat) (1 <<< axis)
          (fun r => vectors (replaced.succAbove r)) i).testBit (axes a)))) =
      Matrix.of (fun i a => Fin.lastCases (motive := fun _ => Fin (k+1) → ZMod 2)
        (fun a => bitValue (decide (axis = axes a))) (fun r => A (replaced.succAbove r)) i a) := by
    ext i a
    refine Fin.lastCases ?_ (fun r => ?_) i
    · simp [Nat.shiftLeft_eq, Nat.testBit_two_pow]
    · simp [A]
  rw [eqrow, det_replace_binary A]

end
end BDD.NumericalReplay
