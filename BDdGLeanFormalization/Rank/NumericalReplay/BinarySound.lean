module

public import BDdGLeanFormalization.Rank.NumericalReplay.Binary
public import BDdGLeanFormalization.Rank.BinaryChunks
import Mathlib.LinearAlgebra.Matrix.Block
import Std.Data.HashMap.Lemmas
import Std.Data.HashSet.Lemmas

namespace BDD.NumericalReplay

@[expose] public section

open RankCertificate

theorem decodeBinary_xor (n x y : Nat) :
    decodeBinary n (x ^^^ y) = decodeBinary n x + decodeBinary n y := by
  funext i
  exact (congrArg bitValue (Nat.testBit_xor x y i.val)).trans
    (bitValue_xor _ _)

/-- Updating the wedge support adds one to the coefficient of the selected mask over F₂. -/
theorem toggleMask_contains (support : Std.HashSet Nat) (mask key : Nat) :
    (toggleMask support mask).contains key = (support.contains key ^^ (mask == key)) := by
  by_cases equal : mask = key
  · subst key
    cases hm : support.contains mask <;>
      simp [toggleMask, hm]
  · have hb : (mask == key) = false := by simpa using equal
    cases hm : support.contains mask <;> simp [toggleMask, hm, hb]

/-- The extension loop starts from exactly the available axes of the new vector. -/
theorem wedge_available_axis (vector term j : Nat) :
    (vector ^^^ (vector &&& term)).testBit j = (vector.testBit j && !term.testBit j) := by
  rw [Nat.testBit_xor, Nat.testBit_and]
  cases vector.testBit j <;> cases term.testBit j <;> rfl

/-- Assembling machine words preserves every bit at its little-endian index. -/
theorem assembleWords_testBit (words : Array UInt64) (i : Nat) :
    (assembleWords words).testBit i = (words[i / 64]?.getD 0).toNat.testBit (i % 64) := by
  rw [assembleWords, ← Array.foldr_toList]
  simp only [← Array.getElem?_toList]
  generalize words.toList = xs
  induction xs generalizing i with
  | nil => simp
  | cons w xs ih =>
    simp only [List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases small : i < 64
    · have div : i / 64 = 0 := by omega
      have mod : i % 64 = i := by omega
      simp [div, mod, show ¬64 ≤ i by omega]
    · have high : 64 ≤ i := by omega
      have div : i / 64 = (i - 64) / 64 + 1 := by omega
      have mod : (i - 64) % 64 = i % 64 := by omega
      simp only [decide_eq_true high, Bool.true_and, Nat.testBit_lt_two_pow
        (w.toNat_lt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) high)), Bool.false_or,
        ih (i - 64), div, List.getElem?_cons_succ, mod]

/-- The runtime limb update sets exactly the requested bit when its limb exists. -/
theorem markPackedBit_testBit (words : Array UInt64) (i j : Nat) :
    (assembleWords (markPackedBit words i)).testBit j =
      ((assembleWords words).testBit j || decide (i = j ∧ i / 64 < words.size)) := by
  rw [assembleWords_testBit, assembleWords_testBit, markPackedBit, Array.getElem?_modify]
  by_cases same : i / 64 = j / 64
  · rw [ite_eq_left same]
    by_cases inBounds : j / 64 < words.size
    · rw [getElem?_pos words _ inBounds]
      have cast : (i % 64).toUInt64.toNat = i % 64 :=
        UInt64.toNat_ofNat_of_lt' (by change i % 64 < 2 ^ 64; omega)
      have he : (i % 64 = j % 64) ↔ (i = j ∧ i / 64 < words.size) := by omega
      simp only [Option.map_some, Option.getD_some, UInt64.toNat_or, UInt64.toNat_shiftLeft,
        UInt64.toNat_one, cast, Nat.mod_mod, Nat.testBit_or, Nat.testBit_mod_two_pow,
        decide_eq_true (Nat.mod_lt j (by decide : 0 < 64)), Bool.true_and,
        Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, he]
    · have hnot : ¬ (i = j ∧ i / 64 < words.size) := by omega
      have empty : words[j / 64]? = none := getElem?_neg _ _ inBounds
      simp [empty, hnot]
  · have hnot : i ≠ j := by intro h; exact same (congrArg (· / 64) h)
    simp [same, hnot]

/-- The runtime packing sets a bit precisely when a supplied term resolves
to that coordinate and its limb is allocated. -/
theorem BinaryState.packColumn_testBit (s : BinaryState) (terms : Array Nat)
    (axis : Option Nat) (j : Nat) :
    (s.packColumn terms axis).testBit j = true ↔
      (∃ t ∈ terms.toList, s.coordinateIndex axis t = some j) ∧
        j / 64 < (s.pivots.size + 63) / 64 := by
  let step (words : Array UInt64) (term : Nat) :=
    match s.coordinateIndex axis term with
    | none => words
    | some i => markPackedBit words i
  have fold (ts : List Nat) (words : Array UInt64) :
      (assembleWords (ts.foldl step words)).testBit j = true ↔
        (assembleWords words).testBit j = true ∨
          (∃ t ∈ ts, s.coordinateIndex axis t = some j) ∧ j / 64 < words.size := by
    induction ts generalizing words with
    | nil => simp
    | cons t ts ih =>
      rw [List.foldl_cons, ih]
      cases hi : s.coordinateIndex axis t with
      | none =>
        simp [step, hi]
      | some i =>
        have size : (markPackedBit words i).size = words.size := Array.size_modify
        simp only [step, hi, markPackedBit_testBit, Bool.or_eq_true, decide_eq_true_eq,
          size, List.mem_cons, exists_eq_or_imp,
          Option.some.injEq]
        constructor
        · rintro ((h | ⟨rfl, h⟩) | ⟨h, hb⟩)
          · exact Or.inl h
          · exact Or.inr ⟨Or.inl rfl, h⟩
          · exact Or.inr ⟨Or.inr h, hb⟩
        · rintro (h | ⟨(rfl | h), hb⟩)
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr ⟨rfl, hb⟩)
          · exact Or.inr ⟨h, hb⟩
  rw [BinaryState.packColumn, ← Array.foldl_toList]
  change (assembleWords (terms.toList.foldl step _)).testBit j = true ↔ _
  rw [fold, assembleWords_testBit]
  by_cases hj : j / 64 < (s.pivots.size + 63) / 64 <;>
    simp [hj]

/-- Row lookups in range ensure the packed column has zero padding. -/
theorem BinaryState.packColumn_lt (s : BinaryState) (terms : Array Nat) (axis : Option Nat)
    (inRange : ∀ t ∈ terms.toList, ∀ j, s.coordinateIndex axis t = some j → j < s.pivots.size) :
    s.packColumn terms axis < 2 ^ s.pivots.size := by
  apply Nat.lt_pow_two_of_testBit
  intro j hj
  cases h : (s.packColumn terms axis).testBit j with
  | false => rfl
  | true =>
    obtain ⟨⟨t, ht, lookup⟩, _⟩ := (s.packColumn_testBit terms axis j).mp h
    exact (Nat.not_lt_of_ge hj (inRange t ht j lookup)).elim

/-- A successful lookup in the runtime table names a row carrying the requested mask. -/
theorem BinaryState.empty_lookup_sound (rows : Array Nat) {mask j : Nat}
    (h : (BinaryState.empty rows).indices[mask]? = some j) :
    j < rows.size ∧ rows[j]! = mask := by
  let step (table : Std.HashMap Nat Nat) (i : Nat) := table.insert rows[i]! i
  have fold (is : List Nat) (table : Std.HashMap Nat Nat) :
      (is.foldl step table)[mask]? = some j →
        table[mask]? = some j ∨ (j ∈ is ∧ rows[j]! = mask) := by
    induction is generalizing table with
    | nil => simp
    | cons i is ih =>
      intro lookup
      rcases ih (step table i) lookup with hit | ⟨hi, hm⟩
      · change (table.insert rows[i]! i)[mask]? = some j at hit
        simp only [Std.HashMap.getElem?_insert, beq_iff_eq] at hit
        split at hit
        · have e := Option.some.inj hit
          subst i
          exact Or.inr ⟨List.mem_cons_self .., by assumption⟩
        · exact Or.inl hit
      · exact Or.inr ⟨List.mem_cons_of_mem _ hi, hm⟩
  simp only [BinaryState.empty, ← Array.foldl_toList, Array.toList_range] at h
  have hit := fold (List.range rows.size) (Std.HashMap.emptyWithCapacity rows.size) h
  simpa only [Std.HashMap.getElem?_emptyWithCapacity, reduceCtorEq, false_or, List.mem_range] using hit

/-- With distinct row masks, the table is also complete for each row in the array. -/
theorem BinaryState.empty_lookup_complete (rows : Array Nat)
    (injective : Function.Injective (fun i : Fin rows.size => rows[i.val]!))
    (j : Fin rows.size) :
    (BinaryState.empty rows).indices[rows[j.val]!]? = some j.val := by
  let step (table : Std.HashMap Nat Nat) (i : Nat) := table.insert rows[i]! i
  have fold (is : List Nat) (table : Std.HashMap Nat Nat)
      (bounds : ∀ i ∈ is, i < rows.size)
      (present : j.val ∈ is ∨ table[rows[j.val]!]? = some j.val) :
      (is.foldl step table)[rows[j.val]!]? = some j.val := by
    induction is generalizing table with
    | nil => simpa using present
    | cons i is ih =>
      apply ih (step table i) (fun k hk => bounds k (List.mem_cons_of_mem _ hk))
      rcases present with hj | saved
      · rcases List.mem_cons.mp hj with equal | hm
        · right
          subst i
          exact Std.HashMap.getElem?_insert_self
        · exact Or.inl hm
      · right
        change (table.insert rows[i]! i)[rows[j.val]!]? = _
        simp only [Std.HashMap.getElem?_insert, beq_iff_eq]
        split
        · rename_i h
          have e : (⟨i, bounds i (List.mem_cons_self ..)⟩ : Fin rows.size) = j := injective h
          exact congrArg (fun k : Fin rows.size => some k.val) e
        · exact saved
  simp only [BinaryState.empty, ← Array.foldl_toList, Array.toList_range]
  exact fold _ _ (fun _ hi => List.mem_range.mp hi) (Or.inl (List.mem_range.mpr j.isLt))

/-- The selected-coordinate packing is exactly the projection onto the
supplied row enumeration. With no appended axis, a term is copied as is.
With an axis, terms containing it vanish and the others acquire that bit. -/
theorem BinaryState.packColumn_entry (s : BinaryState) (rows terms : Array Nat)
    (indices_eq : s.indices = (BinaryState.empty rows).indices)
    (size_eq : s.pivots.size = rows.size)
    (distinct : Function.Injective (fun i : Fin rows.size => rows[i.val]!))
    (axis : Option Nat) (j : Fin rows.size) :
    (s.packColumn terms axis).testBit j.val = true ↔
      ∃ t ∈ terms.toList, match axis with
      | none => t = rows[j.val]!
      | some a => t.testBit a = false ∧ t ||| (1 <<< a) = rows[j.val]! := by
  rw [s.packColumn_testBit, size_eq, and_iff_left (by have := j.isLt; omega)]
  have lookup (mask : Nat) :
      (BinaryState.empty rows).indices[mask]? = some j.val ↔ mask = rows[j.val]! := by
    refine ⟨fun h => (BinaryState.empty_lookup_sound rows h).2.symm, ?_⟩
    rintro rfl
    exact BinaryState.empty_lookup_complete rows distinct j
  apply exists_congr
  intro t
  cases axis with
  | none => simp [BinaryState.coordinateIndex, indices_eq, lookup]
  | some a =>
    cases ht : t.testBit a <;> simp [BinaryState.coordinateIndex, indices_eq, ht, lookup]

/-- The runtime row table prevents spurious bits outside the declared rows. -/
theorem BinaryState.packColumn_lt_of_layout (s : BinaryState) (rows terms : Array Nat)
    (indices_eq : s.indices = (BinaryState.empty rows).indices)
    (size_eq : s.pivots.size = rows.size) (axis : Option Nat) :
    s.packColumn terms axis < 2 ^ rows.size := by
  rw [← size_eq]
  apply s.packColumn_lt
  intro t _ j lookup
  rw [size_eq]
  cases axis with
  | none =>
    have hit : (BinaryState.empty rows).indices[t]? = some j := by
      simpa only [BinaryState.coordinateIndex, indices_eq] using lookup
    exact (BinaryState.empty_lookup_sound rows hit).1
  | some a =>
    by_cases included : t.testBit a = true
    · simp [BinaryState.coordinateIndex, included] at lookup
    · have hit : (BinaryState.empty rows).indices[t ||| (1 <<< a)]? = some j := by
        simpa [BinaryState.coordinateIndex, included, indices_eq] using lookup
      exact (BinaryState.empty_lookup_sound rows hit).1

@[simp] theorem BinaryState.insertPacked_indices (s : BinaryState) (x : Nat) :
    (s.insertPacked x).indices = s.indices := by
  unfold BinaryState.insertPacked
  split <;> rfl

@[simp] theorem BinaryState.insertPacked_size (s : BinaryState) (x : Nat) :
    (s.insertPacked x).pivots.size = s.pivots.size := by
  unfold BinaryState.insertPacked
  split
  · rfl
  · exact Array.size_set! ..

@[simp] theorem BinaryState.push_indices (s : BinaryState) (target : Nat)
    (terms : Array Nat) (axis : Option Nat) :
    (s.push target terms axis).indices = s.indices := by
  unfold BinaryState.push
  split <;> simp

@[simp] theorem BinaryState.push_size (s : BinaryState) (target : Nat)
    (terms : Array Nat) (axis : Option Nat) :
    (s.push target terms axis).pivots.size = s.pivots.size := by
  unfold BinaryState.push
  split <;> simp

/-- Active leading-bit positions of a packed pivot table. -/
def occupied (pivots : Array Nat) : Finset Nat :=
  (Finset.range pivots.size).filter (fun i => pivots[i]! ≠ 0)

/-- Every active column is indexed by its leading bit and belongs to the input span. -/
def ValidPivots {n : Nat} (pivots : Array Nat) (S : Submodule (ZMod 2) (Fin n → ZMod 2)) : Prop :=
  ∀ i ∈ occupied pivots, pivots[i]!.log2 = i ∧ decodeBinary n pivots[i]! ∈ S

/-- A successful reduction produces a nonzero column in the input span with a fresh leading bit. -/
theorem findPackedPivot_sound {n : Nat} (pivots : Array Nat)
    (S : Submodule (ZMod 2) (Fin n → ZMod 2))
    (valid : ValidPivots pivots S) {fuel x p y : Nat}
    (width : x < 2 ^ pivots.size) (hx : decodeBinary n x ∈ S)
    (result : findPackedPivot pivots fuel x = some (p, y)) :
    p < pivots.size ∧ pivots[p]! = 0 ∧ y ≠ 0 ∧ y.log2 = p ∧
      decodeBinary n y ∈ S := by
  induction fuel generalizing x with
  | zero => simp [findPackedPivot] at result
  | succ fuel ih =>
    by_cases hz : x = 0
    · simp [findPackedPivot, hz] at result
    have hp := (Nat.log2_lt hz).2 width
    by_cases hold : pivots[x.log2]! = 0
    · simp [findPackedPivot, hz, hold] at result
      obtain ⟨rfl, rfl⟩ := result
      exact ⟨hp, hold, hz, rfl, hx⟩
    · have hmem : x.log2 ∈ occupied pivots := by
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp, hold⟩
      obtain ⟨leading, mem⟩ := valid _ hmem
      have bound := (Nat.log2_lt hold).1 (leading ▸ hp)
      have nextWidth : (x ^^^ pivots[x.log2]!) < 2 ^ pivots.size :=
        Nat.xor_lt_two_pow width bound
      have nextMem : decodeBinary n (x ^^^ pivots[x.log2]!) ∈ S := by
        rw [decodeBinary_xor]
        exact S.add_mem hx mem
      exact ih nextWidth nextMem (by simpa [findPackedPivot, hz, hold] using result)

theorem occupied_set (pivots : Array Nat) {p y : Nat}
    (hp : p < pivots.size) (hy : y ≠ 0) :
    occupied (pivots.set! p y) = insert p (occupied pivots) := by
  ext i
  by_cases hi : i = p
  · subst i
    simp only [occupied, Finset.mem_filter, Finset.mem_range, Array.size_set!,
      Array.getElem!_set!_self _ _ _ hp, hp, true_and, Finset.mem_insert, true_or]
    exact iff_true_intro hy
  · simp only [occupied, Finset.mem_filter, Finset.mem_range, Array.size_set!,
      Array.getElem!_set!_ne _ _ _ _ (Ne.symm hi), Finset.mem_insert, hi, false_or]

/-- The arithmetic state records a family of distinct leading-bit pivots in the span. -/
structure BinaryState.SoundAt {n : Nat} (s : BinaryState)
    (S : Submodule (ZMod 2) (Fin n → ZMod 2)) : Prop where
  size_eq : s.pivots.size = n
  rank_eq : s.rank = (occupied s.pivots).card
  valid : ValidPivots s.pivots S

theorem BinaryState.insertPacked_sound {n : Nat} {s : BinaryState}
    {S : Submodule (ZMod 2) (Fin n → ZMod 2)} (h : s.SoundAt S)
    {x : Nat} (width : x < 2 ^ n) (hx : decodeBinary n x ∈ S) :
    (s.insertPacked x).SoundAt S := by
  unfold BinaryState.insertPacked
  split
  · exact h
  · rename_i p y hstep
    have hw : x < 2 ^ s.pivots.size := h.size_eq ▸ width
    obtain ⟨hp, old, hy, leading, mem⟩ := findPackedPivot_sound _ _ h.valid hw hx hstep
    have hs := occupied_set s.pivots hp hy
    refine ⟨(Array.size_set! ..).trans h.size_eq, ?_, ?_⟩
    · change s.rank + 1 = (occupied (s.pivots.set! p y)).card
      rw [h.rank_eq, hs, Finset.card_insert_of_notMem]
      intro hm
      exact (Finset.mem_filter.mp hm).2 old
    · intro i hi
      change i ∈ occupied (s.pivots.set! p y) at hi
      change (s.pivots.set! p y)[i]!.log2 = i ∧ decodeBinary n (s.pivots.set! p y)[i]! ∈ S
      rw [hs, Finset.mem_insert] at hi
      rcases hi with rfl | hi
      · rw [Array.getElem!_set!_self _ _ _ hp]
        exact ⟨leading, mem⟩
      · have ne : p ≠ i := by
          rintro rfl
          exact (Finset.mem_filter.mp hi).2 old
        rw [Array.getElem!_set!_ne _ _ _ _ ne]
        exact h.valid _ hi

/-- The runtime push preserves the invariant as soon as its packed column
has the required width and belongs to the matrix's column span. -/
theorem BinaryState.push_sound {n : Nat} {s : BinaryState}
    {S : Submodule (ZMod 2) (Fin n → ZMod 2)} (h : s.SoundAt S)
    (target : Nat) (terms : Array Nat) (axis : Option Nat)
    (column : s.rank < target → s.packColumn terms axis < 2 ^ n ∧
      decodeBinary n (s.packColumn terms axis) ∈ S) :
    (s.push target terms axis).SoundAt S := by
  let next := { s with count := s.count + 1 }
  have hn : next.SoundAt S := ⟨h.size_eq, h.rank_eq, h.valid⟩
  by_cases done : target ≤ s.rank
  · simpa only [BinaryState.push, ite_eq_left done] using hn
  · rw [BinaryState.push, ite_eq_right done]
    obtain ⟨width, mem⟩ := column (Nat.lt_of_not_ge done)
    exact BinaryState.insertPacked_sound hn width mem

/-- Distinct leading bits give an upper triangular minor with diagonal one. -/
theorem BinaryState.SoundAt.rank_le {n : Nat} {s : BinaryState}
    {S : Submodule (ZMod 2) (Fin n → ZMod 2)} (h : s.SoundAt S) :
    s.rank ≤ Module.finrank (ZMod 2) S := by
  classical
  let I := {i // i ∈ occupied s.pivots}
  let axis (i : I) : Fin n :=
    ⟨i.val, h.size_eq ▸ Finset.mem_range.mp (Finset.mem_filter.mp i.property).1⟩
  let v (i : I) := decodeBinary n s.pivots[i.val]!
  let A : Matrix I I (ZMod 2) := fun i j => v j (axis i)
  have diagonal (i : I) : A i i = 1 := by
    obtain ⟨leading, _⟩ := h.valid _ i.property
    have hn := (Finset.mem_filter.mp i.property).2
    change bitValue (s.pivots[i.val]!.testBit i.val) = 1
    exact (congrArg (fun j => bitValue (s.pivots[i.val]!.testBit j)) leading.symm).trans
      (congrArg bitValue (Nat.testBit_log2 hn))
  have upper : A.IsUpperTriangular := by
    intro i j hij
    change j.val < i.val at hij
    have leading := (h.valid _ j.property).1
    have hn := (Finset.mem_filter.mp j.property).2
    have hb := Nat.testBit_lt_two_pow ((Nat.log2_lt hn).1 (leading ▸ hij))
    simp [A, v, axis, decodeBinary, hb, bitValue]
  have det : A.det ≠ 0 := by
    simp [Matrix.det_of_isUpperTriangular upper, diagonal]
  let restrict : (Fin n → ZMod 2) →ₗ[ZMod 2] (I → ZMod 2) :=
    LinearMap.funLeft (ZMod 2) (ZMod 2) axis
  have independent : LinearIndependent (ZMod 2) v :=
    LinearIndependent.of_comp restrict (Matrix.linearIndependent_cols_of_det_ne_zero det)
  have included : Submodule.span (ZMod 2) (Set.range v) ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact (h.valid _ i.property).2
  have lower := Submodule.finrank_mono included
  rw [finrank_span_eq_card independent] at lower
  simpa [I, h.rank_eq] using lower

theorem BinaryState.empty_soundAt (rows : Array Nat)
    (S : Submodule (ZMod 2) (Fin rows.size → ZMod 2)) : (BinaryState.empty rows).SoundAt S := by
  have he : occupied (Array.replicate rows.size (0 : Nat)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hlt : i < rows.size := by
      simpa only [Array.size_replicate] using Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hn := (Finset.mem_filter.mp hi).2
    exact hn (by simp [hlt])
  refine ⟨by simp [BinaryState.empty], ?_, ?_⟩
  · change 0 = (occupied (Array.replicate rows.size (0 : Nat))).card
    rw [he, Finset.card_empty]
  · intro i hi
    change i ∈ occupied (Array.replicate rows.size (0 : Nat)) at hi
    rw [he] at hi
    exact (Finset.notMem_empty i hi).elim

theorem BinaryState.foldl_insertPacked_sound {n : Nat} {s : BinaryState}
    {S : Submodule (ZMod 2) (Fin n → ZMod 2)} (h : s.SoundAt S)
    (xs : List Nat) (columns : ∀ x ∈ xs, x < 2 ^ n ∧ decodeBinary n x ∈ S) :
    (xs.foldl BinaryState.insertPacked s).SoundAt S := by
  induction xs generalizing s with
  | nil => exact h
  | cons x xs ih =>
    obtain ⟨width, mem⟩ := columns x (by simp)
    exact ih (BinaryState.insertPacked_sound h width mem) fun y hy => columns y (List.mem_cons_of_mem _ hy)

/-- If packed inputs decode to the columns of a particular matrix, the runtime
pivot count is a lower bound for that matrix's rank over the binary field. -/
theorem packed_elimination_rank_le {m n : Nat} (rows : Array Nat) (hr : rows.size = m)
    (A : Matrix (Fin m) (Fin n) ℤ) (xs : List Nat) (hlen : xs.length = n)
    (width : ∀ x ∈ xs, x < 2 ^ m)
    (entries : ∀ (i : Fin m) (j : Fin n),
      decodeBinary m (xs[j.val]'(by simp [hlen])) i = (A i j : ZMod 2)) :
    (xs.foldl BinaryState.insertPacked (BinaryState.empty rows)).rank ≤
      (A.map (Int.castRingHom (ZMod 2))).rank := by
  subst m
  let S := columnSpan (xs.map (decodeBinary rows.size))
  have hs : (BinaryState.empty rows).SoundAt S := BinaryState.empty_soundAt rows S
  have sound := BinaryState.foldl_insertPacked_sound hs xs (fun x hx =>
    ⟨width x hx, Submodule.subset_span (List.mem_map.mpr ⟨x, hx, rfl⟩)⟩)
  rw [Matrix.rank_eq_finrank_span_cols, ← columnSpan_decoded_eq hlen entries]
  exact sound.rank_le

end
end BDD.NumericalReplay
