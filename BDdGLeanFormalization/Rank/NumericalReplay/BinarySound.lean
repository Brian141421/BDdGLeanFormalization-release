module

public import BDdGLeanFormalization.Rank.NumericalReplay.Binary
public import BDdGLeanFormalization.Rank.BinaryChunks
import Mathlib.LinearAlgebra.Matrix.Block

namespace BDD.NumericalReplay

@[expose] public section

open RankCertificate

theorem decodeBinary_xor (n x y : Nat) :
    decodeBinary n (x ^^^ y) = decodeBinary n x + decodeBinary n y := by
  funext i
  exact (congrArg bitValue (Nat.testBit_xor x y i.val)).trans
    (bitValue_xor _ _)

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
