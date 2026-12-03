module

public import BDdGLeanFormalization.Rank.Lifting
public import BDdGLeanFormalization.Rank.Elimination
import Mathlib.Tactic

/-! # Packed binary dot products and left-inverse certificates -/

open Matrix

namespace RankCertificate

@[expose] public section

/-- Parity of the first `n` bits. Padding bits past the row count are ignored. -/
def bitParity : ℕ → ℕ → Bool
  | 0, _ => false
  | n+1, x => bitParity n x ^^ x.testBit n

def binaryDot (n a b : ℕ) : Bool := bitParity n (a &&& b)

def bitValue (b : Bool) : ZMod 2 := if b then 1 else 0

theorem bitValue_xor (a b : Bool) :
    bitValue (a ^^ b) = bitValue a + bitValue b := by
  cases a <;> cases b <;> decide

theorem bitValue_and (a b : Bool) :
    bitValue (a && b) = bitValue a * bitValue b := by
  cases a <;> cases b <;> decide

theorem bitParity_spec (n a : ℕ) :
    bitValue (bitParity n a) = ∑ i : Fin n, bitValue (a.testBit i.val) := by
  induction n with
  | zero => simp [bitParity, bitValue]
  | succ n ih => rw [bitParity, bitValue_xor, ih, Fin.sum_univ_castSucc]; rfl

theorem binaryDot_spec (n a b : ℕ) :
    bitValue (binaryDot n a b) =
      ∑ i : Fin n, bitValue (a.testBit i.val) * bitValue (b.testBit i.val) := by
  simp [binaryDot, bitParity_spec, bitValue_and]

/-- A packed binary left inverse certifies every column, with no reliance on
the algorithm that found the inverse. -/
theorem rank_eq_width_of_binaryDot {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (columns inverseRows : Fin n → ℕ)
    (hcolumns : ∀ (i : Fin m) (j : Fin n), bitValue ((columns j).testBit i.val) =
      (A i j : ZMod 2))
    (h : ∀ i j : Fin n, binaryDot m (inverseRows i) (columns j) = decide (i=j)) :
    (A.map (Int.castRingHom (ZMod 2))).rank = n := by
  let B : Matrix (Fin n) (Fin m) (ZMod 2) := fun i j => bitValue ((inverseRows i).testBit j.val)
  have hB : B * A.map (Int.castRingHom (ZMod 2)) = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    change (∑ k : Fin m, bitValue ((inverseRows i).testBit k.val) * (A k j : ZMod 2)) =
      (if i=j then 1 else 0)
    simp_rw [← hcolumns]
    rw [← binaryDot_spec, h]
    by_cases h' : i=j <;> simp [bitValue,h']
  have hlo := Matrix.rank_mul_le_right B (A.map (Int.castRingHom (ZMod 2)))
  rw [hB, Matrix.rank_one, Fintype.card_fin] at hlo
  exact le_antisymm (by simpa using Matrix.rank_le_card_width (A.map (Int.castRingHom (ZMod 2)))) hlo

theorem rank_charZero_of_binaryDot {K : Type*} [Field K] [CharZero K] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (columns inverseRows : Fin n → ℕ)
    (hcolumns : ∀ (i : Fin m) (j : Fin n), bitValue ((columns j).testBit i.val) =
      (A i j : ZMod 2))
    (h : ∀ i j : Fin n, binaryDot m (inverseRows i) (columns j) = decide (i=j)) :
    (A.map (Int.castRingHom K)).rank = n := by
  have hlo := rank_zmod_le_charZero (L := K) A 2
  rw [rank_eq_width_of_binaryDot A columns inverseRows hcolumns h] at hlo
  exact le_antisymm (by simpa using Matrix.rank_le_card_width (A.map (Int.castRingHom K))) hlo

/-- Mask arithmetic performs binary elimination on a column list. Each pivotal
reduction is one arbitrary-width XOR. Bits beyond the declared rows are ignored. -/
def binaryRankAux (n : ℕ) : ℕ → List ℕ → ℕ
  | 0, _ | _+1, [] => 0
  | fuel+1, a :: as =>
    match (List.finRange n).find? (fun i => a.testBit i.val) with
    | none => binaryRankAux n fuel as
    | some i =>
      1 + binaryRankAux n fuel (as.map fun b => if b.testBit i.val then b ^^^ a else b)

def binaryRank (n : ℕ) (xs : Array ℕ) : ℕ :=
  binaryRankAux n xs.size xs.toList

def decodeBinary (n : ℕ) (a : ℕ) : Fin n → ZMod 2 :=
  fun i => bitValue (a.testBit i.val)

private theorem clear_decodeBinary {n : ℕ} (i : Fin n) {a : ℕ} (ha : a.testBit i.val = true)
    (b : ℕ) :
    clear (decodeBinary n a) i (decodeBinary n b) =
      decodeBinary n (if b.testBit i.val then b ^^^ a else b) := by
  funext j
  rw [clear_apply]
  by_cases hb : b.testBit i.val = true
  · simp [decodeBinary, bitValue, ha, hb, Nat.testBit_xor]
    cases b.testBit j.val <;> cases a.testBit j.val <;> decide
  · simp [decodeBinary, bitValue, ha, hb]

theorem binaryRankAux_refines (n fuel : ℕ) (xs : List ℕ) :
    binaryRankAux n fuel xs =
      (eliminateAux (List.finRange n) fuel (xs.map (decodeBinary n))).pivots.length := by
  induction fuel generalizing xs with
  | zero => rfl
  | succ fuel ih =>
    cases xs with
    | nil => rfl
    | cons a xs =>
      have he : (fun p : Fin n => decide (decodeBinary n a p ≠ 0)) = fun p => a.testBit p.val := by
        funext j
        cases h : a.testBit j.val <;> simp [decodeBinary, bitValue, h]
      rw [binaryRankAux, List.map_cons, eliminateAux, he]
      cases hf : (List.finRange n).find? (fun i => a.testBit i.val) with
      | none =>
        simpa only using ih xs
      | some i =>
        have hi := List.find?_some hf
        have hm : (xs.map (decodeBinary n)).map (clear (decodeBinary n a) i) =
            ((xs.map fun b => if b.testBit i.val then b ^^^ a else b)).map (decodeBinary n) := by
          simp only [List.map_map]
          exact congrArg (fun f => xs.map f) (funext (clear_decodeBinary i hi))
        change _ = (i :: (eliminateAux (List.finRange n) fuel
          ((xs.map (decodeBinary n)).map (clear (decodeBinary n a) i))).pivots).length
        rw [hm, List.length_cons, ← ih, Nat.add_comm]

/-- Exact rank of packed binary columns. This theorem justifies using the
eliminator in place of a left inverse on concrete finite certificates. -/
theorem binaryRank_sound (n : ℕ) (xs : Array ℕ) :
    binaryRank n xs =
      Module.finrank (ZMod 2) (columnSpan (xs.toList.map (decodeBinary n))) := by
  rw [binaryRank, binaryRankAux_refines]
  exact (eliminateAux_sound (List.finRange n) (fun _ => by simp) _
    (xs.toList.map (decodeBinary n)) (by simp)).rank_eq


end

end RankCertificate
