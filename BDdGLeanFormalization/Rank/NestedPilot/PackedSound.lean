import BDdGLeanFormalization.Rank.NestedPilot.Compute
import Init.Data.UInt.Bitwise
import Init.Data.Array.Lemmas

namespace BDD.NestedPilot

private def trit (one two : Bool) : Nat := if one then 1 else if two then 2 else 0

/-- At every live bit, the two word operations preserve disjointness and
encode addition in the three-element field. -/
theorem packed_add_sound (a b c d : UInt32) (i : Nat) (hi : i < 32)
    (hab : (a.toBitVec.getLsbD i && b.toBitVec.getLsbD i) = false)
    (hcd : (c.toBitVec.getLsbD i && d.toBitVec.getLsbD i) = false) :
    let one := (addOne a b c d).toBitVec.getLsbD i
    let two := (addTwo a b c d).toBitVec.getLsbD i
    (one && two) = false ∧
      trit one two = (trit (a.toBitVec.getLsbD i) (b.toBitVec.getLsbD i) +
        trit (c.toBitVec.getLsbD i) (d.toBitVec.getLsbD i)) % 3 := by
  simp only [addOne, addTwo, UInt32.toBitVec_or, UInt32.toBitVec_and, UInt32.toBitVec_not,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases ha : a.toBitVec.getLsbD i <;> cases hb : b.toBitVec.getLsbD i <;>
    cases hc : c.toBitVec.getLsbD i <;> cases hd : d.toBitVec.getLsbD i <;>
    simp_all [trit]

/-- Swapping the pivot's two planes implements its additive inverse. -/
theorem packed_sub_sound (a b c d : UInt32) (i : Nat) (hi : i < 32)
    (hab : (a.toBitVec.getLsbD i && b.toBitVec.getLsbD i) = false)
    (hcd : (c.toBitVec.getLsbD i && d.toBitVec.getLsbD i) = false) :
    let one := (addOne a b d c).toBitVec.getLsbD i
    let two := (addTwo a b d c).toBitVec.getLsbD i
    (one && two) = false ∧
      trit one two = (trit (a.toBitVec.getLsbD i) (b.toBitVec.getLsbD i) + 3 -
        trit (c.toBitVec.getLsbD i) (d.toBitVec.getLsbD i)) % 3 := by
  have hdc : (d.toBitVec.getLsbD i && c.toBitVec.getLsbD i) = false := by
    rwa [Bool.and_comm]
  obtain ⟨hd,hs⟩ := packed_add_sound a b d c i hi hab hdc
  refine ⟨hd,hs.trans ?_⟩
  cases hc : c.toBitVec.getLsbD i <;> cases he : d.toBitVec.getLsbD i <;>
    cases ha : a.toBitVec.getLsbD i <;> cases hb : b.toBitVec.getLsbD i <;>
    simp_all [trit]

theorem clearWords_size (pivot x : Array UInt32) (swap : Bool) (start count : Nat) :
    (clearWords pivot swap start count x).size = x.size := by
  induction count generalizing start x with
  | zero => rfl
  | succ count ih =>
    simp only [clearWords]
    split <;> try rfl
    split <;> try rfl
    rw [ih]
    simp

/-- Elimination using a later pivot leaves all earlier words fixed. -/
theorem clearWords_before (pivot x : Array UInt32) (swap : Bool) (start count j : Nat)
    (hj : j < start) :
    (clearWords pivot swap start count x)[j]? = x[j]? := by
  induction count generalizing start x with
  | zero => rfl
  | succ count ih =>
    simp only [clearWords]
    split <;> try rfl
    split <;> try rfl
    rw [ih _ _ (by omega)]
    simp [show start ≠ j by omega, show start+1 ≠ j by omega]

/-- The loop preserves words past the end of its update range. -/
theorem clearWords_after (pivot x : Array UInt32) (swap : Bool) (start count j : Nat)
    (hj : start+2*count ≤ j) :
    (clearWords pivot swap start count x)[j]? = x[j]? := by
  induction count generalizing start x with
  | zero => rfl
  | succ count ih =>
    simp only [clearWords]
    split <;> try rfl
    split <;> try rfl
    rw [ih _ _ (by omega)]
    simp [show start ≠ j by omega, show start+1 ≠ j by omega]

/-- The first pair written by the loop is exactly the packed word update. -/
theorem clearWords_head (pivot x : Array UInt32) (swap : Bool) (start count : Nat)
    (hx : start+1 < x.size) (hp : start+1 < pivot.size) :
    let a := x[start]'(by omega)
    let b := x[start+1]'hx
    let c := pivot[start]'(by omega)
    let d := pivot[start+1]'hp
    (clearWords pivot swap start (count+1) x)[start]? =
      some (if swap then addOne a b d c else addOne a b c d) ∧
    (clearWords pivot swap start (count+1) x)[start+1]? =
      some (if swap then addTwo a b d c else addTwo a b c d) := by
  dsimp only
  simp only [clearWords, hx, hp, dite_true]
  rw [clearWords_before _ _ _ _ _ start (by omega),
    clearWords_before _ _ _ _ _ (start+1) (by omega)]
  simp

/-- Each pair in the cleared suffix is updated from its original two
words and the corresponding words of the pivot. -/
theorem clearWords_pair (pivot x : Array UInt32) (swap : Bool) (start count pair : Nat)
    (hj : pair < count) (hx : start+2*count ≤ x.size) (hp : start+2*count ≤ pivot.size) :
    let i := start+2*pair
    let a := x[i]'(by dsimp [i]; omega)
    let b := x[i+1]'(by dsimp [i]; omega)
    let c := pivot[i]'(by dsimp [i]; omega)
    let d := pivot[i+1]'(by dsimp [i]; omega)
    (clearWords pivot swap start count x)[i]? =
      some (if swap then addOne a b d c else addOne a b c d) ∧
    (clearWords pivot swap start count x)[i+1]? =
      some (if swap then addTwo a b d c else addTwo a b c d) := by
  induction count generalizing x start pair with
  | zero => omega
  | succ count ih =>
    have h₁ : start+1 < x.size := by omega
    have h₂ : start+1 < pivot.size := by omega
    cases pair with
    | zero => simpa using clearWords_head pivot x swap start count h₁ h₂
    | succ pair =>
      let a := x[start]'(by omega)
      let b := x[start+1]'h₁
      let c := pivot[start]'(by omega)
      let d := pivot[start+1]'h₂
      let y := x.set start (if swap then addOne a b d c else addOne a b c d) (by omega)
      let z := y.set (start+1) (if swap then addTwo a b d c else addTwo a b c d) (by simpa [y])
      have hz : z.size = x.size := by simp [z, y]
      have h := ih z (start+2) pair (by omega) (by rw [hz]; omega) (by omega)
      have hi : start + 2 * (pair + 1) = start + 2 + 2 * pair := by omega
      simp only [clearWords, h₁, h₂, dite_true, hi]
      have ha : z[start+2+2*pair]'(by rw [hz]; omega) =
          x[start+2+2*pair]'(by omega) := by
        simp only [z, y, Array.getElem_set, ite_eq_right (show start+1 ≠ start+2+2*pair by omega),
          ite_eq_right (show start ≠ start+2+2*pair by omega)]
      have hb : z[start+2+2*pair+1]'(by rw [hz]; omega) =
          x[start+2+2*pair+1]'(by omega) := by
        simp only [z, y, Array.getElem_set, ite_eq_right (show start+1 ≠ start+2+2*pair+1 by omega),
          ite_eq_right (show start ≠ start+2+2*pair+1 by omega)]
      simpa only [ha, hb] using h

/-- A closed regression covering pivot clearing and quotient compaction on
both sides of a word boundary. -/
theorem word_boundaries : checkWordBoundaries = true := by
  decide +kernel

private def tiny : Input := ⟨2, 4, 2, #[0,1,0,1],
  #[⟨1, #[#[1,0,0,0], #[0,1,0,0]]⟩, ⟨1, #[#[1,0,1,0], #[0,1,0,1]]⟩]⟩

/-- Kernel evaluation of both critical checkpoints, including a skipped
nontrivial group and a dependent final orbit. -/
theorem tiny_checkpoints :
    (match check tiny with
    | .ok result => result == ⟨1,5,2,6⟩
    | .error _ => false) = true := by
  decide +kernel

end BDD.NestedPilot
