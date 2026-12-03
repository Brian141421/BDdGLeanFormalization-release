import BDdGLeanFormalization.Rank.NestedPilot.Compute
import Init.Data.UInt.Bitwise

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
