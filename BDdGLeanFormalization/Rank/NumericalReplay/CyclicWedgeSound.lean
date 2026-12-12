module

public import BDdGLeanFormalization.Rank.NumericalReplay.CyclicWedge
public import BDdGLeanFormalization.Rank.NumericalReplay.PrimeSound
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

namespace BDD.NumericalReplay

open NestedPilot

@[expose] public section

/-- The selected square minor, with frame vectors as rows. -/
def wedgeMinor (e : Exterior) (p : Nat) (frame : Graph) (d i : Nat) :
    Matrix (Fin d) (Fin d) (ZMod p) :=
  Matrix.of fun a b => ((frame[a.val]!)[(termAt e d i b.val).axis]! : ZMod p)

private theorem atRange {n : Nat} {f : Nat → Bool}
    (checked : (Array.range n).all f = true) (i : Nat) (hi : i < n) :
    f i = true := by
  rw [← Array.all_toList, List.all_eq_true] at checked
  exact checked i (by simpa only [Array.toList_range, List.mem_range] using hi)

theorem checkParents_sound {e : Exterior} {k d i : Nat}
    (ok : checkParents e k = true) (hd : d < k) (hi : i < levelSize e (d+1))
    (j : Fin (d+1)) (p : Nat) (frame : Graph) :
    let t := termAt e (d+1) i j.val
    t.parent < levelSize e d ∧ t.negative = ((d+j.val)%2 == 1) ∧
      wedgeMinor e p frame d t.parent =
        (wedgeMinor e p frame (d+1) i).submatrix (Fin.last d).succAbove j.succAbove := by
  unfold checkParents at ok
  have r := atRange (Bool.and_eq_true_iff.mp ok).2 d hd
  have h := atRange (atRange r i hi) j.val j.isLt
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  refine ⟨h.1.1, h.1.2, ?_⟩
  ext a b
  have hb := atRange h.2 b.val b.isLt
  have eq := beq_iff_eq.mp hb
  have skip : (j.succAbove b).val = if b.val < j.val then b.val else b.val+1 := by
    split
    · rename_i hlt
      rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; rfl
    · rename_i hge
      rw [Fin.succAbove_of_le_castSucc _ _ (Nat.le_of_not_gt hge)]; rfl
  simp only [Matrix.submatrix_apply, Fin.succAbove_last_apply, wedgeMinor,
    Matrix.of_apply, Fin.val_castSucc, skip, eq]

private theorem sumTerms_cast (p : Nat) (f : Nat → Nat) (d : Nat) :
    (sumTerms f d : ZMod p) = ∑ j : Fin d, (f j.val : ZMod p) := by
  induction d with
  | zero => simp [sumTerms]
  | succ d ih => rw [sumTerms, Nat.cast_add, ih, Fin.sum_univ_castSucc]; rfl

private theorem signed_cast {p : Nat} (hp : 0 < p) (a b m : Nat) :
    ((if m%2 == 1 then p-(a*b)%p else (a*b)%p : Nat) : ZMod p) =
      (-1)^m * (a : ZMod p) * (b : ZMod p) := by
  have s : (-1 : ZMod p)^m = (-1)^(m%2) := by
    conv_lhs => rw [← Nat.mod_add_div m 2, pow_add, pow_mul]
    simp
  rw [s]
  rcases Nat.mod_two_eq_zero_or_one m with h|h
  · simp [h, ZMod.natCast_mod]
  · simp [h, Nat.cast_sub (Nat.mod_lt (a*b) hp).le, ZMod.natCast_mod]

theorem wedgePrefix_sound {e : Exterior} {k p : Nat}
    (ok : checkParents e k = true) (hp : 1 < p) (bound : p < 2^32)
    (frame : Graph) (d : Nat) (hd : d ≤ k) :
    Canonical p (levelSize e d) (wedgePrefix e p frame d) ∧
    ∀ i < levelSize e d, ((wedgePrefix e p frame d)[i]!.toNat : ZMod p) =
      (wedgeMinor e p frame d i).det := by
  induction d with
  | zero =>
    simp [Canonical, levelSize, wedgePrefix, hp]
  | succ d ih =>
    have prev := (ih (by omega)).2
    have pos : 0 < p := by omega
    let f (i j : Nat) :=
      let t := termAt e (d+1) i j
      let v := ((frame[d]!)[t.axis]! * (wedgePrefix e p frame d)[t.parent]!.toNat)%p
      if t.negative then p-v else v
    have coord (i : Nat) (hi : i < levelSize e (d+1)) :
        (wedgePrefix e p frame (d+1))[i]!.toNat = sumTerms (f i) (d+1)%p := by
      rw [wedgePrefix, getElem!_pos _ _ (by simpa using hi), Array.getElem_ofFn]
      change (sumTerms (f i) (d+1)%p).toUInt32.toNat = _
      simp
      exact (Nat.mod_lt _ pos).trans bound
    refine ⟨⟨by simp [wedgePrefix], fun i hi => by rw [coord i hi]; exact Nat.mod_lt _ pos⟩, ?_⟩
    intro i hi
    rw [coord i hi, ZMod.natCast_mod, sumTerms_cast, Matrix.det_succ_row _ (Fin.last d)]
    apply Finset.sum_congr rfl
    intro j _
    obtain ⟨par, sign, minor⟩ := checkParents_sound ok hd hi j p frame
    dsimp only [f]
    rw [sign, signed_cast pos, prev _ par, minor]
    rfl

end
end BDD.NumericalReplay
