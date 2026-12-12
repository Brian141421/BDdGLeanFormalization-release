module

public import BDdGLeanFormalization.GeneralDegree.ArchivedMatrices.CyclicInputSound
public import BDdGLeanFormalization.Rank.NumericalReplay.CyclicWedgeSound
public import BDdGLeanFormalization.Rank.NumericalReplay.BinaryWedgeSound
import Mathlib.Tactic

namespace BDD.GeneralDegree.ArchivedMatrices

@[expose] public section

open BDD.NumericalReplay BDD.NestedPilot Set

theorem replay_choose_eq (n k : Nat) : choose n k = n.choose k := by
  induction k with
  | zero => simp [choose]
  | succ k ih =>
    simp [choose, ← List.range_eq_range', List.range_succ] at ih ⊢
    rw [ih, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (by omega)]

private theorem sumTerms_eq (f : Nat → Nat) (k : Nat) :
    sumTerms f k = ∑ j : Fin k, f j.val := by
  induction k with
  | zero => simp [sumTerms]
  | succ k ih => rw [sumTerms, ih, Fin.sum_univ_castSucc]; rfl

private theorem strictCodes {m : Nat} (f : Nat → Nat)
    (step : ∀ i, i+1 < m → f i < f (i+1)) :
    StrictMono (fun i : Fin m => f i.val) := by
  cases m with
  | zero => exact fun i => Fin.elim0 i
  | succ m => exact Fin.strictMono_iff_lt_succ.mpr fun i => step i.val (by omega)

variable {e : Exterior} {q h : Nat} {weights : Array Nat}

/-- Every top row occurs exactly once and has the archived character.
The proof only needs the checked coordinates, regardless of how the
generator enumerated the lower levels. -/
theorem checkExteriorRows_layout {code : Nat → Nat}
    (checked : checkExteriorRows e (q+1+h) (q+1) (choose (q+1+h) (q+1)) code = true) :
    ∃ label : Fin (levelSize e (q+1)) ≃ powersetCard (Fin (q+1+h)) (q+1), ∀ i,
      (∀ j : Fin (q+1), (termAt e (q+1) i.val j.val).axis =
        (powersetCard.ofFinEmbEquiv.symm (label i) j).val) ∧
      e.characters[i.val]! = code i.val := by
  simp only [checkExteriorRows, replay_choose_eq, Bool.and_eq_true, beq_iff_eq,
    ← Array.all_toList, Array.toList_range, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨size,_⟩, rows⟩ := checked
  let axis (i : Fin (levelSize e (q+1))) (j : Fin (q+1)) : Fin (q+1+h) :=
    ⟨(termAt e (q+1) i.val j.val).axis, ((rows i.val i.isLt).1.1 j.val j.isLt).1⟩
  have increasing (i) : StrictMono (axis i) := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro j
    exact (((rows i.val i.isLt).1.1 j.val (by omega)).2.resolve_left (by omega))
  let label (i) := powersetCard.ofFinEmbEquiv (OrderEmbedding.ofStrictMono (axis i) (increasing i))
  have axes (i j) : powersetCard.ofFinEmbEquiv.symm (label i) j = axis i j := by
    simp [label]
  have codes := strictCodes (m := levelSize e (q+1)) (supportCode e (q+1))
    (fun i hi => (rows i (by omega)).1.2.resolve_left (by omega))
  have inj : Function.Injective label := by
    intro i j eq
    apply codes.injective
    simp only [supportCode, sumTerms_eq]
    apply Finset.sum_congr rfl
    intro b _
    change 2^(axis i b).val = 2^(axis j b).val
    rw [← axes, ← axes j, eq]
  have bij : Function.Bijective label := by
    apply (Fintype.bijective_iff_injective_and_card label).mpr
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, powersetCard.card, Nat.card_fin]
    exact ⟨inj, size⟩
  refine ⟨Equiv.ofBijective label bij, fun i => ⟨fun j => ?_, ?_⟩⟩
  · exact congrArg Fin.val (axes i j).symm
  · exact (rows i.val i.isLt).2

theorem checkCyclicRows_layout
    (checked : checkCyclicRows e (q+1+h) (q+1) (choose (q+1+h) (q+1)) weights = true)
    (w : Fin (q+1+h) → Fin (q+1+h))
    (hw : ∀ a, weights[a.val]! = (w a).val) :
    ∃ label : Fin (levelSize e (q+1)) ≃ powersetCard (Fin (q+1+h)) (q+1), ∀ i,
      (∀ j : Fin (q+1), (termAt e (q+1) i.val j.val).axis =
        (powersetCard.ofFinEmbEquiv.symm (label i) j).val) ∧
      e.characters[i.val]! = (graphCharacter (q := q) w (by omega) (label i)).val := by
  obtain ⟨L, spec⟩ := checkExteriorRows_layout checked
  refine ⟨L, fun i => ⟨(spec i).1, ?_⟩⟩
  rw [(spec i).2, sumTerms_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [(spec i).1]
  exact hw _

/-- The executable radial cofactor is the actual graph column. -/
theorem cyclicWedge_radial {p : Nat} (hp : 1 < p) (bound : p < 2^32)
    (ok : checkParents e (q+1) = true) (frame : Graph) (size : frame.size = q+1)
    (i : Fin (levelSize e (q+1))) (s : powersetCard (Fin (q+1+h)) (q+1))
    (axes : ∀ j : Fin (q+1), (termAt e (q+1) i.val j.val).axis =
        (powersetCard.ofFinEmbEquiv.symm s j).val) [Fact p.Prime] :
    ((cyclicWedge e p frame)[i.val]!.toNat : ZMod p) =
      graphColumnVector (cyclicFrame p q h frame) (.inl ()) s := by
  rw [cyclicWedge, size, (wedgePrefix_sound ok hp bound frame _ le_rfl).2 _ i.isLt]
  simp only [wedgeMinor, axes]
  rfl

theorem signedCofactor_cast {p : Nat} (bound : p < 2^32) (v : UInt32)
    (hv : v.toNat < p) (m : Nat) :
    ((signedCofactor p (m%2 == 1) v).toNat : ZMod p) =
      (-1)^m * (v.toNat : ZMod p) := by
  have s : (-1 : ZMod p)^m = (-1)^(m%2) := by
    conv_lhs => rw [← Nat.mod_add_div m 2, pow_add, pow_mul]
    simp
  rw [s]
  by_cases zero : v = 0
  · simp [signedCofactor, zero]
  have pc : p.toUInt32.toNat = p := by simp; exact bound
  have le : v ≤ p.toUInt32 := UInt32.le_iff_toNat_le.mpr (pc.symm ▸ hv.le)
  rcases Nat.mod_two_eq_zero_or_one m with h|h
  · simp [h, signedCofactor]
  · simp [h, signedCofactor, zero, UInt32.toNat_sub_of_le _ _ le, pc, Nat.cast_sub hv.le]

/-- Expanding the column written by the sparse tangent loop as a sum over
its possible writes. Only one axis of an ordered support can match. -/
theorem cyclicWedge_replacement {p : Nat} [Fact p.Prime] (bound : p < 2^32)
    (ok : checkParents e (q+1) = true) (frame : Graph) (size : frame.size = q+1)
    (r : Fin (levelSize e (q+1))) (s : powersetCard (Fin (q+1+h)) (q+1))
    (axes : ∀ j : Fin (q+1), (termAt e (q+1) r.val j.val).axis =
        (powersetCard.ofFinEmbEquiv.symm s j).val)
    (i : Fin (q+1)) (a : Fin h) :
    (∑ j : Fin (q+1),
      let t := termAt e (q+1) r.val j.val
      if t.axis = q+1+a.val then
        ((signedCofactor p t.negative
          (cyclicWedge e p (without frame i.val))[t.parent]!).toNat : ZMod p)
      else 0) =
      (-1)^(q+i.val) * graphColumnVector (cyclicFrame p q h frame) (.inr (i,a)) s := by
  let v (b : Fin (q+1)) := frame[b.val]!
  have all : frame = Array.ofFn v := by
    apply Array.ext
    · simpa using size
    · intro j hj hj'
      simp [v, getElem!_pos, hj]
  have omitted : without frame i.val = Array.ofFn (fun b => v (i.succAbove b)) := by
    rw [all, without_ofFn]
  have len : (without frame i.val).size = q := by rw [omitted, Array.size_ofFn]
  have cofs := wedgePrefix_sound ok (Fact.out : p.Prime).one_lt bound
    (without frame i.val) q (by omega)
  rw [← graphColumnVector_append_replacement, Matrix.det_succ_row _ (Fin.last q)]
  apply Finset.sum_congr rfl
  intro j _
  obtain ⟨par, sign, minor⟩ := checkParents_sound ok (Nat.lt_succ_self q) r.isLt j p (without frame i.val)
  have cond : (termAt e (q+1) r.val j.val).axis = q+1+a.val ↔
      powersetCard.ofFinEmbEquiv.symm s j = a.natAdd (q+1) := by
    rw [axes, Fin.ext_iff]; rfl
  simp only [Matrix.of_apply, Fin.lastCases_last, Fin.val_last, cond]
  split
  · rw [cyclicWedge, len, sign, signedCofactor_cast bound _ (cofs.1.2 _ par),
        cofs.2 _ par, minor, mul_one]
    congr 2
    ext b c
    simp [wedgeMinor, axes, omitted, cyclicFrame, v, getElem!_pos]
  · simp

end
end BDD.GeneralDegree.ArchivedMatrices
