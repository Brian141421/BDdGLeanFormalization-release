module

public import BDdGLeanFormalization.GeneralDegree.ArchivedMatrices.NestedGeometry
public import BDdGLeanFormalization.GeneralDegree.ArchivedMatrices.CyclicTangentSound
public import BDdGLeanFormalization.Rank.NumericalReplay.NestedRows
import Mathlib.Tactic

namespace BDD.GeneralDegree.ArchivedMatrices

@[expose] public section

open RankCertificate BDD.NumericalReplay BDD.NestedPilot Set

theorem xorTerms_bit (f : Nat → Nat) (k b : Nat) :
    (xorTerms f k).testBit b =
      decide ((Finset.univ.filter (fun j : Fin k => (f j.val).testBit b)).card % 2 = 1) := by
  have count (n : Nat) :
      (Finset.univ.filter (fun j : Fin n => (f j.val).testBit b)).card =
        ∑ j : Fin n, if (f j.val).testBit b then 1 else 0 := by
    simp
  simp only [count]
  induction k with
  | zero => simp [xorTerms]
  | succ k ih =>
    rw [xorTerms, Nat.testBit_xor, ih, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    by_cases hb : (f k).testBit b = true
    · simp [hb]; apply Bool.eq_iff_iff.mpr; simp; omega
    · simp [hb]

variable {q h d : Nat} {weights : Array Nat} {e : Exterior}

def signLabel (c : Fin (2^d)) (t : Fin d) : Bool := c.val.testBit t.val

theorem signLabel_bijective (d : Nat) : Function.Bijective (signLabel (d := d)) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, by simp⟩
  intro i j eq
  apply (activeBits_bijective d).injective
  ext b
  simp [activeBits, show i.val.testBit b.val = j.val.testBit b.val from congrFun eq b]

abbrev signCharacter (q h d : Nat) (weights : Array Nat) :
    powersetCard (Fin (q+1+h)) (q+1) → Fin d → Bool :=
  exteriorWeight (signWeights (q+1+h) d weights)

/-- Filtering the computed XOR labels selects exactly the mathematical
character fibre, even if it is empty. -/
theorem signRows_layout (ok : checkSignRows e (q+1+h) (q+1) d weights = true)
    (c : Fin (2^d)) :
    let rs := characterRows e (q+1) c.val
    ∃ idx : Fin rs.size ≃ {s // signCharacter q h d weights s = signLabel c},
      BlockRows e q h rs (fun b => (idx b).val) := by
  obtain ⟨rows, small⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨L, spec⟩ := checkExteriorRows_layout rows
  apply characterRows_of_layout (signCharacter q h d weights) (signLabel c) c.val L
  intro i
  refine ⟨(spec i).1, ?_⟩
  have width : e.characters.size = levelSize e (q+1) := by
    unfold checkExteriorRows at rows
    obtain ⟨counts,_⟩ := Bool.and_eq_true_iff.mp rows
    simp only [Bool.and_eq_true, beq_iff_eq] at counts
    exact counts.2.trans counts.1.symm
  have hi : i.val < e.characters.size := width.symm ▸ i.isLt
  have lt : e.characters[i.val]! < 2^d := by
    simpa [getElem!_pos, hi] using Array.all_eq_true.mp small i.val hi
  let code : Fin (2^d) := ⟨_,lt⟩
  have label : signLabel code = signCharacter q h d weights (L i) := by
    funext b
    simp only [signLabel, code, (spec i).2, xorTerms_bit, (spec i).1,
      signCharacter, exteriorWeight, signWeights]
    rfl
  rw [← label, (signLabel_bijective d).injective.eq_iff, Fin.ext_iff]

/-- Passing to the subgroup drops the highest bit of every exterior character. -/
theorem signCharacter_drop (weights : Array Nat) :
    (fun c : Fin (d+1) → Bool => fun b : Fin d => c b.castSucc) ∘
      signCharacter q h (d+1) weights = signCharacter q h d weights := rfl

end
end BDD.GeneralDegree.ArchivedMatrices
