module

public import BDdGLeanFormalization.GeneralDegree.UniformMixedModerate
public import BDdGLeanFormalization.GeneralDegree.UniformMixedLarge
public import BDdGLeanFormalization.GeneralDegree.Funnel4

/-! # Degree-four, moderate and large balanced mixed continuation -/

namespace BDD.GeneralDegree.UniformMixed

@[expose] public section

def Admissible (q h a : ℕ) : Prop :=
  (q = 4 ∧ 374 ≤ h) ∨
  (q = 5 ∧ 64 ≤ h) ∨
  (6 ≤ q ∧ q ≤ 259 ∧ 88 ≤ h) ∨
  (260 ≤ q ∧ 3 ≤ h ∧ 2*h^2 ≤ a)

/-- Full ordinary rank under the existing finite rank premises, in the
four proved balanced continuation ranges. -/
theorem achieves_of_computations {K : Type*} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) {q h a b : ℕ} {tag : GroupTag} {dual : Bool}
    (hadm : Admissible q h a) (hbal : Balanced q h a b) (hreserve : Reserve q h b) :
    OrdinaryAchieves K (state q h a b tag dual) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  rcases hadm with ⟨rfl,hh⟩ | h5 | hm | ⟨hq,hh,ha⟩
  · have hi (j : ℕ) : PureCone.Interpolates K 4 j :=
      PureCone.Archived.interpolates_of_matrix_ranks (BDD.Computations.computeOK_iff.mp hc).2 4 j le_rfl
    exact Funnel4.funnel4_achieves_of_interpolates hi hh (signed_balance hbal) hreserve
  · exact moderate_achieves_of_computations hc (.inl h5) hbal hreserve
  · exact moderate_achieves_of_computations hc (.inr hm) hbal hreserve
  · exact large_achieves hq h a b tag dual hh hbal ha hreserve

end
end BDD.GeneralDegree.UniformMixed
