module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.KnownPrefix
import Mathlib.Tactic

open Module exteriorPower PolynomialRank.Families

namespace BDD.GeneralDegree.CubicAlternative

open ExteriorOrbit

@[expose] public section

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Interpret the ordered additions against the recorded slot dimensions.
The largest active dimension is recomputed at every step. -/
def orbitExtensionPlan (dims : I → ℕ) (cap : ℕ) (counts : I → ℕ) (rank : ℕ) :
    List (I × ℕ) → Option ((I → ℕ) × ℕ)
  | [] => some (counts,rank)
  | (j,t) :: rest =>
    let bound := Finset.univ.sup (fun i => if i = j ∨ 0 < counts i then dims i else 0)
    if 0 < t ∧ 0 < dims j ∧ rank+(t-1)*dims j+bound*(dims j-1) < cap then
      orbitExtensionPlan dims cap (counts + Pi.single j t) (rank+t*dims j) rest
    else none

/-- A successful extension plan produces the asserted rank from the initial
realized prefix on the actual exterior-orbit families. -/
theorem orbit_extension_plan_sound {K H ι : Type*} [Field K] [Infinite K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H] [Fintype ι] [LinearOrder ι]
    {p : ℕ} (b : Basis ι K H) (Q : I → Submodule K (⋀[K]^p H))
    (hp : p ≤ finrank K H) {dim : I → ℕ} (actual : ∀ i, dim i = finrank K (Q i))
    {counts target : I → ℕ} {rank result : ℕ} {ops : List (I × ℕ)}
    (checked : orbitExtensionPlan dim (Nat.fast_choose (finrank K H) p) counts rank ops =
      some (target,result))
    (initial : ∃ g : Slot counts → H ≃ₗ[K] H, rank ≤ finrank K (orbitSum (Q ∘ Sigma.fst) g)) :
    ∃ g : Slot target → H ≃ₗ[K] H, result ≤ finrank K (orbitSum (Q ∘ Sigma.fst) g) := by
  induction ops generalizing counts rank with
  | nil =>
    have same := Option.some.inj checked
    cases same
    exact initial
  | cons op rest ih =>
    obtain ⟨j,t⟩ := op
    let P := Finset.univ.sup (fun i => if i = j ∨ 0 < counts i then dim i else 0)
    change (if 0 < t ∧ 0 < dim j ∧ rank+(t-1)*dim j+P*(dim j-1) <
      Nat.fast_choose (finrank K H) p then
      orbitExtensionPlan dim _ (counts+Pi.single j t) (rank+t*dim j) rest
      else none) = some (target,result) at checked
    split at checked
    · rename_i h
      obtain ⟨g,hg⟩ := initial
      have hP (i : I) (hi : i = j ∨ 0 < counts i) : finrank K (Q i) ≤ P := by
        rw [← actual i]
        have hle : (if i = j ∨ 0 < counts i then dim i else 0) ≤ P :=
          Finset.le_sup (f := fun i => if i = j ∨ 0 < counts i then dim i else 0) (Finset.mem_univ i)
        rwa [ite_eq_left hi] at hle
      have hc := h.2.2
      rw [actual,← Nat.choose_eq_fast_choose] at hc
      have next := orbit_prefix_extension b Q counts j hp (actual j ▸ h.2.1) h.1 hP g hg hc
      rw [← actual] at next
      exact ih checked next
    · contradiction

end
end BDD.GeneralDegree.CubicAlternative
