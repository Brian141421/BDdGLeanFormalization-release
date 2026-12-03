module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Invariant-subspace detectors in quotients
-/

open Module

namespace InvariantSubmodule

@[expose] public section

variable {K E G : Type*} [Field K] [AddCommGroup E] [Module K E]

/-- Stability under a family of linear operators. For a representation take the operators
given by all group elements. -/
def Stable (ρ : G → E →ₗ[K] E) (W : Submodule K E) : Prop :=
  ∀ g, W ≤ W.comap (ρ g)

/-- Operators descended to a quotient by a stable submodule. -/
def quotientAction (ρ : G → E →ₗ[K] E) (Q : Submodule K E) (hQ : Stable ρ Q) :
    G → (E ⧸ Q) →ₗ[K] (E ⧸ Q) :=
  fun g => Q.mapQ Q (ρ g) (hQ g)

/-- An invertible operator preserving a background in both directions descends invertibly. -/
def quotientEquiv (Q : Submodule K E) (g : E ≃ₗ[K] E) (hg : Q.map g.toLinearMap = Q) :
    (E ⧸ Q) ≃ₗ[K] (E ⧸ Q) := Submodule.Quotient.equiv Q Q g hg

theorem quotientEquiv_mkQ (Q : Submodule K E) (g : E ≃ₗ[K] E)
    (hg : Q.map g.toLinearMap = Q) (x : E) :
    quotientEquiv Q g hg (Q.mkQ x) = Q.mkQ (g x) := rfl

/-- The dimension of the preimage of a quotient subspace includes the fixed background. -/
theorem finrank_comap_mkQ [FiniteDimensional K E] (Q : Submodule K E)
    (W : Submodule K (E ⧸ Q)) :
    finrank K (W.comap Q.mkQ) = finrank K Q + finrank K W := by
  let P := W.comap Q.mkQ
  let f := Q.mkQ.comp P.subtype
  have hr : LinearMap.range f = W := by
    rw [show LinearMap.range f = P.map Q.mkQ by
      rw [show f = Q.mkQ.comp P.subtype from rfl, LinearMap.range_comp, Submodule.range_subtype]]
    exact Submodule.map_comap_eq_of_surjective Q.mkQ_surjective W
  have hk : LinearMap.ker f = Q.comap P.subtype := by
    rw [show f = Q.mkQ.comp P.subtype from rfl, LinearMap.ker_comp, Submodule.ker_mkQ]
  have hQP : Q ≤ P := Submodule.le_comap_mkQ _ _
  have hkdim : finrank K (LinearMap.ker f) = finrank K Q := by
    rw [hk]
    have hh : (Q.comap P.subtype).map P.subtype = Q := by
      rw [Submodule.map_comap_subtype, inf_eq_right.mpr hQP]
    have he := (Submodule.equivMapOfInjective P.subtype Subtype.val_injective
      (Q.comap P.subtype)).finrank_eq
    rwa [hh] at he
  have he := LinearMap.finrank_range_add_finrank_ker f
  rw [hr, hkdim, Nat.add_comm] at he
  exact he.symm

theorem stable_comap_mkQ {ρ : G → E →ₗ[K] E} {Q : Submodule K E} (hQ : Stable ρ Q)
    {W : Submodule K (E ⧸ Q)} (hW : Stable (quotientAction ρ Q hQ) W) :
    Stable ρ (W.comap Q.mkQ) := by
  intro g x hx
  exact hW g hx

/-- A greatest proper invariant submodule bounds all proper invariant submodules after quotienting
by a proper invariant background. -/
theorem le_map_of_proper_quotient {ρ : G → E →ₗ[K] E} {F Q : Submodule K E}
    (hF : ∀ W, Stable ρ W → W ≠ ⊤ → W ≤ F) (hQ : Stable ρ Q)
    {W : Submodule K (E ⧸ Q)} (hW : Stable (quotientAction ρ Q hQ) W) (hproper : W ≠ ⊤) :
    W ≤ F.map Q.mkQ := by
  have hc : W.comap Q.mkQ ≠ ⊤ := by
    intro h
    apply hproper
    have hm := Submodule.map_comap_eq_of_surjective Q.mkQ_surjective W
    rw [h, Submodule.map_top, Q.range_mkQ] at hm
    exact hm.symm
  have hm := Submodule.map_mono (f := Q.mkQ) (hF _ (stable_comap_mkQ hQ hW) hc)
  rwa [Submodule.map_comap_eq_of_surjective Q.mkQ_surjective W] at hm

/-- A subspace disjoint from the greatest proper invariant subspace keeps its dimension in
the quotient and there stays disjoint from every proper invariant subspace. -/
theorem quotient_detector {ρ : G → E →ₗ[K] E} {F Q C : Submodule K E}
    (hF : ∀ W, Stable ρ W → W ≠ ⊤ → W ≤ F)
    (hQ : Stable ρ Q) (hproperQ : Q ≠ ⊤) (hC : Disjoint C F) :
    finrank K (C.map Q.mkQ) = finrank K C ∧
      ∀ W, Stable (quotientAction ρ Q hQ) W → W ≠ ⊤ → Disjoint (C.map Q.mkQ) W := by
  have hQF := hF Q hQ hproperQ
  have hCQ := hC.mono_right hQF
  constructor
  · have hi : Function.Injective (Q.mkQ.comp C.subtype) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_comp, Q.ker_mkQ, eq_bot_iff]
      intro x hx
      rw [Submodule.mem_bot]
      apply Subtype.ext
      simpa using hCQ.le_bot ⟨x.property, hx⟩
    have hr : C.map Q.mkQ = (Q.mkQ.comp C.subtype).range := by
      rw [LinearMap.range_comp, C.range_subtype]
    rw [hr]
    exact (LinearEquiv.ofInjective _ hi).finrank_eq.symm
  · intro W hW hp
    apply Disjoint.mono_right (le_map_of_proper_quotient hF hQ hW hp)
    rw [disjoint_iff, eq_bot_iff]
    rintro _ ⟨⟨c, hc, rfl⟩, hf⟩
    have hcF : c ∈ F := by
      change c ∈ (F.map Q.mkQ).comap Q.mkQ at hf
      rwa [Submodule.comap_map_mkQ, sup_eq_right.mpr hQF] at hf
    rw [show c = 0 from by simpa using hC.le_bot ⟨hc, hcF⟩, map_zero]
    exact (⊥ : Submodule K (E ⧸ Q)).zero_mem

end

end InvariantSubmodule
