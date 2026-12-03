module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.SquareDual
public import BDdGLeanFormalization.GeneralDegree.SmallBlocks.SquareTerminal
import Mathlib.Tactic

open Module exteriorPower exteriorPower.Hyperplane ExteriorSquare

namespace BDD.GeneralDegree.CubicAlternative

open ThreePlane ExteriorOrbit SmallBlocks UnitTransfer FixedRectangular

@[expose] public section

universe u
variable {K W : Type u} [Field K] [Infinite K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] {G J : Type} [Fintype G] [Fintype J] [DecidableEq G] [DecidableEq J]

instance (K : Type*) [Field K] (k : SquareKind) : FiniteDimensional K (k.seed K) := by
  cases k <;> exact inferInstance

omit [Infinite K] in
theorem seed_embedding (k : SquareKind) (h : finrank K (k.seed K) ≤ finrank K W) :
    ∃ f : k.seed K →ₗ[K] W, Function.Injective f := by
  let e := (Module.finBasis K (k.seed K)).equivFun
  let g := (Module.finBasis K W).equivFun
  exact ⟨g.symm.toLinearMap.comp ((includeCoordinates K _ _).comp e.toLinearMap),
    g.symm.injective.comp ((includeCoordinates_injective K h).comp e.injective)⟩

noncomputable abbrev squareKindPlanes (K : Type*) [Field K] (k : SquareKind) :=
  (k.graph K).planes

theorem squareKindPlanes_dim {K : Type*} [Field K] (k : SquareKind) (i : Fin k.count) :
    finrank K (squareKindPlanes K k i) = 3 := by
  cases k with
  | four =>
    change Fin 2 at i
    change finrank K (outside (Four.planes K i) 0) = 3
    rw [finrank_outside,Four.plane_dim]
  | five => exact fivePlane_dim K i
  | two => exact twoPlane_dim K i
  | multi s =>
    change finrank K (outside (Multiway.forwardPlanes K i) 0) = 3
    rw [finrank_outside,Multiway.forward_dim]

/-- The two packed graph layers yield actual simultaneous maps on the marked
seeds in any ambient of the prescribed dimension. -/
theorem packed_square_actual_maps (f : G → SquareKind) (g : J → SquareKind)
    {m z₀ z₁ b : ℕ} (hm : 5 ≤ m) (hz₀ : 2 ≤ z₀) (hz₁ : 2 ≤ z₁)
    (hd₀ : (∑ i, (f i).cost)+z₀ = m) (hd₁ : (∑ i, (g i).cost)+z₁ = m+3)
    (hb : 3*(b+Fintype.card (PlaneCount f)+Fintype.card (PlaneCount g)) = (m+6).choose 2)
    (hW : finrank K W = m+6)
    (hseed : ∀ i : G ⊕ J, finrank K ((i.elim f g).seed K) ≤ m+6) :
    ∃ (T : Fin b → Plane K W) (F : ∀ i : G ⊕ J, (i.elim f g).seed K →ₗ[K] W),
      ((⨆ i, powerPiece (T i).val 2) ⊔
        (⨆ i : G ⊕ J, ⨆ j, powerPiece ((squareKindPlanes K (i.elim f g) j).map (F i)) 2)) = ⊤ := by
  let V := Space K (PackedIndex g z₁)
  have hd : finrank K V = m+6 := by
    change finrank K (((PackedIndex g z₁) → K) × Triple K) = m+6
    rw [Module.finrank_prod,Module.finrank_pi,tripleDim,packedIndex_card,hd₁]
  have hi (i : G ⊕ J) : finrank K ((i.elim f g).seed K) ≤ finrank K V := hd ▸ hseed i
  choose p hp using fun i => seed_embedding (W := V) (i.elim f g) (hi i)
  obtain ⟨T,σ,hr⟩ := packed_square_prefix f g hm hz₀ hz₁ hd₀ hd₁ hb.le
    (fun i => p (.inl i)) (fun i => p (.inr i)) (fun i => hp (.inl i)) (fun i => hp (.inr i))
  let e : V ≃ₗ[K] W := LinearEquiv.ofFinrankEq _ _ (hd.trans hW.symm)
  let F (i : G ⊕ J) := e.toLinearMap.comp ((σ i).toLinearMap.comp (p i))
  let Q (i : G ⊕ J) : Submodule K (⋀[K]^2 V) :=
    ⨆ j, powerPiece ((squareKindPlanes K (i.elim f g) j).map (p i)) 2
  have hQ : Q = Sum.elim
      (fun i => ⨆ j, powerPiece ((squareKindPlanes K (f i) j).map (p (.inl i))) 2)
      (fun i => ⨆ j, powerPiece ((squareKindPlanes K (g i) j).map (p (.inr i))) 2) := by
    funext i
    cases i <;> rfl
  have hr' : 3*(b+Fintype.card (PlaneCount f)+Fintype.card (PlaneCount g)) ≤
      finrank K ↥((⨆ i, powerPiece (T i).val 2) ⊔ orbitSum Q σ) :=
    hQ ▸ hr
  rw [hb] at hr'
  have htop : (⨆ i, powerPiece (T i).val 2) ⊔ orbitSum Q σ = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [exteriorPower.finrank_eq,hd]
    have hu := Submodule.finrank_le ((⨆ i, powerPiece (T i).val 2) ⊔ orbitSum Q σ)
    rw [exteriorPower.finrank_eq,hd] at hu
    exact hu.antisymm hr'
  have hm' := congrArg (Submodule.map (exteriorPower.map 2 e.toLinearMap)) htop
  change _ = (⊤ : Submodule K (⋀[K]^2 V)).map (exteriorPower.map 2 e.toLinearMap) at hm'
  rw [Submodule.map_top,LinearMap.range_eq_top.mpr (exteriorPower.map_surjective (n := 2) e.surjective)] at hm'
  refine ⟨fun i => mapPlane e.toLinearMap e.injective (T i),F,?_⟩
  simp only [Submodule.map_sup,orbitSum,Submodule.map_iSup,Q,powerPiece_map_linear,
    ← Submodule.map_comp] at hm'
  exact hm'

/-- Produce a full square with zero or one ordinary tangent, using the same
whole marked seed for every copy and the same embedding on all its planes. -/
theorem packed_square_with_optional_tangent (f : G → SquareKind) (g : J → SquareKind)
    {m z₀ z₁ a b : ℕ} (hm : 5 ≤ m) (hz₀ : 2 ≤ z₀) (hz₁ : 2 ≤ z₁)
    (hd₀ : (∑ i, (f i).cost)+z₀ = m) (hd₁ : (∑ i, (g i).cost)+z₁ = m+3)
    (hb : 3*(b+Fintype.card (PlaneCount f)+Fintype.card (PlaneCount g)) = (m+6).choose 2)
    (ha : a ≤ 1) (hW : finrank K W = m+6+2*a)
    (hseed : ∀ i : G ⊕ J, finrank K ((i.elim f g).seed K) ≤ m+6)
    (e : ∀ i : G ⊕ J, (i.elim f g).seed K →ₗ[K] W) (he : ∀ i, Function.Injective (e i)) :
    ∃ (T : Fin a → Submodule K W) (C : Fin b → Plane K W) (σ : (G ⊕ J) → W ≃ₗ[K] W),
      (∀ i, finrank K (T i) = 2) ∧
        ((⨆ i, wedgePiece (T i) 1) ⊔ (⨆ i, powerPiece (C i).val 2)) ⊔
          orbitSum (fun i : G ⊕ J => ⨆ j, powerPiece ((squareKindPlanes K (i.elim f g) j).map (e i)) 2) σ = ⊤ := by
  rcases show a = 0 ∨ a = 1 by omega with rfl|rfl
  · rw [Nat.mul_zero,Nat.add_zero] at hW
    obtain ⟨C,F,hF⟩ := packed_square_actual_maps f g hm hz₀ hz₁ hd₀ hd₁ hb hW hseed
    have hF' : finrank K (⋀[K]^2 W) ≤ finrank K ↥((⨆ i, powerPiece (C i).val 2) ⊔
        (⨆ i : G ⊕ J, ⨆ j, powerPiece ((squareKindPlanes K (i.elim f g) j).map (F i)) 2)) := by
      rw [hF,finrank_top]
    obtain ⟨C',σ,hσ⟩ := square_orbits_of_realizations (fun i : G ⊕ J => (i.elim f g).seed K)
      (fun i => Fin (i.elim f g).count) (fun i => squareKindPlanes K (i.elim f g)) e F he C hF'
    refine ⟨Fin.elim0,C',σ,fun i => i.elim0,?_⟩
    rw [iSup_of_empty,bot_sup_eq]
    exact Submodule.eq_top_of_finrank_eq ((Submodule.finrank_le _).antisymm hσ)
  · obtain ⟨U,hU⟩ := plane_of_dimension (K := K) (H := W) 2 (by omega)
    have hd : finrank K (W ⧸ U) = m+6 := by
      have hf := U.finrank_quotient_add_finrank
      omega
    obtain ⟨C,F,hF⟩ := packed_square_actual_maps (W := W ⧸ U) f g hm hz₀ hz₁ hd₀ hd₁ hb hd hseed
    obtain ⟨U',hU',C',σ,hσ⟩ := square_orbits_with_tangent U hU (fun i : G ⊕ J => (i.elim f g).seed K)
      (fun i => Fin (i.elim f g).count) (fun i => squareKindPlanes K (i.elim f g)) e he F C hF
    exact ⟨fun _ => U',C',σ,fun _ => hU',by simpa only [iSup_const] using hσ⟩

end
end BDD.GeneralDegree.CubicAlternative
