module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.SquareSelection
public import BDdGLeanFormalization.GeneralDegree.ExteriorOrbitFamilies
import Mathlib.Tactic

/-! Restore one automorphism per marked whole square tuple. -/

open Module exteriorPower ExteriorSquare

namespace BDD.GeneralDegree.CubicAlternative

open ExteriorOrbit

@[expose] public section

universe u
variable {K V : Type u} [Field K] [Infinite K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {G : Type*} [Fintype G]

/-- Square geometry with one orbit action on every whole marked seed.
The temporary realization may use singular maps of the seed spaces. -/
theorem square_orbits_of_realizations {b target : ℕ}
    (E : G → Type u) [∀ g, AddCommGroup (E g)] [∀ g, Module K (E g)]
    (M : G → Type*) (W : ∀ g, M g → Submodule K (E g))
    (e F : ∀ g, E g →ₗ[K] V) (he : ∀ g, Function.Injective (e g))
    (T : Fin b → Plane K V)
    (hR : target ≤ finrank K ↥((⨆ i, powerPiece (T i).val 2) ⊔
      (⨆ g, ⨆ j, powerPiece ((W g j).map (F g)) 2))) :
    ∃ T' : Fin b → Plane K V, ∃ g : G → V ≃ₗ[K] V,
      target ≤ finrank K ↥((⨆ i, powerPiece (T' i).val 2) ⊔
        orbitSum (fun g => ⨆ j, powerPiece ((W g j).map (e g)) 2) g) := by
  choose r hr using fun g => LinearMap.exists_leftInverse_of_injective (e g) (LinearMap.ker_eq_bot.mpr (he g))
  let Q : Fin b ⊕ G → Submodule K (⋀[K]^2 V) :=
    Sum.elim (fun i => powerPiece (T i).val 2) (fun g => ⨆ j, powerPiece ((W g j).map (e g)) 2)
  let f : Fin b ⊕ G → V →ₗ[K] V := Sum.elim (fun _ => LinearMap.id) (fun g => (F g).comp (r g))
  have hf (g : G) : (f (.inr g)).comp (e g) = F g := by
    change ((F g).comp (r g)).comp (e g) = F g
    rw [LinearMap.comp_assoc,hr g,LinearMap.comp_id]
  have hm : target ≤ finrank K ↥(⨆ i, (Q i).map (exteriorPower.map 2 (f i))) := by
    rw [iSup_sum]
    have h₁ (i : Fin b) :
        (Q (.inl i)).map (exteriorPower.map 2 (f (.inl i))) = powerPiece (T i).val 2 := by
      change (powerPiece (T i).val 2).map (exteriorPower.map 2 LinearMap.id) = _
      rw [exteriorPower.map_id,Submodule.map_id]
    have h₂ (g : G) :
        (Q (.inr g)).map (exteriorPower.map 2 (f (.inr g))) =
          ⨆ j, powerPiece ((W g j).map (F g)) 2 := by
      change (⨆ j, powerPiece ((W g j).map (e g)) 2).map _ = _
      rw [Submodule.map_iSup]
      exact iSup_congr fun j => by rw [powerPiece_map_linear,← Submodule.map_comp,hf g]
    rw [iSup_congr h₁,iSup_congr h₂]
    exact hR
  obtain ⟨g,hg⟩ := exists_orbit_of_linear_maps (Module.finBasis K V) Q ⟨f,hm⟩
  refine ⟨fun i => mapPlane (g (.inl i)).toLinearMap (g (.inl i)).injective (T i),
    fun j => g (.inr j),?_⟩
  rw [orbitSum,iSup_sum] at hg
  have hi (i : Fin b) : (Q (.inl i)).map (exteriorPower.map 2 (g (.inl i)).toLinearMap) =
      powerPiece (mapPlane (g (.inl i)).toLinearMap (g (.inl i)).injective (T i)).val 2 :=
    powerPiece_map_linear _ _ _
  rw [iSup_congr hi] at hg
  exact hg

end
end BDD.GeneralDegree.CubicAlternative
