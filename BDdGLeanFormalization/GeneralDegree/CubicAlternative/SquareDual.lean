module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.SquareQuotient
public import BDdGLeanFormalization.GeneralDegree.FixedRectangular.GroupedTerminal
import Mathlib.Tactic

/-! Return a filling packed square to the corresponding ordered dual cones. -/

open Module exteriorPower exteriorPower.Hyperplane ExteriorSquare

namespace BDD.GeneralDegree.CubicAlternative

open ExteriorOrbit SmallBlocks FixedRectangular UnitTransfer

@[expose] public section

universe u
variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {G : Type*}

/-- Complement duality turns every marked square tuple into its actual
annihilator cone tuple. The contragredient moves each tuple as a whole. -/
theorem square_dual_witness {k a b : ℕ} (hV : finrank K V = k+2+2)
    (M : G → Type*) (W : ∀ g, M g → Submodule K V)
    (hW : ∀ g j, finrank K (W g j) = 3)
    (T : Fin a → Submodule K V) (C : Fin b → Submodule K V)
    (hT : ∀ i, finrank K (T i) = 2) (hC : ∀ i, finrank K (C i) = 3)
    (σ : G → V ≃ₗ[K] V)
    (hfill : ((⨆ i, wedgePiece (T i) 1) ⊔ (⨆ i, powerPiece (C i) 2)) ⊔
      orbitSum (fun g => ⨆ j, powerPiece (W g j) 2) σ = ⊤) :
    MixedOrbitWitness (k+1) a b (capacity (k+2) 2)
      (fun g => ⨆ j, wedgePiece (W g j).dualAnnihilator (k+1)) := by
  let vol : (⋀[K]^(finrank K V) V) ≃ₗ[K] K :=
    LinearEquiv.ofFinrankEq _ _ (by rw [exteriorPower.finrank_eq,Nat.choose_self,Module.finrank_self])
  have hd : 2+(k+2) = finrank K V := (Nat.add_comm _ _).trans hV.symm
  let D := complementDuality vol hd
  have dt (i) : finrank K (T i).dualAnnihilator = k+2 := by
    have h := Subspace.finrank_add_finrank_dualAnnihilator_eq (T i)
    rw [hT i, hV] at h
    omega
  have dc (i) : finrank K (C i).dualAnnihilator = k+1 := by
    have h := Subspace.finrank_add_finrank_dualAnnihilator_eq (C i)
    rw [hC i, hV] at h
    omega
  let g (i : G) := (σ i).symm.dualMap
  refine ⟨fun i => (T i).dualAnnihilator, fun i => (C i).dualAnnihilator, g, dt, dc, ?_⟩
  have hf := congrArg (Submodule.map D.toLinearMap) hfill
  have ho : (⊤ : Submodule K (⋀[K]^2 V)).map D.toLinearMap = ⊤ := by
    rw [Submodule.map_top]
    exact LinearMap.range_eq_top.mpr D.surjective
  rw [ho] at hf
  have eT (i : Fin a) : (wedgePiece (T i) 1).map D.toLinearMap =
      wedgePiece (T i).dualAnnihilator (k+1) :=
    map_tangent_complementDuality vol hd _ (hT i)
  have eC (i : Fin b) : (powerPiece (C i) 2).map D.toLinearMap =
      wedgePiece (C i).dualAnnihilator (k+1) :=
    map_cofactor_complementDuality vol hd _ (hC i)
  have eW (i : G) :
      ((⨆ j, powerPiece (W i j) 2).map
        (exteriorPower.map 2 (σ i).toLinearMap)).map D.toLinearMap =
        moved (H := Dual K V) (V := Dual K V) (p := k+2)
          (⨆ j, wedgePiece (W i j).dualAnnihilator (k+1)) (g i) := by
    rw [Submodule.map_iSup]
    simp only [powerPiece_map_linear]
    exact dual_marked_square vol hd (W i) (hW i) (σ i)
  have htop : ((⨆ i, wedgePiece (T i).dualAnnihilator (k+1)) ⊔
      (⨆ i, wedgePiece (C i).dualAnnihilator (k+1))) ⊔
        ExteriorOrbit.orbitSum (fun i => ⨆ j, wedgePiece (W i j).dualAnnihilator (k+1)) g = ⊤ := by
    rw [Submodule.map_sup,Submodule.map_sup,Submodule.map_iSup,Submodule.map_iSup] at hf
    rw [iSup_congr eT,iSup_congr eC] at hf
    have hO : (orbitSum (fun g => ⨆ j, powerPiece (W g j) 2) σ).map D.toLinearMap =
        orbitSum (fun i => ⨆ j, wedgePiece (W i j).dualAnnihilator (k+1)) g := by
      rw [orbitSum,orbitSum,Submodule.map_iSup]
      exact iSup_congr eW
    rw [hO] at hf
    exact hf
  change capacity (k+2) 2 ≤ finrank K _
  rw [htop,finrank_top,exteriorPower.finrank_eq,Subspace.dual_finrank_eq,hV]
  exact le_rfl

end
end BDD.GeneralDegree.CubicAlternative
