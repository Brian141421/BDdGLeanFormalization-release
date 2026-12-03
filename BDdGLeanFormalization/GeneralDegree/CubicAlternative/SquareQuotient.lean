module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.PackedSquares
public import BDdGLeanFormalization.GeneralDegree.SquareTerminal
import Mathlib.Tactic

/-! Lifting a marked full square through a two-plane quotient. -/

open Module exteriorPower ExteriorSquare

namespace BDD.GeneralDegree.CubicAlternative

open ExteriorOrbit

@[expose] public section

universe u
variable {K V : Type u} [Field K] [Infinite K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {G : Type*} [Fintype G]

/-- A filling square in the quotient yields an actual tangent wedge
piece together with the ordinary and marked square orbits in the ambient. -/
theorem square_orbits_with_tangent {b : ℕ} (U : Submodule K V) (hU : finrank K U = 2)
    (E : G → Type u) [∀ g, AddCommGroup (E g)] [∀ g, Module K (E g)]
    (M : G → Type*) (W : ∀ g, M g → Submodule K (E g))
    (e : ∀ g, E g →ₗ[K] V) (he : ∀ g, Function.Injective (e g))
    (F : ∀ g, E g →ₗ[K] (V ⧸ U))
    (T : Fin b → Plane K (V ⧸ U))
    (hfill : ((⨆ i, powerPiece (T i).val 2) ⊔
      (⨆ g, ⨆ j, powerPiece ((W g j).map (F g)) 2)) = ⊤) :
    ∃ U' : Submodule K V, finrank K U' = 2 ∧
      ∃ T' : Fin b → Plane K V, ∃ σ : G → V ≃ₗ[K] V,
        (wedgePiece U' 1 ⊔ (⨆ i, powerPiece (T' i).val 2) ⊔
          orbitSum (fun g => ⨆ j, powerPiece ((W g j).map (e g)) 2) σ) = ⊤ := by
  obtain ⟨l,hl⟩ := U.mkQ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 U.mkQ_surjective)
  have hli : Function.Injective l :=
    (show Function.RightInverse l U.mkQ from fun x => LinearMap.congr_fun hl x).injective
  let P (i : Fin b) := mapPlane l hli (T i)
  let Q := (⨆ i, powerPiece (P i).val 2) ⊔
    (⨆ g, ⨆ j, powerPiece ((W g j).map (l.comp (F g))) 2)
  let f := exteriorPower.map 2 U.mkQ
  have hmap : Q.map f = ⊤ := by
    dsimp only [Q]
    rw [Submodule.map_sup,Submodule.map_iSup,Submodule.map_iSup,← hfill]
    refine congrArg₂ (· ⊔ ·) (iSup_congr fun i => ?_) (iSup_congr fun g => ?_)
    · change (powerPiece ((T i).val.map l) 2).map f = _
      rw [powerPiece_map_linear,← Submodule.map_comp,hl,Submodule.map_id]
    · rw [Submodule.map_iSup]
      exact iSup_congr fun j => by
        rw [powerPiece_map_linear,← Submodule.map_comp,← LinearMap.comp_assoc,hl,LinearMap.id_comp]
  have htop : wedgePiece U 1 ⊔ Q = ⊤ := by
    rw [← square_quotient_kernel U hU]
    apply top_le_iff.mp
    intro x _
    obtain ⟨y,hy,heq⟩ := Submodule.mem_map.mp (hmap ▸ Submodule.mem_top (x := f x))
    have hz : x-y ∈ f.ker := by rw [LinearMap.mem_ker,map_sub,heq,sub_self]
    have h₁ : f.ker ≤ f.ker ⊔ Q := le_sup_left
    have h₂ : Q ≤ f.ker ⊔ Q := le_sup_right
    simpa using (f.ker ⊔ Q).add_mem (h₁ hz) (h₂ hy)
  choose r hr using fun g => LinearMap.exists_leftInverse_of_injective (e g) (LinearMap.ker_eq_bot.mpr (he g))
  let C : Unit ⊕ (Fin b ⊕ G) → Submodule K (⋀[K]^2 V) :=
    Sum.elim (fun _ => wedgePiece U 1) (Sum.elim (fun i => powerPiece (P i).val 2)
      (fun g => ⨆ j, powerPiece ((W g j).map (e g)) 2))
  let A : Unit ⊕ (Fin b ⊕ G) → V →ₗ[K] V :=
    Sum.elim (fun _ => LinearMap.id) (Sum.elim (fun _ => LinearMap.id) (fun g => (l.comp (F g)).comp (r g)))
  have hA : (⨆ i, (C i).map (exteriorPower.map 2 (A i))) = ⊤ := by
    simp only [C,A,iSup_sum,Sum.elim_inl,Sum.elim_inr,iSup_const,exteriorPower.map_id,
      Submodule.map_id,Submodule.map_iSup,powerPiece_map_linear,← Submodule.map_comp,
      LinearMap.comp_assoc,hr,LinearMap.comp_id]
    exact htop
  obtain ⟨σ,hσ⟩ := exists_orbit_of_linear_maps (Module.finBasis K V) C
    (target := finrank K (⋀[K]^2 V)) ⟨A,by rw [hA,finrank_top]⟩
  have hs : orbitSum C σ = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((Submodule.finrank_le _).antisymm hσ)
  let s₁ := σ (.inl ())
  let s₂ (i : Fin b) := σ (.inr (.inl i))
  let s₃ (g : G) := σ (.inr (.inr g))
  refine ⟨U.map s₁.toLinearMap,(s₁.finrank_map_eq _).trans hU,
    fun i => mapPlane (s₂ i).toLinearMap (s₂ i).injective (P i),s₃,?_⟩
  simp only [orbitSum,C,iSup_sum,Sum.elim_inl,Sum.elim_inr,
    RankCertificate.map_wedgePiece_equiv,powerPiece_map_linear] at hs
  have hunit : (⨆ i : Unit, wedgePiece (U.map (σ (.inl i)).toLinearMap) 1) =
      wedgePiece (U.map s₁.toLinearMap) 1 := by
    exact le_antisymm (iSup_le fun (i : Unit) => by cases i; exact le_rfl)
      (le_iSup (fun i : Unit => wedgePiece (U.map (σ (.inl i)).toLinearMap) 1) ())
  rw [hunit] at hs
  simpa only [orbitSum,sup_assoc,mapPlane,s₂,s₃] using hs

end
end BDD.GeneralDegree.CubicAlternative
