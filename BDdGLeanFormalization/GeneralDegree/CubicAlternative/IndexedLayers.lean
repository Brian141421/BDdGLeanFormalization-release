module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.PackedLayer
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.SquareOrbits
import Mathlib.Tactic

/-! Keep the graph slots indexed by their original marked column. -/

open Module exteriorPower ExteriorSquare

namespace BDD.GeneralDegree.CubicAlternative

open ThreePlane Multiway

@[expose] public section

variable {K I V : Type*} [Field K] [Fintype I]
    [AddCommGroup V] [Module K V]

noncomputable def graphPlane (u : I → I → Triple K) :
    Option I → Plane K (Space K I)
  | none => ⟨(LinearMap.inr K (I → K) (Triple K)).range,
      (LinearMap.finrank_range_of_inj LinearMap.inr_injective).trans tripleDim⟩
  | some i => ⟨(graphMap u i).range,
      (LinearMap.finrank_range_of_inj (graphMap_injective u _)).trans tripleDim⟩

omit [Fintype I] in
theorem graphPlane_iSup (u : I → I → Triple K) :
    (⨆ i, powerPiece (graphPlane u i).val 2) =
      basePower ⊔ ⨆ i, powerPiece (graphMap u i).range 2 := by
  rw [iSup_option]
  change powerPiece (LinearMap.inr K (I → K) (Triple K)).range 2 ⊔
      (⨆ i, powerPiece (graphMap u i).range 2) = _
  rw [powerPiece_range]
  rfl

noncomputable def indexedLayer {A : Type*} (u : I → I → Triple K)
    (e : V ≃ₗ[K] (I → K)) (T : A → Plane K V) :
    A ⊕ Option I → Plane K (Space K I) :=
  Sum.elim (fun i => mapPlane (oldInjection e) (oldInjection_injective e) (T i)) (graphPlane u)

/-- The old exterior-square span is preserved and every new graph slot
contributes three dimensions. -/
theorem indexedLayer_rank {A : Type*} (u : I → I → Triple K)
    (hu : ∀ x, contractionSum u x = 0 → x = 0)
    (e : V ≃ₗ[K] (I → K)) (T : A → Plane K V) :
    finrank K ↥(⨆ i, powerPiece (indexedLayer u e T i).val 2) =
      finrank K ↥(⨆ i, powerPiece (T i).val 2)+3*(Fintype.card I+1) := by
  rw [iSup_sum]
  change finrank K ↥((⨆ i, powerPiece ((T i).val.map (oldInjection e)) 2) ⊔
    ⨆ i, powerPiece (graphPlane u i).val 2) = _
  rw [graphPlane_iSup, ← sup_assoc]
  let S := ⨆ i, powerPiece (T i).val 2
  have he : (⨆ i, powerPiece ((T i).val.map (oldInjection e)) 2) =
      S.map (exteriorPower.map 2 (oldInjection e)) := by
    rw [Submodule.map_iSup]
    exact iSup_congr fun i => (powerPiece_map_linear _ _ _).symm
  rw [he]
  have hS : S.map (exteriorPower.map 2 (oldInjection e)) ≤ oldPower := by
    rw [oldInjection,exteriorPower.map_comp,Submodule.map_comp,oldPower]
    rintro _ ⟨x,_,rfl⟩
    exact LinearMap.mem_range_self _ x
  rw [graph_prefix_rank u hu _ hS, ← (Submodule.equivMapOfInjective _
    (map_injective_field (oldInjection_injective e)) _).finrank_eq]

end
end BDD.GeneralDegree.CubicAlternative
