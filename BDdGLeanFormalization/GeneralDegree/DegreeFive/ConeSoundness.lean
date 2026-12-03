module

public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Soundness
public import BDdGLeanFormalization.GeneralDegree.DegreeFive.ConeFamily
public import BDdGLeanFormalization.GeneralDegree.DegreeFive.AffineWedge
import Mathlib.Tactic

/-! # Replay on the true cone orbit via its explicit polynomial degeneration -/

open Module exteriorPower exteriorPower.Hyperplane
namespace BDD.GeneralDegree
open UnitTransfer DegreeFive

@[expose] public section

set_option maxHeartbeats 1200000 in
theorem InternalStep.sound_unit_five_cone {K : Type*} [Field K] [CharZero K]
    {s child : MixedState} {step : InternalStep} {right : RightSystem}
    (hq : s.degree = 5) (hh : 3 ≤ s.height) (ht : s.tag = .cone)
    (hd : s.dual = false) (hu : UnitOnly s)
    (checked : step.check s = some (child,right))
    (witness : UnitAchieves K child) : UnitAchieves K s := by
  obtain ⟨q,h,a,b,blocks,tag,dual,e⟩ := s
  obtain ⟨α,β,el⟩ := step
  obtain ⟨m,rfl⟩ := hu
  change q = 5 at hq; subst q
  change tag = .cone at ht; subst tag
  change dual = false at hd; subst dual
  change 3 ≤ h at hh
  obtain ⟨j,rfl⟩ : ∃ j, h = j+3 := ⟨h-3,by omega⟩
  let H := ConeHyperplane K j
  have hn : finrank K H = j+7 := coneHyperplane_finrank K j
  let place : ExteriorSquare.Coord K (5+(j+3-1)) ≃ₗ[K] H :=
    LinearEquiv.ofFinrankEq _ _ ((ExteriorSquare.finrank_coord _ _).trans (by omega))
  have hd' : finrank K (H×K) = finrank K (ExteriorSquare.Coord K (5+(j+3))) := by
    rw [Module.finrank_prod,Module.finrank_self,hn,ExteriorSquare.finrank_coord]
    omega
  let d := LinearEquiv.ofFinrankEq (R := K) (H×K) (ExteriorSquare.Coord K (5+(j+3))) hd'
  refine sound_projected_five (by omega) (fiveConeFacts (by omega)) (hn.trans (by omega))
    place ⊥ (limitRight K j) (fun he => by contradiction) (fun _ => rfl)
    (fun he => by contradiction) (limitExtension_ranks K j).1 ?_ checked witness
  intro w
  rw [← coneFamily_zero_product K j] at w
  apply (unitMixedRank_iff_witness (K := K) (tag := .cone) ⟨by omega,by omega⟩).mpr
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  apply lift_affine_unit_witness (coneFrameAt K j 0)
    (fun i r => coneFrameAt K j 1 i r-coneFrameAt K j 0 i r) _ d _ w
  intro t ht
  have ho := coneFamily_nonzero_orbit K j t ht
  have hf (i : Fin 3) : (fun r => coneFrameAt K j 0 i r+t •
      (coneFrameAt K j 1 i r-coneFrameAt K j 0 i r)) = coneFrameAt K j t i :=
    funext fun r => (coneFrameAt_affine K j t i r).symm
  have he : (⨆ i, wedgePiece (Submodule.span K (Set.range (fun r => coneFrameAt K j 0 i r+t •
      (coneFrameAt K j 1 i r-coneFrameAt K j 0 i r)))) 4) =
      ⨆ i, wedgePiece (Submodule.span K (Set.range (coneFrameAt K j t i))) 4 :=
    iSup_congr fun i => congrArg (fun f : Fin 4 → H×K =>
      wedgePiece (Submodule.span K (Set.range f)) 4) (hf i)
  rwa [he]

end
end BDD.GeneralDegree
