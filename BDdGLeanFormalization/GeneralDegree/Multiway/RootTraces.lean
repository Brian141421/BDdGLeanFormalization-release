module

public import BDdGLeanFormalization.GeneralDegree.Multiway.TiltExact
import Mathlib.Tactic

/-! Actual root traces after an ambient placement and right-child duality. -/

open Module exteriorPower exteriorPower.Hyperplane

namespace BDD.GeneralDegree.Multiway

open FixedRectangular SmallBlocks UnitTransfer

@[expose] public section

universe u
variable {K H V : Type u} [Field K] [AddCommGroup H] [Module K H] [FiniteDimensional K H]
    [AddCommGroup V] [Module K V]

namespace RankedTuple

/-- Right duality uses the ordered annihilator of each plane in the same
root tuple, transported by one contragredient map. -/
theorem rootBlock_right_dual [FiniteDimensional K V] {s j c p : ℕ}
    (S : RankedTuple K H s (j+1) c) (u : Fin s → H) (e : H ≃ₗ[K] V)
    (vol : (⋀[K]^(finrank K V) V) ≃ₗ[K] K)
    (hd : (j+2)+(p+1) = finrank K V) :
    OrbitRelated (⨆ i, wedgePiece (S.planes i).dualAnnihilator p)
      ((PureCone.rightTrace (S.rootBlock u e).piece).map (complementDuality vol hd).toLinearMap) := by
  refine ⟨e.symm.dualMap,?_⟩
  rw [(S.rootBlock u e).right_eq,Submodule.map_iSup,Submodule.map_iSup]
  apply iSup_congr
  intro i
  rw [map_tangent_complementDuality vol hd _ ((S.rootBlock u e).base_dim i),
    RankCertificate.map_wedgePiece_equiv]
  change wedgePiece ((S.planes i).dualAnnihilator.map e.symm.dualMap.toLinearMap) p =
    wedgePiece (((S.planes i).map e.toLinearMap).dualAnnihilator) p
  rw [annihilator_map_between]

end RankedTuple

namespace PairFamily

/-- The placed left trace is precisely the enhancement of the actual
tilted tuple when the designated motions are distinct. -/
theorem rootBlock_left {s j c n : ℕ} {S : RankedTuple K H s (j+1) c} (P : PairFamily S)
    (v : Fin s → Fin n → K) (hv : Function.Injective v) (e : (H × (Fin n → K)) ≃ₗ[K] V) :
    PureCone.leftTrace ((S.withComplement n).rootBlock (fun i => (0,v i)) e).piece =
      (P.enhancement v).map (extEquiv (j+3) e).toLinearMap := by
  change PureCone.leftTrace
    (((S.withComplement n).tilted (fun i => (0,v i))).map
      ((extEquiv (j+3) e).prodCongr (extEquiv (j+2) e)).toLinearMap) = _
  rw [leftTrace_map_between,P.leftTrace_eq_enhancement v hv]

end PairFamily

end
end BDD.GeneralDegree.Multiway
