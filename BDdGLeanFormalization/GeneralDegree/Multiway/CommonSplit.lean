module

public import BDdGLeanFormalization.GeneralDegree.Multiway.Extensions
import Mathlib.Tactic

/-! Actual common-line product models in both degrees. -/

open Module exteriorPower exteriorPower.Hyperplane

namespace BDD.GeneralDegree.Multiway

open UnitTransfer

@[expose] public section

universe u
variable {K H : Type u} [Field K] [AddCommGroup H] [Module K H] [FiniteDimensional K H]

namespace RankedTuple

variable {s k c : ℕ} (S : RankedTuple K H s k c)

/-- The common-line tangent has the original cone on its left and the
original tangent on its right. Both are actual subspaces on the same tuple. -/
theorem common_tangent_product :
    (⨆ i, wedgePiece (S.addCommon.planes i) (k+1)) =
      ((⨆ i, wedgePiece (S.planes i) (k+1)).prod
        (⨆ i, wedgePiece (S.planes i) k)).map (join (k+1)) := by
  change (⨆ i, wedgePiece (outside (S.planes i) 0) (k+1)) = _
  simp_rw [ordinary_outside_template, ← Submodule.map_iSup, iSup_prod_eq]

/-- Removing the common line of a cone gives a zero left component and
the original cone as its right component. -/
theorem common_cone_product :
    (⨆ i, wedgePiece (S.addCommon.planes i) (k+2)) =
      ((⊥ : Submodule K (⋀[K]^(k+3) H)).prod
        (⨆ i, wedgePiece (S.planes i) (k+1))).map (join (k+2)) := by
  change (⨆ i, wedgePiece (outside (S.planes i) 0) (k+2)) = _
  exact cone_common_line (k+1) S.planes (fun i => (S.plane_dim i).le)

end RankedTuple
end
end BDD.GeneralDegree.Multiway
