module

import BDdGLeanFormalization.GeneralDegree.FixedRectangular.Scope
import BDdGLeanFormalization.GeneralDegree.FixedRectangular.Configuration
import BDdGLeanFormalization.GeneralDegree.FixedRectangular.ExistingPilots
import all Mathlib.Data.List.Sort

namespace BDD.GeneralDegree.FixedRectangular.Pilots

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem all_pilots_checked :
    pilotRoots.all (fun z => z.check z.key []) = true := by
  decide +kernel

theorem all_pilots_in_scope :
    pilotRoots.all (fun z => z.fixedRectClosedCheck z.key) = true := by
  decide +kernel

example :
    let z := root_4_412_745864
    let bad := { z with split := { z.split with outside := z.split.outside+1 } }
    bad.check z.key [] = false := by decide +kernel

example :
    let z := root_4_412_745864
    let bad := { z with split := { z.split with leftOffset := z.split.leftOffset+1 } }
    bad.check z.key [] = false := by decide +kernel

example :
    let z := root_4_651_2917164
    let bad := match z.left with
      | .split s d (.split next step tail) =>
          { z with left := .split s d (.split { next with blocks := [] } step tail) }
      | _ => z
    bad.check z.key [] = false := by decide +kernel

example :
    let s : MixedState := ⟨651,2,1,70273,[⟨.four,123⟩,⟨.five,2⟩],.cone,true,0⟩
    Terminal.check s (.groupedSquare [124,0]) = false := by decide +kernel

example :
    let s : MixedState := ⟨651,2,1,70273,[⟨.four,123⟩,⟨.five,2⟩],.cone,true,0⟩
    Terminal.check s (.groupedSquare [0,0]) = true := by decide +kernel

example :
    (do
      let .split s d _ := root_4_651_2917164.left | none
      let (child, _) ← d.check s
      pure child.blocks) = some [⟨.five,2⟩] := by decide +kernel

example :
    (⟨4,411,738693,7172,[],.enhanced,false,584⟩ : MixedState).fixedSupported = true := by
  decide +kernel

end BDD.GeneralDegree.FixedRectangular.Pilots

open Module BDD in
example (K : Type*) [Field K] :
    finrank K (PureCone.leftTrace (BDD.GeneralDegree.FixedRectangular.four K).tilted) = 10 ∧
    finrank K (PureCone.rightTrace (BDD.GeneralDegree.FixedRectangular.four K).tilted) = 10 ∧
    finrank K (BDD.GeneralDegree.FixedRectangular.four K).tilted = 20 := by
  obtain ⟨hl, hr, ht⟩ := (BDD.GeneralDegree.FixedRectangular.four K).tilted_ranks
  refine ⟨hl, ?_, ht⟩
  omega
