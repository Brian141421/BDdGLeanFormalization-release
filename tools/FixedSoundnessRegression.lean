module

import BDdGLeanFormalization.GeneralDegree.FixedRectangular.FixedPilots
import all Mathlib.Data.List.Sort

namespace BDD.GeneralDegree.FixedRectangular.Pilots

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem all_fixed_pilots_closed :
    pilotRoots.all (fun z => z.fixedRectClosedCheck z.key) = true := by
  decide +kernel

example {K : Type*} [Field K] [CharZero K] : FixedAchieves K grouped36 :=
  grouped36_achieves

example : Terminal.check grouped36 (.groupedSquare [2,1,0]) = true := by decide +kernel

example : Terminal.check grouped36_permuted (.groupedSquare [0,2,1]) = true := by decide +kernel

example : Terminal.check grouped36_permuted (.groupedSquare [3,0,1]) = false := by decide +kernel

example :
    let z := root_4_412_745864
    let bad := { z with key := { z.key with order := z.key.order+1 } }
    bad.check bad.key [] = false := by decide +kernel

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

end BDD.GeneralDegree.FixedRectangular.Pilots
