module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.PacketData.Plans000
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.PacketData.Plans001

import Mathlib.Tactic

namespace BDD.GeneralDegree.CubicAlternative.PacketData
@[expose] public section
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def allPlans : Array PlanLiteral :=
  plans000 ++ plans001

theorem allPlans_size : allPlans.size = 190 := by decide +kernel
end
end BDD.GeneralDegree.CubicAlternative.PacketData
