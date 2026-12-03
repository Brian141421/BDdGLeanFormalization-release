module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.PacketData.Roots000
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.PacketData.Roots001

import Mathlib.Tactic

namespace BDD.GeneralDegree.CubicAlternative.PacketData
@[expose] public section
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def allRoots : Array RootLiteral :=
  roots000 ++ roots001

theorem allRoots_size : allRoots.size = 10 := by decide +kernel
end
end BDD.GeneralDegree.CubicAlternative.PacketData
