module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.PacketData.Seeds00
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.PacketData.Seeds01
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.PacketData.Seeds02
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.PacketData.Seeds03
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.PacketData.Seeds04
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.PacketData.Seeds05
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.PacketData.Seeds06

import Mathlib.Tactic

namespace BDD.GeneralDegree.CubicAlternative.PacketData
@[expose] public section
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def allSeeds : Array SeedLiteral :=
  seeds00 ++ seeds01 ++ seeds02 ++ seeds03 ++ seeds04 ++ seeds05 ++ seeds06

theorem allSeeds_size : allSeeds.size = 54 := by decide +kernel

def seedAt (i : Fin 54) : SeedLiteral :=
  allSeeds[i.val]'(by rw [allSeeds_size]; exact i.isLt)
end
end BDD.GeneralDegree.CubicAlternative.PacketData
