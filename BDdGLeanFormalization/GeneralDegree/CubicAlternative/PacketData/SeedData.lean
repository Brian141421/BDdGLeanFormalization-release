module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.PacketData.Seeds00
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.PacketData.Seeds01
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.PacketData.Seeds02
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.PacketData.Seeds03
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.PacketData.Seeds04
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.PacketData.Seeds05
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.PacketData.Seeds06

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

namespace BDD.GeneralDegree
@[expose] public section

/-- Seed IDs used by the selected cubic archive. The other seed assertions
remain available in the original registry for other routes. -/
def finishingSeedIds : List Nat :=
  [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,
    25,26,27,28,29,30,31,32,33,35,37,38,41,42,43,44,45,46,48,49,51,52,53]

end
end BDD.GeneralDegree
