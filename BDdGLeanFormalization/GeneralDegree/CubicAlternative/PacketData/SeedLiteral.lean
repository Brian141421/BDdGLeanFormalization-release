module

namespace BDD.GeneralDegree.CubicAlternative.PacketData
@[expose] public section

structure SeedLiteral where
  n : Nat
  a : Nat
  c : Nat
  b : Nat
  target : Nat
  extraKind : Nat -- 0 none; 1 full local cube; 2 E40
  support : Nat
  tangents : Array (Array Nat)
  cones : Array (Array Nat)
  cofactors : Array (Array Nat)
  extras : Array (Nat × Nat × Nat)
  deriving Inhabited, DecidableEq

end
end BDD.GeneralDegree.CubicAlternative.PacketData
