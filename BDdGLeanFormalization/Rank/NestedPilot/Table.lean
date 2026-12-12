module

namespace BDD.NestedPilot

@[expose] public section

structure Term where
  parent : Nat
  axis : Nat
  negative : Bool
  deriving Inhabited

structure Exterior where
  terms : Array (Array Term)
  characters : Array Nat
  positions : Array Nat
  sizes : Array Nat

end
end BDD.NestedPilot
