module

public import BDdGLeanFormalization.Rank.NumericalReplay.CyclicTangent

namespace BDD.NumericalReplay

open NestedPilot

@[expose] public section

def xorTerms (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => xorTerms f k ^^^ f k

/-- Validate the literal XOR characters in the generated exterior table. -/
def checkSignRows (e : Exterior) (n k d : Nat) (weights : Array Nat) : Bool :=
  checkExteriorRows e n k (choose n k) (fun i =>
    xorTerms (fun j => weights[(termAt e k i j).axis]!) k) &&
  e.characters.all (· < 2^d)

end
end BDD.NumericalReplay
