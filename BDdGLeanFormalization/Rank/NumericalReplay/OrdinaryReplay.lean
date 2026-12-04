module

public import BDdGLeanFormalization.Rank.NumericalReplay.Binary
public import BDdGLeanFormalization.Trivector.ArchivedCubicData

namespace BDD.NumericalReplay
@[expose] public section

/-- Check an ordinary cubic prefix from the literal Lean data. -/
def checkOrdinaryRank (n r expected target : Nat) : Bool :=
  let rows := masks n 3
  checkBinaryRows rows n 3 expected &&
    decide (target ≤ (binaryGraphRun rows 3 n r (Trivector.ArchivedCubicData.ordinary[n-14]!)
      false target).rank)

/-- The number of exterior cube coordinates, computed without expanding a row list. -/
def ordinaryRowCount (n : Nat) : Nat := n*(n-1)*(n-2)/6

def checkOrdinaryLower (i : Nat) : Bool :=
  let n := i + 14
  let size := ordinaryRowCount n
  let dim := 3*n-8
  let order := size/dim
  checkOrdinaryRank n order size (order*dim)

def checkOrdinaryUpper (i : Nat) : Bool :=
  let n := i + 14 + (if i < 2 then 0 else 1)
  let size := ordinaryRowCount n
  let dim := 3*n-8
  checkOrdinaryRank n ((size+dim-1)/dim) size size

/-- The executable Boolean for the 59 ordinary cubic registry entries. -/
def checkOrdinaryArchive : Bool :=
  (List.range 30).all checkOrdinaryLower && (List.range 29).all checkOrdinaryUpper

end
end BDD.NumericalReplay
