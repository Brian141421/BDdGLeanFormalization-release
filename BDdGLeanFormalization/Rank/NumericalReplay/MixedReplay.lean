module

public import BDdGLeanFormalization.Rank.NumericalReplay.Binary
public import BDdGLeanFormalization.Trivector.ArchivedCubicData

namespace BDD.NumericalReplay
@[expose] public section

/-- Enforce the chart and its allowed support on the archived binary words. -/
def normalizeCubicRow (word base i forbidden : Nat) : Nat :=
  let chart := (word ^^^ (word &&& (7 <<< base))) ||| (1 <<< (base+i))
  chart ^^^ (chart &&& forbidden)

def normalizedCubicPoints (r : Nat) (data : Array Frame) (base index forbidden : Nat → Nat) :
    Array Frame :=
  Array.ofFn (n := r) fun t =>
    Array.ofFn (n := 3) fun i =>
      normalizeCubicRow ((data[index t.val]!)[i.val]!) (base t.val) i.val (forbidden t.val)

def checkMixedRank (n : Nat) (both : Bool) (points : Array Frame) (target : Nat) : Bool :=
  let rows := mixedRows n both
  checkBinaryRows rows n 3 rows.size &&
    decide (target ≤ (binaryGraphRun rows 3 n points.size points false target).rank)

def cubicInside (n : Nat) : Nat :=
  let m := n-27
  ((9*m*m-3*m)/2+5)/81

def mixedPoints (n e : Nat) : Array Frame :=
  let left := cubicInside n
  let free := 3*n-41
  normalizedCubicPoints (left+e+free) (Trivector.ArchivedCubicData.oneBlock[n-31]!)
    (fun t => if t < left+e then 27 else 0)
    (fun t => if left ≤ t && t < left+e then left+free
      else if left+e ≤ t then t-e else t)
    (fun t => if t < left+e then cubicLeftMask else 0)

def monitoredPoints : Array Frame :=
  normalizedCubicPoints 161 Trivector.ArchivedCubicData.monitored
    (fun t => if t < 40 then 27 else 0) id
    (fun t => if t < 40 then cubicLeftMask else if t < 80 then cubicRightMask else 0)

def checkOneBlock (n e : Nat) : Bool :=
  let size := ordinaryRowCount n - ordinaryRowCount (n-27)
  let defect := ((9*n*n-3*n)/2+5)%81
  checkMixedRank n false (mixedPoints n e) (if e == 0 then size-defect else size)

/-- Evaluate the monitored check and both one-block orders for each dimension.
The verified archive uses the monitored dimension 54 and dimensions 31 through 57. -/
def checkMixedBatch (monitoredDimension : Nat) (dimensions : List Nat) : Bool :=
  checkMixedRank monitoredDimension true monitoredPoints 18954 &&
    dimensions.all (fun n => checkOneBlock n 0 && checkOneBlock n 1)

end
end BDD.NumericalReplay
