module

public import Std.Data.HashSet

namespace BDD.NumericalReplay
@[expose] public section

abbrev Frame := Array Nat

def choose (n k : Nat) : Nat := Id.run do
  let mut result := 1
  for i in [:k] do result := (result * (n-i))/(i+1)
  return result

/-- Fixed cardinality masks in increasing colexicographic order. -/
def masks (n k : Nat) : Array Nat := Id.run do
  if k == 0 then return #[0]
  let count := choose n k
  let mut mask := (1 <<< k)-1
  let mut result := Array.emptyWithCapacity count
  for _ in [:count] do
    result := result.push mask
    let low := 1 <<< (mask ^^^ (mask-1)).log2
    let next := mask+low
    mask := next ||| (((mask ^^^ next)/low) >>> 2)
  return result

/-- The number of exterior cube coordinates, computed without expanding a row list. -/
def ordinaryRowCount (n : Nat) : Nat := n*(n-1)*(n-2)/6

def cubicLeftMask : Nat := (1 <<< 27) - 1
def cubicRightMask : Nat := cubicLeftMask <<< 27

def mixedRows (n : Nat) (both : Bool) : Array Nat :=
  (masks n 3).filter (fun m => m &&& cubicLeftMask != 0 &&
    (!both || m &&& cubicRightMask != 0))

/-- Add one occurrence of an exterior mask over the binary field. -/
def toggleMask (support : Std.HashSet Nat) (mask : Nat) : Std.HashSet Nat :=
  if support.contains mask then support.erase mask else support.insert mask

/-- Whether a vector supplies an axis which is absent from the existing mask. -/
def wedgeEligible (vector term axis : Nat) : Bool :=
  vector.testBit axis && !term.testBit axis

/-- Add all terms obtained by extending one existing mask. -/
def extendMask (vector term : Nat) (support : Std.HashSet Nat) : Std.HashSet Nat :=
  (Array.range (vector.log2 + 1)).foldl (fun next axis =>
    if wedgeEligible vector term axis then toggleMask next (term ||| (1 <<< axis)) else next)
    support

/-- Compute one exterior multiplication in sparse binary coordinates. -/
def wedgeStep (terms : Array Nat) (vector : Nat) : Array Nat :=
  (terms.foldl (fun next term => extendMask vector term next) (∅ : Std.HashSet Nat)).toArray

def binaryWedge (vs : Frame) : Array Nat :=
  vs.foldl wedgeStep #[0]

structure BinaryState where
  indices : Std.HashMap Nat Nat
  pivots : Array Nat
  rank : Nat := 0
  count : Nat := 0

def BinaryState.empty (rows : Array Nat) : BinaryState :=
  let indices := (Array.range rows.size).foldl
    (fun indices i => indices.insert rows[i]! i) (Std.HashMap.emptyWithCapacity rows.size)
  ⟨indices, Array.replicate rows.size 0, 0, 0⟩

/-- Reduce a packed column against the occupied leading-bit pivots. -/
def findPackedPivot (pivots : @& Array Nat) : Nat → Nat → Option (Nat × Nat)
  | 0, _ => none
  | fuel+1, x =>
    if x == 0 then none
    else
      let p := x.log2
      let old := pivots[p]!
      if old == 0 then some (p, x) else findPackedPivot pivots fuel (x ^^^ old)

/-- Insert a packed column into the pivot table, if it supplies a new pivot. -/
def BinaryState.insertPacked (s : BinaryState) (x : Nat) : BinaryState :=
  match findPackedPivot s.pivots s.pivots.size x with
  | none => s
  | some (p, y) => { s with pivots := s.pivots.set! p y, rank := s.rank+1 }

/-- Assemble little-endian 64-bit limbs into one arbitrary-width binary column. -/
def assembleWords (words : Array UInt64) : Nat :=
  words.foldr (fun word high => word.toNat ||| (high <<< 64)) 0

/-- Resolve an exterior term to its row in the selected coordinate system. -/
def BinaryState.coordinateIndex (s : BinaryState) (axis : Option Nat) (term : Nat) :
    Option Nat :=
  match axis with
  | none => s.indices[term]?
  | some j => if term.testBit j then none else s.indices[term ||| (1 <<< j)]?

/-- Set the indicated bit in the array of little-endian limbs. -/
def markPackedBit (words : Array UInt64) (i : Nat) : Array UInt64 :=
  words.modify (i / 64) (· ||| (1 <<< (i % 64).toUInt64))

/-- Pack the selected exterior coordinates into the binary pivot routine's input. -/
def BinaryState.packColumn (s : BinaryState) (terms : Array Nat)
    (axis : Option Nat := none) : Nat :=
  let words := Array.replicate ((s.pivots.size + 63) / 64) (0 : UInt64)
  assembleWords (terms.foldl (fun words term =>
    match s.coordinateIndex axis term with
    | none => words
    | some i => markPackedBit words i) words)

def BinaryState.push (s : BinaryState) (target : Nat) (terms : Array Nat)
    (axis : Option Nat := none) : BinaryState :=
  let next := { s with count := s.count+1 }
  if s.rank >= target then next
  else next.insertPacked (s.packColumn terms axis)

def without (xs : Array α) (i : Nat) : Array α :=
  xs.extract 0 i ++ xs.extract (i+1) xs.size

def BinaryState.graph (s : BinaryState) (target n : Nat) (frame : Frame)
    (adapted : Bool) : BinaryState :=
  let k := frame.size
  let start := if adapted then k else 0
  let state := if adapted then s.push target (binaryWedge frame) else s
  (Array.range k).foldl (fun state i =>
    if target ≤ state.rank then { state with count := state.count + (n-start) }
    else
      let cofactor := binaryWedge (without frame i)
      (Array.range' start (n-start)).foldl
        (fun state j => state.push target cofactor (some j)) state) state


/-- The runtime colex enumeration is checked by adjacent comparisons. -/
def increasingMasks : List Nat → Bool
  | a :: b :: rest => (a < b) && increasingMasks (b :: rest)
  | _ => true

/-- Validate the size and coordinate masks of an exterior-row enumeration. -/
def checkBinaryRows (rows : Array Nat) (n k expected : Nat) : Bool :=
  rows.size == expected && increasingMasks rows.toList &&
    rows.all (fun m => m < 2 ^ n && ((List.finRange n).countP (fun i => m.testBit i.val) == k))

/-- Run full or adapted replacement columns through the same packed elimination. -/
def binaryGraphRun (rows : Array Nat) (k n r : Nat) (points : Array Frame)
    (adapted : Bool) (target : Nat) : BinaryState :=
  (Array.range r).foldl (fun s i =>
    s.graph target n (Array.ofFn (n := k) (fun j => points[i]![j.val]!)) adapted)
      (BinaryState.empty rows)

/-- Compute the pivot count for a fixed prefix of binary graph frames. -/
def directRank (rows : Array Nat) (k n r : Nat) (points : Array Frame) : Nat :=
  (binaryGraphRun rows k n r points true rows.size).rank

/-- Append each coordinate axis outside the identity chart to a cofactor. -/
def BinaryState.coneAxes (s : BinaryState) (target start n : Nat)
    (cofactor : Frame) : BinaryState :=
  let terms := if s.rank < target then binaryWedge cofactor else #[]
  (Array.range' start (n-start)).foldl (fun state j => state.push target terms (some j)) s

def BinaryState.cone (s : BinaryState) (target n : Nat) (frame : Frame)
    (paired : Bool) : BinaryState :=
  let k := frame.size
  if paired then
    (Array.range' (k-2) (k-(k-2))).foldl
      (fun state i => state.coneAxes target k n (without frame i))
      (s.push target (binaryWedge frame))
  else
    s.coneAxes target k n frame

def BinaryState.cubicSeed (s : BinaryState) (target n : Nat) (tag : String) (frame : Frame) :
    BinaryState :=
  match tag with
  | "A" => s.cone target n frame false
  | "B" => (Array.range 4).foldl
      (fun state i => state.push target (if state.rank < target then binaryWedge (without frame i) else #[])) s
  | _ => s.graph target n frame true

end
end BDD.NumericalReplay
