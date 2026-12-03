import Std.Data.HashSet

namespace BDD.NumericalReplay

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

private def wedge (vs : Frame) : Array Nat := Id.run do
  let mut out := #[0]
  for v in vs do
    let mut next : Std.HashSet Nat := {}
    for a in out do
      let mut rest := v ^^^ (v &&& a)
      for _ in [:v.log2+1] do
        if rest == 0 then break
        let low := 1 <<< (rest ^^^ (rest-1)).log2
        let t := a ||| low
        next := if next.contains t then next.erase t else next.insert t
        rest := rest-low
    out := next.toArray
  return out

structure BinaryState where
  indices : Std.HashMap Nat Nat
  pivots : Array Nat
  rank : Nat := 0
  count : Nat := 0

def BinaryState.empty (rows : Array Nat) : BinaryState := Id.run do
  let mut indices := Std.HashMap.emptyWithCapacity rows.size
  for i in [:rows.size] do indices := indices.insert rows[i]! i
  return ⟨indices, Array.replicate rows.size 0, 0, 0⟩

def BinaryState.push (s : BinaryState) (target : Nat) (terms : Array Nat)
    (axis : Option Nat := none) : BinaryState := Id.run do
  let s := { s with count := s.count+1 }
  if s.rank >= target then return s
  let mut words : Array UInt64 := Array.replicate ((s.pivots.size+63)/64) 0
  for term in terms do
    let mut term := term
    if let some j := axis then
      if term.testBit j then continue
      term := term ||| (1 <<< j)
    if let some i := s.indices[term]? then
      words := words.modify (i/64) (· ||| (1 <<< (i%64).toUInt64))
  let mut x := 0
  for i in [:words.size] do x := (x <<< 64) ||| words[words.size-1-i]!.toNat
  for _ in [:s.pivots.size] do
    if x == 0 then break
    let p := x.log2
    let old := s.pivots[p]!
    if old == 0 then
      return { s with pivots := s.pivots.set! p x, rank := s.rank+1 }
    x := x ^^^ old
  return s

def without (xs : Array α) (i : Nat) : Array α :=
  xs.extract 0 i ++ xs.extract (i+1) xs.size

def BinaryState.graph (s : BinaryState) (target n : Nat) (frame : Frame)
    (adapted : Bool) : BinaryState := Id.run do
  let k := frame.size
  let mut s := s
  if adapted then s := s.push target (wedge frame)
  for i in [:k] do
    let cofactor := if s.rank < target then wedge (without frame i) else #[]
    for j in [if adapted then k else 0:n] do
      s := s.push target cofactor (some j)
  return s

def BinaryState.cone (s : BinaryState) (target n : Nat) (frame : Frame)
    (paired : Bool) : BinaryState := Id.run do
  let k := frame.size
  let mut s := s
  if paired then
    s := s.push target (wedge frame)
    for i in [k-2:k] do
      let cofactor := if s.rank < target then wedge (without frame i) else #[]
      for j in [k:n] do s := s.push target cofactor (some j)
  else
    let terms := if s.rank < target then wedge frame else #[]
    for j in [k:n] do s := s.push target terms (some j)
  return s

def BinaryState.cubicSeed (s : BinaryState) (target n : Nat) (tag : String) (frame : Frame) :
    BinaryState :=
  match tag with
  | "A" => s.cone target n frame false
  | "B" => (Array.range 4).foldl
      (fun state i => state.push target (if state.rank < target then wedge (without frame i) else #[])) s
  | _ => s.graph target n frame true

end BDD.NumericalReplay
