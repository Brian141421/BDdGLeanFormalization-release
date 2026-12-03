import Lean

/- A compiled regression implementation. Its results are ordinary executable
observations, and this module exports no rank theorems. -/

abbrev Vec := Array Nat
abbrev Pivots := Array (Option Vec)
abbrev Blocks := Array Pivots

def clearPivots (basis : Pivots) (input : Vec) : Vec := Id.run do
  let mut x := input
  for p in [:basis.size] do
    let a := x[p]!
    if a != 0 then
      if let some v := basis[p]! then
        for j in [p:x.size] do
          x := x.set! j ((x[j]! + 3 - (a * v[j]!) % 3) % 3)
  return x

def insertColumn (basis : Pivots) (input : Vec) : Pivots × Bool := Id.run do
  let x := clearPivots basis input
  for p in [:x.size] do
    let a := x[p]!
    if a != 0 then
      let v := if a == 1 then x else x.map (fun b => (2*b)%3)
      return (basis.set! p (some v), true)
  return (basis, false)

def quotient (basis : Pivots) (v : Vec) : Vec := Id.run do
  let x := clearPivots basis v
  let mut out := #[]
  for i in [:x.size] do
    if basis[i]!.isNone then out := out.push x[i]!
  return out

def masksByDegree (n k : Nat) : Array (Array Nat) := Id.run do
  let mut masks := Array.replicate (k+1) #[]
  for m in [:2^n] do
    let mut card := 0
    for j in [:n] do
      if m.testBit j then card := card+1
    if card ≤ k then
      masks := masks.modify card (·.push m)
  return masks

def wedgeRows (n : Nat) (masks : Array (Array Nat)) (xs : Array Vec) : Vec := Id.run do
  let mut old := (Array.replicate (2^n) 0).set! 0 1
  for i in [:xs.size] do
    let mut next := Array.replicate (2^n) 0
    for m in masks[i+1]! do
      let mut total := 0
      let mut positive := (i % 2 == 0)
      for j in [:n] do
        if m.testBit j then
          let a := old[m-2^j]! * xs[i]![j]! % 3
          total := (total + (if positive then a else 3-a)) % 3
          positive := !positive
      next := next.set! m total
    old := next
  return old

def seedColumns (n k : Nat) (masks : Array (Array Nat))
    (blocks : Array (Array Nat)) (frame : Array Vec) : Array (Array Vec) := Id.run do
  let radial := wedgeRows n masks frame
  let mut cofactors := #[]
  for i in [:k] do
    let remaining := (frame.toList.zipIdx.filter (fun p => p.2 != i)).map Prod.fst
    cofactors := cofactors.push (wedgeRows n masks remaining.toArray)
  return blocks.map fun block => Id.run do
    let mut cols := #[block.map fun m => radial[m]!]
    for i in [:k] do
      for j in [k:n] do
        let v := block.map fun m => Id.run do
          if ! m.testBit j then return 0
          let mut odd := false
          for a in [j+1:n] do
            if m.testBit a then odd := !odd
          let value := cofactors[i]![m-2^j]!
          return if odd then (3-value)%3 else value
        cols := cols.push v
    return cols

def moveThrough (prev : Blocks) (cols : Array (Array Vec)) : Array (Array Vec) :=
  (Array.range (prev.size/2)).map fun i =>
    let j := i + prev.size/2
    (Array.range cols[i]!.size).map fun col =>
      quotient prev[i]! cols[i]![col]! ++ quotient prev[j]! cols[j]![col]!

structure StoredSeed where
  group : Nat
  rows : Array Vec
  deriving Lean.FromJson, Inhabited

structure StoredWitness where
  k : Nat
  n : Nat
  initial_group : Nat
  p : Nat
  weights : Vec
  accepted : Array StoredSeed
  critical_orders : Array Nat
  rank : Nat
  deriving Lean.FromJson, Inhabited

private def isPowerOfTwo (n : Nat) : Bool :=
  n > 0 && (n &&& (n-1)) == 0

def run (witness : StoredWitness) : IO Unit := do
  let k := witness.k
  let n := witness.n
  let order := witness.initial_group
  let weights := witness.weights
  let seeds := witness.accepted
  unless 1 ≤ k && k ≤ n && n ≤ 20 && witness.p == 3 && isPowerOfTwo order do
    throw (IO.userError "invalid header")
  unless weights.size == n && weights.all (· < order) do
    throw (IO.userError "invalid ambient weights")
  let mut previous := order
  for seed in seeds do
    unless isPowerOfTwo seed.group && seed.group ≤ previous && seed.rows.size == k do
      throw (IO.userError "invalid seed group or dimensions")
    previous := seed.group
    for i in [:k] do
      let row := seed.rows[i]!
      unless row.size == n && row.all (· < 3) do
        throw (IO.userError "invalid row")
      for j in [:k] do
        unless row[j]! == if i == j then 1 else 0 do
          throw (IO.userError "invalid pivot block")
  let start ← IO.monoMsNow
  let masks := masksByDegree n k
  let m := masks[k]!.size
  let d := k*(n-k)+1
  let lo := m/d
  let hi := (m+d-1)/d
  unless witness.critical_orders == #[lo, hi] && witness.rank == m do
    throw (IO.userError "claimed critical orders or rank disagree with the format")
  let mut raw := Array.replicate order #[]
  for mask in masks[k]! do
    let mut label := 0
    for j in [:n] do
      if mask.testBit j then label := label ^^^ weights[j]!
    raw := raw.modify label (·.push mask)
  let mut lengths := raw.map Array.size
  let mut past : Array Blocks := #[]
  let mut nextSeed := 0
  let mut g := order
  let mut points := 0
  let mut rank := 0
  let mut hitLower := lo == 0
  for _ in [:order] do
    let mut basis : Blocks := lengths.map (fun l => Array.replicate l none)
    while nextSeed < seeds.size && seeds[nextSeed]!.group == g do
      let mut cols := seedColumns n k masks raw seeds[nextSeed]!.rows
      for old in past do
        cols := moveThrough old cols
      for i in [:g] do
        let mut localBasis := basis[i]!
        for v in cols[i]! do
          let (out, added) := insertColumn localBasis v
          localBasis := out
          if added then rank := rank+1
        basis := basis.set! i localBasis
      points := points+g
      nextSeed := nextSeed+1
      if points == lo then hitLower := rank == lo*d
    IO.println s!"group {g} points {points} rank {rank}"
    if g == 1 then break
    g := g/2
    lengths := (Array.range g).map fun i =>
      (basis[i]!.filter Option.isNone).size + (basis[i+g]!.filter Option.isNone).size
    past := past.push basis
  unless nextSeed == seeds.size && points == hi && hitLower && rank == m do
    throw (IO.userError "critical rank or prefix mismatch")
  IO.println s!"Gr({k},{n}) r={lo},{hi} rank={lo*d},{rank} elapsed_ms={(← IO.monoMsNow)-start}"

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected one JSON witness")
  let data ← IO.FS.readFile path
  match Lean.Json.parse data >>= Lean.fromJson? with
  | .ok witness => run witness
  | .error message => throw (IO.userError message)
