import BDdGLeanFormalization.Rank.NumericalReplay.Prime
import BDdGLeanFormalization.Rank.NestedPilot.Compute

namespace BDD.NumericalReplay

open NestedPilot

abbrev Graph := Array (Array Nat)

def chart (frame : Graph) (k n p : Nat) : Bool :=
  frame.size == k && (Array.range k).all fun i =>
    let row := frame[i]!
    row.size == n && row.all (· < p) &&
      (Array.range k).all fun j => row[j]! == (if i == j then 1 else 0)

def sameOrbit (frame : Graph) (orbit : Array Graph) (weights : Array Nat)
    (powers : Array Nat) (p : Nat) : Bool :=
  let n := weights.size
  orbit.size == n && (Array.range n).all fun t =>
    let point := orbit[t]!
    point.size == frame.size && (Array.range frame.size).all fun i =>
      point[i]!.size == n && (Array.range n).all fun j =>
        let character := (weights[j]!+n-weights[i]!)%n
        point[i]![j]! == (frame[i]![j]! * powers[t*character%n]!)%p

private def wedge (e : Exterior) (p : Nat) (frame : Graph) : Dense := Id.run do
  let mut previous : Dense := #[1]
  let mut deg := 0
  for v in frame do
    deg := deg+1
    let terms := e.terms[deg]!
    let mut next := Array.emptyWithCapacity (terms.size/deg)
    for i in [:terms.size/deg] do
      let mut sum := 0
      for j in [:deg] do
        let t := terms[i*deg+j]!
        let val := (v[t.axis]! * previous[t.parent]!.toNat)%p
        sum := sum + (if t.negative then p-val else val)
      next := next.push (sum%p).toUInt32
    previous := next
  return previous

private structure Cofactors where
  radial : Dense
  omitRows : Array Dense
  deriving Inhabited

private def cofactors (e : Exterior) (p : Nat) (frame : Graph) : Cofactors :=
  ⟨wedge e p frame, (Array.range frame.size).map (fun i => wedge e p (without frame i))⟩

private def tangent (e : Exterior) (rows : Array Nat) (p k n : Nat)
    (c : Cofactors) : Array Dense := Id.run do
  let d := k*(n-k)+1
  let terms := e.terms[k]!
  let mut columns := Array.replicate (rows.size*d) 0
  for r in [:rows.size] do
    let i := rows[r]!
    columns := columns.set! r c.radial[i]!
    for j in [:k] do
      let t := terms[i*k+j]!
      if t.axis < k then continue
      for omitted in [:k] do
        let v := c.omitRows[omitted]![t.parent]!
        let v := if t.negative && v != 0 then p.toUInt32-v else v
        let col := 1+omitted*(n-k)+t.axis-k
        columns := columns.set! (col*rows.size+r) v
  return (Array.range d).map fun i => columns.extract (i*rows.size) ((i+1)*rows.size)

structure CyclicInput where
  n : Nat
  k : Nat
  p : Nat
  groupOrder : Nat
  zeta : Nat
  weights : Array Nat
  seeds : Array Graph
  points : Array Graph
  orbits : Array (Array Graph)

def cyclic (input : CyclicInput) (orders : Array Nat) : IO (Nat × Array Nat) := do
  let {n,k,p,groupOrder,zeta,weights,seeds,points,orbits} := input
  unless groupOrder == n && k > 0 && k ≤ 10 && k < n && n < 63 &&
      p < 32768 && primeField p && n%p != 0 && weights.size == n && weights.all (· < n) &&
      zeta < p && powMod zeta n p == 1 &&
      (Array.range n).all (fun i => i == 0 || powMod zeta i p != 1) &&
      seeds.size == orbits.size && (seeds ++ points).all (chart · k n p) do
    throw (IO.userError "invalid cyclic header or graph chart")
  let powers := (Array.range n).map fun i => powMod zeta i p
  for i in [:seeds.size] do
    unless sameOrbit seeds[i]! orbits[i]! weights powers p do
      throw (IO.userError s!"cyclic orbit {i} does not match the stored points")
  let orbitPoints := n*seeds.size
  let maximum := orders.foldl max 0
  unless !orders.isEmpty && orders.all (fun r => orbitPoints ≤ r && r ≤ orbitPoints+points.size) do
    throw (IO.userError "invalid cyclic prefix")
  let e := Exterior.make ⟨k,n,n,weights,#[]⟩ true
  let seedCof := seeds.map (cofactors e p)
  let pointCof := (points.extract 0 (maximum-orbitPoints)).map (cofactors e p)
  let mut rowBlocks : Array (Array Nat) := Array.replicate n #[]
  for i in [:e.characters.size] do
    rowBlocks := rowBlocks.modify e.characters[i]! (·.push i)
  let d := k*(n-k)+1
  let mut orbitRank := 0
  let mut residual : Array Dense := Array.replicate ((maximum-orbitPoints)*d) #[]
  for i in [:n] do
    let rows := rowBlocks[i]!
    let mut block := PrimeState.empty rows.size p
    for cofs in seedCof do
      for col in tangent e rows p k n cofs do block := block.insert col
    orbitRank := orbitRank+block.rank
    let kept := block.keep
    if !kept.isEmpty then
      for j in [:pointCof.size] do
        let cols := tangent e rows p k n pointCof[j]!
        for a in [:cols.size] do
          let column := block.project kept cols[a]!
          residual := residual.modify (j*d+a) (· ++ column)
    IO.println s!"character {i+1}/{n}, rank {block.rank}, residual {kept.size}"
  let size := e.characters.size-orbitRank
  unless residual.all (·.size == size) do
    throw (IO.userError "cyclic quotient dimensions")
  let mut state := PrimeState.empty size p
  let mut ranks := #[]
  let mut used := 0
  for r in orders do
    let limit := (r-orbitPoints)*d
    unless used ≤ limit do throw (IO.userError "cyclic prefixes must be ordered")
    for j in [used:limit] do state := state.insert residual[j]!
    used := limit
    ranks := ranks.push (orbitRank+state.rank)
  return (e.characters.size, ranks)

end BDD.NumericalReplay
