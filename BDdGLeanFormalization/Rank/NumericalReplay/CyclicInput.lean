module

public import BDdGLeanFormalization.Rank.NumericalReplay.Prime

namespace BDD.NumericalReplay

@[expose] public section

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

def cyclicPowers (n p zeta : Nat) : Array Nat :=
  (Array.range n).map (fun i => powMod zeta i p)

def cyclicRootOK (n p zeta : Nat) : Bool :=
  zeta < p && powMod zeta n p == 1 &&
    (Array.range n).all (fun i => i == 0 || powMod zeta i p != 1)

def CyclicInput.headerOK (input : CyclicInput) : Bool :=
  let {n,k,p,groupOrder,zeta,weights,seeds,points,orbits} := input
  (groupOrder == n && k > 0 && k ≤ 10 && k < n && n < 63 &&
      p < 32768 && primeField p && n%p != 0) &&
    (weights.size == n && weights.all (· < n)) &&
    cyclicRootOK n p zeta &&
    (seeds.size == orbits.size && (seeds ++ points).all (chart · k n p))

/-- Frame order used by cyclic witnesses: all complete seed orbits, then
the ordinary prefix. -/
def CyclicInput.frameAt (input : CyclicInput) (t : Nat) : Graph :=
  if t < input.n*input.seeds.size then (input.orbits[t/input.n]!)[t%input.n]!
  else input.points[t-input.n*input.seeds.size]!

/-- Compare a cyclic input prefix with the packed coordinates in the rank registry. -/
def CyclicInput.packedPrefixOK (input : CyclicInput) (order bits : Nat)
    (packed : Array (Array Nat)) : Bool :=
  order ≤ packed.size && (Array.range order).all fun t =>
    let frame := input.frameAt t
    (Array.range input.k).all fun i =>
      (Array.range input.n).all fun j =>
        (frame[i]!)[j]! == (((packed[t]!)[i]!) >>> (bits*j)) % 2^bits

end
end BDD.NumericalReplay
