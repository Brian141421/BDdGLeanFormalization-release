import BDdGLeanFormalization.Rank.NumericalReplay.Binary

namespace BDD.NumericalReplay

abbrev Dense := Array UInt32

structure PrimeState where
  size : Nat
  prime : UInt32
  pivots : Array Dense
  rank : Nat := 0

def PrimeState.empty (n p : Nat) : PrimeState :=
  ⟨n, p.toUInt32, Array.replicate n #[], 0⟩

def powMod (a e p : Nat) : Nat := Id.run do
  let mut v := a%p
  let mut r := 1
  for i in [:e.log2+1] do
    if e.testBit i then r := r*v%p
    v := v*v%p
  return r

def primeField (p : Nat) : Bool := Id.run do
  if p < 2 || p ≥ 2^31 then return false
  for i in [2:p] do
    if i*i > p then break
    if p%i == 0 then return false
  return true

private def reduceSmall (p scale : UInt32) (pivot : @& Dense)
    (i : Nat) : Nat → Dense → Dense
  | 0, x => x
  | fuel+1, x =>
    if hx : i < x.size then
      if hp : i < pivot.size then
        let v := (x[i]'hx + scale * pivot[i]'hp) % p
        reduceSmall p scale pivot (i+1) fuel (x.set i v hx)
      else x
    else x

private def reduceWide (p scale : UInt64) (pivot : @& Dense)
    (i : Nat) : Nat → Dense → Dense
  | 0, x => x
  | fuel+1, x =>
    if hx : i < x.size then
      if hp : i < pivot.size then
        let v := (x[i]'hx |>.toUInt64) + scale * (pivot[i]'hp |>.toUInt64)
        reduceWide p scale pivot (i+1) fuel (x.set i (v%p).toUInt32 hx)
      else x
    else x

@[inline] private def reduce (p a : UInt32) (x pivot : Dense) (i : Nat) : Dense :=
  if p < 65536 then reduceSmall p (p-a) pivot i (x.size-i) x
  else reduceWide p.toUInt64 (p-a).toUInt64 pivot i (x.size-i) x

def PrimeState.insert (s : PrimeState) (x : Dense) : PrimeState := Id.run do
  let mut x := x
  let p := s.prime.toNat
  for i in [:s.size] do
    let a := x[i]!
    if a == 0 then continue
    let pivot := s.pivots[i]!
    if pivot.isEmpty then
      let inv := powMod a.toNat (p-2) p
      for j in [i:s.size] do
        x := x.set! j ((x[j]!.toNat*inv)%p).toUInt32
      return { s with pivots := s.pivots.set! i x, rank := s.rank+1 }
    x := reduce s.prime a x pivot i
  return s

def PrimeState.keep (s : PrimeState) : Array Nat :=
  (Array.range s.size).filter (fun i => s.pivots[i]!.isEmpty)

def PrimeState.project (s : PrimeState) (keep : Array Nat) (x : Dense) : Dense := Id.run do
  let mut x := x
  for i in [:s.size] do
    let a := x[i]!
    let pivot := s.pivots[i]!
    if a != 0 && !pivot.isEmpty then x := reduce s.prime a x pivot i
  return keep.map (fun i => x[i]!)

end BDD.NumericalReplay
