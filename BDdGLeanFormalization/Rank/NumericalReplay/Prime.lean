module

public import BDdGLeanFormalization.Rank.NumericalReplay.Binary

namespace BDD.NumericalReplay
@[expose] public section

abbrev Dense := Array UInt32

structure PrimeState where
  size : Nat
  prime : UInt32
  pivots : Array Dense
  rank : Nat := 0

def PrimeState.empty (n p : Nat) : PrimeState :=
  ⟨n, p.toUInt32, Array.replicate n #[], 0⟩

/-- Binary exponentiation with an explicit bound on the number of bits. -/
def powModAux (p : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | fuel+1, e, a, acc =>
    powModAux p fuel (e/2) (a*a%p) (if e%2 == 0 then acc else acc*a%p)

def powMod (a e p : Nat) : Nat := powModAux p (e.log2+1) e (a%p) 1

def primeField (p : Nat) : Bool := Id.run do
  if p < 2 || p ≥ 2^31 then return false
  for i in [2:p] do
    if i*i > p then break
    if p%i == 0 then return false
  return true

/-- Update consecutive coordinates in place, starting at the indicated row. -/
@[specialize] def updateSuffix (f : Nat → UInt32 → UInt32) (i : Nat) :
    Nat → Dense → Dense
  | 0, x => x
  | fuel+1, x =>
    if h : i < x.size then
      updateSuffix f (i+1) fuel (x.set i (f i x[i]) h)
    else x

@[inline] def reduceSmall (p scale : UInt32) (pivot : @& Dense)
    (i fuel : Nat) (x : Dense) : Dense :=
  updateSuffix (fun j v => (v + scale * pivot[j]!) % p) i
    (min fuel (pivot.size-i)) x

@[inline] def reduceWide (p scale : UInt64) (pivot : @& Dense)
    (i fuel : Nat) (x : Dense) : Dense :=
  updateSuffix (fun j v => ((v.toUInt64 + scale * pivot[j]!.toUInt64)%p).toUInt32) i
    (min fuel (pivot.size-i)) x

@[inline] def reduce (p a : UInt32) (x pivot : Dense) (i : Nat) : Dense :=
  if p < 65536 then reduceSmall p (p-a) pivot i (x.size-i) x
  else reduceWide p.toUInt64 (p-a).toUInt64 pivot i (x.size-i) x

/-- Scale a column from the first potentially nonzero row. -/
def normalize (p inv start : Nat) (x : Dense) : Dense :=
  updateSuffix (fun _ v => ((v.toNat*inv)%p).toUInt32) start (x.size-start) x

def PrimeState.insertFrom (s : PrimeState) (i : Nat) : Nat → Dense → PrimeState
  | 0, _ => s
  | fuel+1, x =>
    let a := x[i]!
    if a == 0 then s.insertFrom (i+1) fuel x
    else
      let pivot := s.pivots[i]!
      if pivot.isEmpty then
        let p := s.prime.toNat
        let inv := powMod a.toNat (p-2) p
        { s with pivots := s.pivots.set! i (normalize p inv i x), rank := s.rank+1 }
      else s.insertFrom (i+1) fuel (reduce s.prime a x pivot i)

def PrimeState.insert (s : PrimeState) (x : Dense) : PrimeState := s.insertFrom 0 s.size x

def PrimeState.insertAll (s : PrimeState) (columns : Array Dense) : PrimeState :=
  columns.foldl PrimeState.insert s

def PrimeState.keep (s : PrimeState) : Array Nat :=
  (Array.range s.size).filter (fun i => s.pivots[i]!.isEmpty)

@[inline] def PrimeState.eliminateStep (s : PrimeState) (x : Dense) (i : Nat) : Dense :=
  let a := x[i]!
  let pivot := s.pivots[i]!
  if a != 0 && !pivot.isEmpty then reduce s.prime a x pivot i else x

/-- Clear all occupied rows, retaining the original coordinate space. -/
def PrimeState.eliminate (s : PrimeState) (x : Dense) : Dense :=
  (Array.range s.size).foldl s.eliminateStep x

def PrimeState.project (s : PrimeState) (keep : Array Nat) (x : Dense) : Dense :=
  let eliminated := s.eliminate x
  keep.map (fun i => eliminated[i]!)

end
end BDD.NumericalReplay
