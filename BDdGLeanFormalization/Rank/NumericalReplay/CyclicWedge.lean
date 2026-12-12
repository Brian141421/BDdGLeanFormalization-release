module

public import BDdGLeanFormalization.Rank.NestedPilot.Table
public import BDdGLeanFormalization.Rank.NumericalReplay.CyclicInput

namespace BDD.NumericalReplay

open NestedPilot

@[expose] public section

def levelSize (e : Exterior) (d : Nat) : Nat :=
  if d == 0 then 1 else e.terms[d]!.size / d

@[inline] def termAt (e : Exterior) (d i j : Nat) : Term :=
  e.terms[d]![i*d+j]!

/-- Each pointer must delete precisely the selected axis, preserving the
order of the others. Degree zero has one coordinate, the empty minor. -/
def checkParents (e : Exterior) (k : Nat) : Bool :=
  k < e.terms.size && (Array.range k).all fun d =>
    let width := d+1
    (Array.range (levelSize e width)).all fun i =>
      (Array.range width).all fun j =>
        let t := termAt e width i j
        t.parent < levelSize e d &&
          t.negative == ((d+j)%2 == 1) &&
          (Array.range d).all fun b =>
            (termAt e d t.parent b).axis ==
              (termAt e width i (if b < j then b else b+1)).axis

def sumTerms (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j+1 => sumTerms f j + f j

def supportCode (e : Exterior) (k i : Nat) : Nat :=
  sumTerms (fun j => 2^(termAt e k i j).axis) k

/-- Check the top-level coordinates independently of the colex generator.
Strict increase of the codes excludes duplicate supports. -/
def checkExteriorRows (e : Exterior) (n k expected : Nat) (code : Nat → Nat) : Bool :=
  levelSize e k == expected && e.characters.size == expected &&
  (Array.range (levelSize e k)).all fun i =>
    ((Array.range k).all fun j =>
      let a := (termAt e k i j).axis
      a < n && (j+1 == k || a < (termAt e k i (j+1)).axis)) &&
    (i+1 == levelSize e k || supportCode e k i < supportCode e k (i+1)) &&
    e.characters[i]! == code i

def checkCyclicRows (e : Exterior) (n k expected : Nat) (weights : Array Nat) : Bool :=
  checkExteriorRows e n k expected fun i => (sumTerms (fun j => weights[(termAt e k i j).axis]!) k)%n

def wedgePrefix (e : Exterior) (p : Nat) (frame : Graph) : Nat → Dense
  | 0 => #[1]
  | d+1 =>
    let previous := wedgePrefix e p frame d
    let row := frame[d]!
    Array.ofFn (n := levelSize e (d+1)) fun i =>
      let sum := sumTerms (fun j =>
        let t := termAt e (d+1) i.val j
        let v := (row[t.axis]! * previous[t.parent]!.toNat)%p
        if t.negative then p-v else v) (d+1)
      (sum%p).toUInt32

def signedCofactor (p : Nat) (negative : Bool) (v : UInt32) : UInt32 :=
  if negative && v != 0 then p.toUInt32-v else v

def cyclicWedge (e : Exterior) (p : Nat) (frame : Graph) : Dense :=
  wedgePrefix e p frame frame.size

end
end BDD.NumericalReplay
