import Init.Data.UInt.Log2

namespace BDD.NestedPilot

structure Seed where
  group : Nat
  rows : Array (Array Nat)
  deriving BEq, DecidableEq, Inhabited

structure Input where
  degree : Nat
  dimension : Nat
  group : Nat
  weights : Array Nat
  seeds : Array Seed
  deriving BEq, DecidableEq

private abbrev Words := Array UInt32

@[inline] def addOne (a b c d : UInt32) : UInt32 :=
  (a &&& ~~~(c ||| d)) ||| (~~~(a ||| b) &&& c) ||| (b &&& d)

@[inline] def addTwo (a b c d : UInt32) : UInt32 :=
  (b &&& ~~~(c ||| d)) ||| (~~~(a ||| b) &&& d) ||| (a &&& c)

@[inline] private def bit (i : Nat) : UInt32 := 1 <<< (i % 32).toUInt32

@[inline] private def firstBit (w : UInt32) : Nat :=
  (w &&& (0 - w)).log2.toNat

private structure Elim where
  size : Nat
  pivots : Array Words
  pivotMask : Words
  rank : Nat := 0
  deriving Inhabited

private def Elim.empty (n : Nat) : Elim :=
  ⟨n, Array.replicate n #[], Array.replicate ((n+31)/32) 0, 0⟩

/-- The guarded indexing proofs erase to direct array reads and writes.
The recursion avoids a monadic iterator in the innermost word loop. -/
def clearWords (pivot : @& Words) (swap : Bool) (i : Nat) :
    Nat → Words → Words
  | 0, x => x
  | fuel+1, x =>
    if hx : i+1 < x.size then
      if hp : i+1 < pivot.size then
        let a := x[i]'(by omega)
        let b := x[i+1]'hx
        let c := pivot[i]'(by omega)
        let d := pivot[i+1]'hp
        let y := x.set i (if swap then addOne a b d c else addOne a b c d) (by omega)
        let z := y.set (i+1) (if swap then addTwo a b d c else addTwo a b c d) (by simpa [y])
        clearWords pivot swap (i+2) fuel z
      else x
    else x

@[inline] private def clear (x pivot : Words) (p : Nat) : Words :=
  let w := 2 * (p / 32)
  clearWords pivot (x[w+1]! &&& bit p == 0) w ((x.size-w)/2) x

private def Elim.insert (e : Elim) (x : Words) : Elim := Id.run do
  let mut x := x
  for i in [0:x.size:2] do
    for _ in [:32] do
      let occupied := x[i]! ||| x[i+1]!
      if occupied == 0 then break
      let p := 16*i + firstBit occupied
      let old := e.pivots[p]!
      if old.isEmpty then
        if x[i+1]! &&& bit p != 0 then
          for j in [i:x.size:2] do
            let a := x[j]!
            x := (x.set! j x[j+1]!).set! (j+1) a
        return { e with
          pivots := e.pivots.set! p x
          pivotMask := e.pivotMask.modify (p/32) (· ||| bit p)
          rank := e.rank+1 }
      x := clear x old p
  return e

private def Elim.keep (e : Elim) : Array Nat :=
  (Array.range e.size).filter (fun i => e.pivots[i]!.isEmpty)

private def Elim.project (e : Elim) (keep : Array Nat) (x y : Words)
    (offset : Nat) : Words := Id.run do
  let mut x := x
  let mut y := y
  for i in [:e.pivotMask.size] do
    let w := 2*i
    let mask := e.pivotMask[i]!
    for _ in [:32] do
      let occupied := (x[w]! ||| x[w+1]!) &&& mask
      if occupied == 0 then break
      let p := 32*i + firstBit occupied
      x := clear x e.pivots[p]! p
  for j in [:keep.size] do
    let p := keep[j]!
    let w := 2*(p/32)
    let q := offset+j
    let v := 2*(q/32)
    if x[w]! &&& bit p != 0 then
      y := y.set! v (y[v]! ||| bit q)
    else if x[w+1]! &&& bit p != 0 then
      y := y.set! (v+1) (y[v+1]! ||| bit q)
  return y

private structure Level where
  blocks : Array Elim
  keep : Array (Array Nat)

private def wordCount (n : Nat) : Nat := 2*((n+31)/32)

private def Level.project (level : Level) (columns : Array (Array Words)) :
    Array (Array Words) := Id.run do
  let half := level.blocks.size/2
  let mut next := Array.emptyWithCapacity half
  for i in [:half] do
    let j := i+half
    let left := level.keep[i]!
    let right := level.keep[j]!
    let empty := Array.replicate (wordCount (left.size+right.size)) 0
    let a := level.blocks[i]!
    let b := level.blocks[j]!
    let lc := columns[i]!
    let rc := columns[j]!
    next := next.push (lc.mapIdx fun col x =>
      b.project right rc[col]! (a.project left x empty 0) left.size)
  return next

structure Term where
  parent : Nat
  axis : Nat
  negative : Bool
  deriving Inhabited

structure Exterior where
  terms : Array (Array Term)
  characters : Array Nat
  positions : Array Nat
  sizes : Array Nat

def Exterior.make (input : Input) (cyclic : Bool := false) : Exterior := Id.run do
  let n := input.dimension
  let k := input.degree
  let mut choose := #[Array.ofFn (n := 11) (fun i => if i.val == 0 then 1 else 0)]
  for j in [1:n+1] do
    let prev := choose[j-1]!
    choose := choose.push (#[1] ++ (Array.range 10).map fun i => prev[i]! + prev[i+1]!)
  let mut terms := #[#[]]
  let mut characters := #[]
  let mut positions := #[]
  let mut sizes := Array.replicate input.group 0
  for degree in [1:k+1] do
    let mut mask : UInt64 := (1 <<< degree.toUInt64) - 1
    let mut level := Array.emptyWithCapacity (choose[n]![degree]! * degree)
    for _ in [:choose[n]![degree]!] do
      let mut axes : Array Nat := Array.emptyWithCapacity degree
      let mut rest := mask
      let mut character := 0
      for _ in [:degree] do
        let j := ((rest &&& (0-rest)).log2).toNat
        if degree == k then
          let w := input.weights[j]!
          character := if cyclic then (character+w)%input.group else character ^^^ w
        axes := axes.push j
        rest := rest &&& (rest-1)
      if degree == k then
        characters := characters.push character
        let row := sizes[character]!
        positions := positions.push row
        sizes := sizes.set! character (row+1)
      -- Prefix and suffix sums of the colex indices of the deleted subsets.
      let mut suffix := 0
      for b in [1:degree] do suffix := suffix + choose[axes[b]!]![b]!
      let mut prefixSum := 0
      for b in [:degree] do
        level := level.push ⟨prefixSum+suffix, axes[b]!, (degree-1-b)%2 == 1⟩
        if b+1 < degree then
          suffix := suffix - choose[axes[b+1]!]![b+1]!
          prefixSum := prefixSum + choose[axes[b]!]![b+1]!
      let lowest := mask &&& (0-mask)
      let next := mask + lowest
      mask := next ||| (((mask ^^^ next)/lowest) >>> 2)
    terms := terms.push level
  return ⟨terms, characters, positions, sizes⟩

private def Exterior.wedge (e : Exterior) (seed : Seed) (omitted : Nat) : ByteArray := Id.run do
  let mut values := ByteArray.empty.push 1
  let mut degree := 0
  for i in [:seed.rows.size] do
    if i != omitted then
      degree := degree+1
      let row := seed.rows[i]!
      let terms := e.terms[degree]!
      let mut next := ByteArray.emptyWithCapacity (terms.size/degree)
      for j in [:terms.size/degree] do
        let mut v := 0
        for b in [:degree] do
          let t := terms[j*degree+b]!
          let w := row[t.axis]! * values[t.parent]!.toNat
          v := v + (if t.negative then 6-w else w)
        next := next.push (v%3).toUInt8
      values := next
  return values

@[inline] private def put (blocks : Array Words) (g width col row value : Nat) : Array Words :=
  if value == 0 then blocks else
    blocks.modify g fun block =>
      let ix := col*width + 2*(row/32) + (value-1)
      block.set! ix (block[ix]! ||| bit row)

private def Exterior.columns (e : Exterior) (input : Input) (seed : Seed) :
    Array (Array Words) := Id.run do
  let k := input.degree
  let h := input.dimension-k
  let cols := k*h+1
  let widths := e.sizes.map wordCount
  let mut blocks := widths.map fun w => Array.replicate (w*cols) 0
  let radial := e.wedge seed k
  for i in [:radial.size] do
    let g := e.characters[i]!
    blocks := put blocks g widths[g]! 0 e.positions[i]! radial[i]!.toNat
  let terms := e.terms[k]!
  for j in [:k] do
    let cofactor := e.wedge seed j
    for i in [:e.characters.size] do
      let g := e.characters[i]!
      let w := widths[g]!
      let row := e.positions[i]!
      for a in [:k] do
        let t := terms[i*k+a]!
        if k ≤ t.axis then
          let v := cofactor[t.parent]!.toNat
          let v := if t.negative && v != 0 then 3-v else v
          blocks := put blocks g w (1+j*h+t.axis-k) row v
  return blocks.mapIdx fun i block =>
    let w := widths[i]!
    (Array.range cols).map fun j => block.extract (j*w) ((j+1)*w)

private def powerOfTwo (a : Nat) : Bool := a != 0 && a &&& (a-1) == 0

def valid (input : Input) : Bool := Id.run do
  let k := input.degree
  let n := input.dimension
  if k == 0 || k > 10 || n ≤ k || n ≥ 63 || !powerOfTwo input.group ||
    input.weights.size != n || !input.weights.all (· < input.group) then return false
  let mut previous := input.group
  for seed in input.seeds do
    if !powerOfTwo seed.group || seed.group > previous || seed.rows.size != k then return false
    for i in [:k] do
      let row := seed.rows[i]!
      if row.size != n || !row.all (· < 3) then return false
      for j in [:k] do
        if row[j]! != (if i == j then 1 else 0) then return false
    previous := seed.group
  return true

structure Result where
  lowerOrder : Nat
  lowerRank : Nat
  upperOrder : Nat
  upperRank : Nat
  deriving BEq, Repr

def compute [Monad m] (input : Input) (progress : Nat → Nat → Nat → m Unit) :
    ExceptT String m Result := do
  unless valid input do throw "invalid sign-orbit data"
  let e := Exterior.make input
  let m := e.characters.size
  let d := input.degree * (input.dimension-input.degree)+1
  let lo := m/d
  let hi := (m+d-1)/d
  let mut group := input.group
  let mut sizes := e.sizes
  let mut past : Array Level := #[]
  let mut seedIndex := 0
  let mut points := 0
  let mut total := 0
  let mut lowerSeen := lo == 0
  for _ in [:input.group.log2+1] do
    let mut blocks := sizes.map Elim.empty
    for _ in [:input.seeds.size-seedIndex] do
      if input.seeds[seedIndex]!.group != group then break
      let mut columns := e.columns input input.seeds[seedIndex]!
      for level in past do columns := level.project columns
      let mut increment := 0
      for i in [:group] do
        let mut block := blocks[i]!
        let before := block.rank
        for col in columns[i]! do block := block.insert col
        increment := increment + block.rank-before
        blocks := blocks.set! i block
      let filling := group == 1 && points == lo && lo != hi
      if points+group > hi || (!filling && increment != group*d) then
        throw s!"invalid rank increment {increment} at seed {seedIndex}"
      total := total+increment
      points := points+group
      seedIndex := seedIndex+1
      if points == lo then
        unless total == lo*d do throw "lower rank"
        lowerSeen := true
    liftM (progress group points total)
    if group > 1 then
      let level := ⟨blocks, blocks.map Elim.keep⟩
      group := group/2
      sizes := (Array.range group).map fun i => level.keep[i]!.size+level.keep[i+group]!.size
      past := past.push level
    else group := 0
  unless seedIndex == input.seeds.size && lowerSeen && points == hi && total == m do
    throw "missing critical rank or incomplete input"
  return ⟨lo,lo*d,hi,total⟩

def check (input : Input) : Except String Result :=
  (compute (m := Id) input (fun _ _ _ => pure ())).run

/-- Exercise the quotient at boundaries of the packed words. -/
def checkWordBoundaries : Bool := [31,32,33,63,64,65].all fun n => Id.run do
  let zero := Array.replicate (wordCount n) 0
  let a := zero.set! 1 1
  let b := zero.set! (2*((n-1)/32)) (bit (n-1))
  let mixed := (a.set! (2*((n-1)/32)) (bit (n-1)))
  let e := (Elim.empty n).insert a
  let kept := e.keep
  let result := e.project kept mixed zero 1
  let span := e.insert b
  return e.rank == 1 && result == b && span.rank == 2 &&
    (span.insert mixed).rank == 2 && kept.size == n-1

def run (input : Input) : IO Result := do
  let start ← IO.monoMsNow
  let outcome ← (compute input fun group points rank => do
    let now ← IO.monoMsNow
    IO.println s!"group {group}, points {points}, rank {rank}, elapsed {now-start} ms").run
  match outcome with
  | .ok result => return result
  | .error message => throw (IO.userError message)

end BDD.NestedPilot
