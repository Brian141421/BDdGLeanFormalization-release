import Lean.Data.Json
import BDdGLeanFormalization.Rank.NumericalReplay.Cyclic

namespace BDD.NumericalReplay

open Lean

def field [FromJson α] (j : Json) (name : String) : Except String α :=
  j.getObjVal? name >>= fromJson?

def checkThat (b : Bool) (message : String) : Except String Unit :=
  unless b do throw message

structure Assertion where
  id : String
  rows : Nat
  columns : Nat
  target : Nat
  prime : Nat
  order : Nat := 0
  deriving FromJson, Inhabited

private def counts (a : Assertion) (rows cols p : Nat) : Except String Unit :=
  checkThat (a.rows == rows && a.columns == cols && a.prime == p &&
    a.target ≤ min rows cols) s!"matrix metadata mismatch for {a.id}"

private def bitFrame (f : Frame) (k n : Nat) : Bool :=
  f.size == k && f.all (· < 1 <<< n)

private def bitChart (f : Frame) (k n : Nat) : Bool :=
  bitFrame f k n && (Array.range k).all (fun i => f[i]! % (1 <<< k) == 1 <<< i)

private def chartAt (data : Json) (n base forbidden : Nat) : Except String Frame := do
  let f : Frame ← field data "rows"
  let axes : Array Nat ← field data "chart"
  checkThat (bitFrame f 3 n && axes == #[base,base+1,base+2] &&
    (Array.range 3).all fun i => (f[i]! >>> base)%8 == 1<<<i &&
      f[i]! &&& forbidden == 0) "invalid cubic identity chart"
  return f

private def direct (data : Json) (entries : Array Assertion) : Except String (Array Nat) := do
  let k : Nat ← field data "k"
  let n : Nat ← field data "n"
  let p : Nat ← field data "field"
  let points : Array Frame ← field data "points"
  checkThat (p == 2 && k > 0 && k ≤ n && n ≤ 67) "invalid binary graph header"
  let rows := masks n k
  let mut state := BinaryState.empty rows
  let mut used := 0
  let mut ranks := #[]
  for a in entries do
    checkThat (used ≤ a.order && a.order ≤ points.size) "invalid graph prefix order"
    counts a rows.size (a.order*(k*(n-k)+1)) 2
    for i in [used:a.order] do
      let f := points[i]!
      checkThat (bitChart f k n) "invalid binary graph chart"
      state := state.graph rows.size n f true
    used := a.order
    checkThat (state.count == a.columns) "graph column census"
    ranks := ranks.push state.rank
  return ranks

private def seed (data : Json) (a : Assertion) : Except String Nat := do
  let n : Nat ← field data "n"
  let p : Nat ← field data "field"
  let points : Array (String × Frame) ← field data "points"
  let extras : Array Json := (field data "extras").toOption.getD #[]
  checkThat (p == 2 && n ≥ 3 && n ≤ 67) "invalid cubic seed header"
  let rows := masks n 3
  counts a rows.size a.target 2
  let mut state := BinaryState.empty rows
  for x in extras do
    let monos : Array (Array Nat) ← field x "monomials"
    for m in monos do
      let mask := m.foldl (fun acc i => acc ||| (1 <<< i)) 0
      checkThat (m.size == 3 && m[0]! < m[1]! && m[1]! < m[2]! && m[2]! < n)
        "invalid cubic coordinate extra"
      state := state.push a.target #[mask]
  for tag in #["A","B","T"] do
    for (label, f) in points do
      checkThat (label == "A" || label == "B" || label == "T") "unknown cubic seed tag"
      if label != tag then continue
      let k := if tag == "A" then 2 else if tag == "B" then 4 else 3
      checkThat (bitChart f k n) "invalid cubic seed chart"
      state := state.cubicSeed a.target n tag f
  checkThat (state.count == a.columns) "cubic seed column census"
  return state.rank

private def originalCubic (data : Json) (group : String) (key : Json)
    (a : Assertion) : Except String Nat := do
  let n : Nat ← field data "n"
  let p : Nat ← field data "field"
  checkThat (p == 2 && n ≥ 14 && n ≤ 57) "invalid original cubic header"
  let mut frames : Array Frame := #[]
  let mut rows := masks n 3
  let mask : Nat := (1 <<< 27)-1
  if group == "cubic_ordinary" then
    let nk : Array Nat ← fromJson? key
    let all : Array Frame ← field data "points"
    checkThat (nk.size == 2 && nk[0]! == n && nk[1]! ≤ all.size) "invalid ordinary cubic prefix"
    frames := all.extract 0 nk[1]!
    checkThat (frames.all fun f => bitFrame f 3 n &&
      (Array.range 7).all fun i =>
        (Array.range 3).foldl
          (fun v j => if (i+1).testBit j then v ^^^ f[j]! else v) 0 != 0)
      "ordinary cubic frame is dependent"
  else
    let kind : String ← field data "kind"
    let pts : Array Json ← field data "points"
    if group == "cubic_monitored_base" then
      checkThat (kind == "B" && n == 54 && pts.size == 161) "invalid monitored cubic header"
      for i in [:pts.size] do
        let label : String ← field pts[i]! "type"
        checkThat (label == (if i < 40 then "A" else if i < 80 then "B" else "general"))
          "unexpected monitored cubic label"
        frames := frames.push (← chartAt pts[i]! n (if i < 40 then 27 else 0)
          (if i < 40 then mask else if i < 80 then mask <<< 27 else 0))
      rows := rows.filter fun m => m &&& mask != 0 && m &&& (mask <<< 27) != 0
    else
      let nk : Array Nat ← fromJson? key
      let r := nk[1]!
      let left : Nat ← field data "a"
      let free := 3*n-41
      checkThat (group == "cubic_mixed" && kind == "F" && nk.size == 2 &&
        nk[0]! == n && r ≤ 1 && pts.size == left+free+1) "invalid mixed cubic header"
      let mut restricted := #[]
      let mut general := #[]
      for i in [:pts.size] do
        let x := pts[i]!
        let label : String ← field x "type"
        let special := i < left || i == left+free
        checkThat (label == (if special then "A" else "general")) "unexpected mixed cubic label"
        let f ← chartAt x n (if special then 27 else 0) (if special then mask else 0)
        if special then restricted := restricted.push f else general := general.push f
      frames := restricted.extract 0 (left+r) ++ general
      rows := rows.filter fun m => m &&& mask != 0
  counts a rows.size (frames.size*3*n) 2
  let state := frames.foldl (fun s f => s.graph a.target n f false) (BinaryState.empty rows)
  checkThat (state.count == a.columns) "original cubic column census"
  return state.rank

private def originalCone (data key : Json) (a : Assertion) : Except String Nat := do
  let qh : Array Nat ← fromJson? key
  checkThat (qh.size == 2) "invalid cone key"
  let q := qh[0]!
  let h := qh[1]!
  let n := q+h-1
  let records : Array Json ← fromJson? data
  let matchingRecords ← records.filterM fun x => do
    return (← field x "q" : Nat) == q && (← field x "h" : Nat) == h
  checkThat (matchingRecords.size == 1 && 2 ≤ q && q ≤ 10 && q < n && n ≤ 67)
    "missing or invalid cone witness"
  let record := matchingRecords[0]!
  let frames : Array (String × Frame) ← field record "frames"
  let rows := masks n (q-1)
  let cols : Nat ← field record "columns"
  counts a rows.size cols 2
  let mut state := BinaryState.empty rows
  for (tag,f) in frames do
    checkThat ((tag == "A" || tag == "pair") && bitChart f (if tag == "pair" then q-1 else q-2) n)
      "invalid cone frame"
    state := state.cone a.target n f (tag == "pair")
  checkThat (state.count == a.columns) "pure-cone column census"
  return state.rank

private def rectangle (data key : Json) (a : Assertion) : Except String Nat := do
  let d : Nat ← fromJson? key
  let p : Nat ← field data "prime"
  let points : Json ← field data "points"
  checkThat ((d == 4 || d == 5) && p == 2147483647 && primeField p)
    "invalid rectangle header"
  counts a (81*d) (81*d) p
  let pairs := #[(0,1),(0,2),(1,2)]
  let mut state := PrimeState.empty (81*d) p
  for g in [:3] do
    let tag := #["A_type","B_type","Z_type"][g]!
    let frames : Array Graph ← field points tag
    let count := if g == 2 then 9 else d
    let width := if g == 2 then 18 else 9+d
    let axes := if g == 2 then d else 9
    checkThat (frames.size == count) "rectangle frame count"
    for f in frames do
      checkThat (f.size == 3 && f.all fun row => row.size == width && row.all (· < p))
        "rectangle frame coordinates"
      for fixed in [:axes] do
        for (u,v) in pairs do
          let col := (Array.range (81*d)).map fun index =>
            let x := index/(9*d)
            let y := index/d%9
            let z := index%d
            let (on,i,j) := if g == 0 then (x == fixed,y,z) else
              if g == 1 then (y == fixed,x,z) else (z == fixed,x,y)
            if on then
              let lhs := (f[u]![i]! * f[v]![9+j]!)%p
              let rhs := (f[v]![i]! * f[u]![9+j]!)%p
              ((lhs+p-rhs)%p).toUInt32
            else 0
          state := state.insert col
  return state.rank

private def original (data config : Json) (a : Assertion) : Except String Nat := do
  let group : String ← field config "group"
  let key : Json ← field config "key"
  match group with
  | "pure_cone_auxiliary" => originalCone data key a
  | "cubic_rectangular" => rectangle data key a
  | _ => originalCubic data group key a

private def nestedInput (data : Json) : Except String NestedPilot.Input := do
  let k ← field data "k"
  let n ← field data "n"
  let g ← field data "initial_group"
  let p : Nat ← field data "p"
  let weights ← field data "weights"
  let raw : Array Json ← field data "accepted"
  let seeds ← raw.mapM fun j => do
    return (⟨← field j "group", ← field j "rows"⟩ : NestedPilot.Seed)
  checkThat (p == 3) "nested field must be F3"
  return ⟨k,n,g,weights,seeds⟩

private def cyclicInput (data : Json) : Except String CyclicInput := do
  let n ← field data "n"
  let g : Nat := (field data "group_order").toOption.getD n
  return ⟨n, ← field data "k", ← field data "p",g, ← field data "zeta",
    (field data "weights").toOption.getD (Array.range n), ← field data "seeds",
    ← field data "general_points", ← field data "explicit_orbits"⟩

def verify (family : String) (data config : Json) (entries : Array Assertion) :
    IO (Array Nat) := do
  let lift {α} (r : Except String α) : IO α :=
    match r with | .ok a => pure a | .error msg => throw (IO.userError msg)
  unless !entries.isEmpty do throw (IO.userError "empty rank job")
  match family with
  | "original" => return #[← lift (original data config entries[0]!)]
  | "seed" => return #[← lift (seed data entries[0]!)]
  | "direct" => lift (direct data entries)
  | "nested" =>
    let input ← lift (nestedInput data)
    let result ← NestedPilot.run input
    entries.mapM fun a => do
      lift (counts a (choose input.dimension input.degree)
        (a.order*(input.degree*(input.dimension-input.degree)+1)) 3)
      if a.order == result.lowerOrder then return result.lowerRank
      if a.order == result.upperOrder then return result.upperRank
      throw (IO.userError "nested order is outside the checked checkpoints")
  | "cyclic" =>
    let input ← lift (cyclicInput data)
    for a in entries do
      lift (counts a (choose input.n input.k) (a.order*(input.k*(input.n-input.k)+1)) input.p)
    let (rows,ranks) ← cyclic input (entries.map (·.order))
    unless entries.all (·.rows == rows) do throw (IO.userError "cyclic row census")
    return ranks
  | _ => throw (IO.userError s!"unknown numerical family {family}")

end BDD.NumericalReplay
