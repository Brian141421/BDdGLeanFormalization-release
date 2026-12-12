import BDdGLeanFormalization.GeneralDegree.ArchivedMatrices.RegistryData
import BDdGLeanFormalization.Rank.NumericalReplay.Jobs

open Lean BDD.NumericalReplay BDD.GeneralDegree.ArchivedMatrices

/-- Check the binding of the stored cyclic input files to the Lean registry.
This replays coordinate and orbit checks, without forming a rank matrix. -/
def main : IO Unit := do
  let mut count := 0
  for entry in entries do
    let s := entry.spec
    let .packed bits packed := s.frames | continue
    let k := s.predDegree+1
    let n := k+s.height
    let name := s!"cyclic_gr{k}_{n}"
    let path := s!"verification/matrix/inputs/archive/numerical_sources/{name}.json"
    let raw ← IO.FS.readFile path
    let input ← match Json.parse raw >>= decodeCyclicInput with
      | .ok input => pure input
      | .error msg => throw (IO.userError s!"{name}: {msg}")
    unless input.k == k && input.n == n && input.p == s.prime && input.headerOK do
      throw (IO.userError s!"{name}: header or chart")
    let powers := cyclicPowers n input.p input.zeta
    for i in [:input.seeds.size] do
      unless sameOrbit input.seeds[i]! input.orbits[i]! input.weights powers input.p do
        throw (IO.userError s!"{name}: orbit {i}")
    let orbitPoints := n*input.seeds.size
    unless orbitPoints ≤ s.order && s.order ≤ orbitPoints+input.points.size &&
        input.packedPrefixOK s.order bits packed do
      throw (IO.userError s!"{name}, order {s.order}: packed prefix")
    if n == 13 then
      let e := BDD.NestedPilot.Exterior.make ⟨k,n,n,input.weights,#[]⟩ true
      let valid := fun t => checkCyclicRows t n k (choose n k) input.weights
      unless checkParents e k && valid e do
        throw (IO.userError "rejected Gr(4,13) exterior table")
      let alter := fun f => { e with terms := e.terms.modify k (fun ts => ts.modify 0 f) }
      if checkParents (alter (fun t => {t with negative := !t.negative})) k ||
          checkParents (alter (fun t => {t with parent := t.parent+1})) k ||
          valid (alter (fun t => {t with axis := n})) ||
          valid {e with characters := e.characters.modify 0 (· + 1)} then
        throw (IO.userError "accepted corrupted Gr(4,13) exterior table")
      let first := input.orbits[0]!
      let changed := first.modify 0 (fun f => f.modify 0 (fun row => row.set! 0 0))
      let corrupt := { input with orbits := input.orbits.set! 0 changed }
      if sameOrbit input.seeds[0]! changed input.weights powers input.p ||
          corrupt.packedPrefixOK s.order bits packed then
        throw (IO.userError "altered Gr(4,13) orbit passed the binding checks")
    count := count+1
  unless count == 59 do throw (IO.userError s!"unexpected cyclic registry census: {count}")
  IO.println s!"Accepted orbit and coordinate bindings for all {count} cyclic rank assertions."
