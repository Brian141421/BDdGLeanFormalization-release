import BDdGLeanFormalization.GeneralDegree.ArchivedMatrices.CyclicRegistry
import BDdGLeanFormalization.Rank.NumericalReplay.Jobs

open Lean BDD.NumericalReplay BDD.GeneralDegree.ArchivedMatrices

/-- Run the exact Boolean used by checkCyclicArchive, one registry entry
at a time. Optional arguments select formats for smoke tests. -/
def main (args : List String) : IO Unit := do
  let mut count := 0
  let mut pending := args
  for key in cyclicArchiveKeys do
    let s := (archivedSpec key).spec
    let k := s.predDegree+1
    let n := k+s.height
    let name := s!"cyclic_gr{k}_{n}"
    if !args.isEmpty && !args.contains name then continue
    pending := pending.filter (· != name)
    let raw ← IO.FS.readFile s!"verification/matrix/inputs/archive/numerical_sources/{name}.json"
    let u ← match Json.parse raw >>= decodeCyclicInput with
      | .ok u => pure u
      | .error msg => throw (IO.userError s!"{name}: {msg}")
    unless u.n == n && u.k == k && u.headerOK do
      throw (IO.userError s!"invalid header for {name}")
    let e := BDD.NestedPilot.Exterior.make ⟨k,n,n,u.weights,#[]⟩ true
    let start ← IO.monoMsNow
    unless s.checkCyclic ⟨u,e⟩ do
      throw (IO.userError s!"{name} order {s.order} rejected")
    count := count+1
    IO.println s!"{name} order {s.order} PASS ({(← IO.monoMsNow)-start} ms)"
    (← IO.getStdout).flush
  unless pending.isEmpty do throw (IO.userError s!"unknown formats: {pending}")
  IO.println s!"Accepted {count}/{cyclicArchiveKeys.length} cyclic rank assertions."
