import BDdGLeanFormalization.GeneralDegree.ArchivedMatrices.NestedRegistry
import BDdGLeanFormalization.Rank.NestedPilot.Compute

open BDD.GeneralDegree.ArchivedMatrices BDD.NestedPilot

def main (args : List String) : IO Unit := do
  let mut count := 0
  let mut pending := args
  for key in nestedArchiveKeys do
    let s := (archivedSpec key).spec
    let k := s.predDegree+1
    let n := k+s.height
    let name := s!"nested_gr{k}_{n}"
    if !args.isEmpty && !args.contains name then continue
    pending := pending.filter (· != name)
    let .nested weights seeds := s.frames | throw (IO.userError "expected nested registry entry")
    let bits := max (seeds.foldl (fun g (z : SignSeed) => max g z.group) 1).log2
      ((weights.foldl max 0).log2+1)
    let start ← IO.monoMsNow
    let e := Exterior.make ⟨k,n,2^bits,weights,#[]⟩
    unless s.checkNested ⟨bits,e⟩ do
      throw (IO.userError s!"{name} order {s.order} rejected")
    count := count+1
    IO.println s!"{name} order {s.order} PASS ({(← IO.monoMsNow)-start} ms)"
  unless pending.isEmpty do throw (IO.userError s!"unknown formats: {pending}")
  IO.println s!"Accepted {count}/{nestedArchiveKeys.length} nested rank assertions."
