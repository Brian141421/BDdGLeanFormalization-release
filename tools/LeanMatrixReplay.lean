import BDdGLeanFormalization.Rank.NumericalReplay.Jobs

open Lean BDD.NumericalReplay

private def fromExcept {α} : Except String α → IO α
  | .ok x => pure x
  | .error error => throw (IO.userError error)

def main (args : List String) : IO Unit := do
  let [jobPath, sourcePath] := args
    | throw (IO.userError "usage: leanMatrixReplay JOB.json SOURCE.json")
  let job ← fromExcept (Json.parse (← IO.FS.readFile jobPath))
  let source ← fromExcept (Json.parse (← IO.FS.readFile sourcePath))
  let family ← fromExcept (field job "family")
  let entries ← fromExcept (field job "entries" : Except String (Array Assertion))
  let config := (job.getObjVal? "original_entry").toOption.getD Json.null
  let result ← verify family source config entries
  unless result.size == entries.size do throw (IO.userError "rank result census")
  for i in [:entries.size] do
    let a := entries[i]!
    let r := result[i]!
    unless a.target ≤ r && r ≤ min a.rows a.columns do
      throw (IO.userError s!"rank {r} outside required bounds for {a.id}")
    IO.println s!"RANK {a.id} {r}"
