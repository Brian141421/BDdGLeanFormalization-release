import BDdGLeanFormalization.GeneralDegree.FiniteReplay
import Lean.Data.Json.FromToJson

open BDD.GeneralDegree Lean

private def keyJson (key : RootKey) : Json :=
  Json.arr #[toJson key.degree, toJson key.height, toJson key.order]

private def parseKey (json : Json) : Except String RootKey := do
  let xs ← json.getArr?
  unless xs.size == 3 do throw "Expected a three-entry root key"
  return ⟨← xs[0]!.getNat?, ← xs[1]!.getNat?, ← xs[2]!.getNat?⟩

def main (args : List String) : IO Unit := do
  let required := fastOrdinaryFiniteKeys
  if let ["--check-coverage", path] := args then
    let data ← IO.FS.readFile path
    match (do let rows ← (← Json.parse data).getArr?; rows.toList.mapM parseKey) with
    | .error e => throw (IO.userError e)
    | .ok keys => IO.println (checkReplayCoverage keys)
  else if args == ["--test-coverage"] then
    unless checkReplayCoverage required do throw (IO.userError "Rejected the full required key set")
    let rest := required.drop 1
    if checkReplayCoverage (rest ++ rest.take 1) then
      throw (IO.userError "Duplicate key concealed a missing key")
    IO.println s!"Coverage tests passed on {required.length} required keys"
  else if args.isEmpty then
    IO.println (Json.mkObj [
      ("required",Json.arr (required.toArray.map keyJson)),
      ("proved",Json.arr (finishingKeys.toArray.map keyJson))]).compress
  else throw (IO.userError "Expected --test-coverage or --check-coverage FILE")
