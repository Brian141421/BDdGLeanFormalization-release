import BDdGLeanFormalization.Rank.NestedPilot.Inputs

open BDD.NestedPilot

private def regression : IO Unit := do
  unless checkWordBoundaries do throw (IO.userError "packed word boundary regression")
  match check nested_gr6_16 with
  | .error msg => throw (IO.userError msg)
  | .ok result => unless result == smokeExpected do throw (IO.userError "smoke rank mismatch")
  let duplicated := { nested_gr6_16 with seeds := nested_gr6_16.seeds.set! 1 nested_gr6_16.seeds[0]! }
  match check duplicated with
  | .ok _ => throw (IO.userError "accepted duplicated orbit")
  | .error msg =>
    unless msg == "invalid rank increment 0 at seed 1" do throw (IO.userError msg)
  IO.println "Packed word boundaries, smoke ranks, and duplicate-orbit rejection passed."

def main (args : List String) : IO Unit := do
  if args == ["test"] then return ← regression
  let (input, expected) ← match args with
    | ["smoke"] => pure (nested_gr6_16, smokeExpected)
    | ["gr5_45"] => pure (nested_gr5_45, gr5_45Expected)
    | _ => throw (IO.userError "usage: nested-rank-pilot test|smoke|gr5_45")
  let r ← run input
  unless r == expected do throw (IO.userError s!"unexpected critical ranks: {repr r}")
  IO.println s!"RANK {r.lowerOrder} {r.lowerRank}"
  IO.println s!"RANK {r.upperOrder} {r.upperRank}"
