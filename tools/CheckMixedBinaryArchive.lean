import BDdGLeanFormalization.Rank.NumericalReplay.MixedReplay

open BDD.NumericalReplay

def main (args : List String) : IO Unit := do
  let accepted ← match args with
    | [] => pure (checkMixedRank 54 true monitoredPoints 18954 &&
        (List.range' 31 27).all (fun n => checkOneBlock n 0 && checkOneBlock n 1))
    | ["monitored"] => pure (checkMixedRank 54 true monitoredPoints 18954)
    | [dimension] =>
      let some n := dimension.toNat?
        | throw (IO.userError "expected a dimension from 31 through 57")
      unless 31 ≤ n && n ≤ 57 do throw (IO.userError "dimension must be in 31 through 57")
      pure (checkOneBlock n 0 && checkOneBlock n 1)
    | _ => throw (IO.userError "usage: checkMixedBinaryArchive [monitored|dimension]")
  unless accepted do throw (IO.userError "mixed binary archive check failed")
  IO.println (if args.isEmpty then "Mixed binary archive accepted 55 assertions."
    else "Mixed binary archive accepted " ++ String.intercalate " " args ++ ".")
