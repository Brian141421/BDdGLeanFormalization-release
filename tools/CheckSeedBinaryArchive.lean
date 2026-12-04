import BDdGLeanFormalization.Rank.NumericalReplay.SeedReplay

open BDD.NumericalReplay BDD.GeneralDegree

def main (args : List String) : IO Unit := do
  let ids ← match args with
    | [] => pure finishingSeedIds
    | [arg] =>
      let some i := arg.toNat? | throw (IO.userError "expected a seed ID")
      unless finishingSeedIds.contains i do throw (IO.userError "seed ID is outside the finishing registry")
      pure [i]
    | _ => throw (IO.userError "usage: checkSeedBinaryArchive [seed-id]")
  unless seedBatch ids do throw (IO.userError "cubic seed check failed")
  IO.println (if args.isEmpty then s!"Cubic seed archive accepted {ids.length} assertions."
    else "Cubic seed archive accepted seed " ++ String.intercalate "" args ++ ".")
