import BDdGLeanFormalization.Rank.NumericalReplay.ConeReplay

open BDD.NumericalReplay

def main (args : List String) : IO Unit := do
  let accepted ← match args with
    | [] => pure (coneBatch PureCone.Archived.openStates)
    | [degree, height] => do
      let some q := degree.toNat? | throw (IO.userError "expected a natural-number degree")
      let some h := height.toNat? | throw (IO.userError "expected a natural-number height")
      unless PureCone.Archived.openStates.contains (q,h) do
        throw (IO.userError "no open cone witness for this degree and height")
      pure (coneCheck q h)
    | _ => throw (IO.userError "usage: checkConeBinaryArchive [degree height]")
  unless accepted do throw (IO.userError "pure-cone archive check failed")
  IO.println (if args.isEmpty then s!"Pure-cone archive accepted {PureCone.Archived.openStates.length} assertions."
    else "Pure-cone archive accepted " ++ String.intercalate " " args ++ ".")
