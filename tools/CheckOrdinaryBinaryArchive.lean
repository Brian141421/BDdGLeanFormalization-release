import BDdGLeanFormalization.Rank.NumericalReplay.OrdinaryReplay

open BDD.NumericalReplay

def main : IO Unit := do
  unless checkOrdinaryArchive do
    throw (IO.userError "ordinary binary archive check failed")
  IO.println "Ordinary binary archive accepted 59 assertions."
