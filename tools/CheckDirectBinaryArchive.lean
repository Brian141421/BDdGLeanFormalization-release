import BDdGLeanFormalization.GeneralDegree.ArchivedMatrices.BinaryDirectRegistry

open BDD.GeneralDegree.ArchivedMatrices

/-- Run the formal acceptance Boolean on the literal registry. -/
def main : IO Unit := do
  let start ← IO.monoMsNow
  unless checkDirectArchive do
    throw (IO.userError "direct binary archive check failed")
  IO.println s!"Direct binary archive accepted {directArchiveKeys.length} assertions in {(← IO.monoMsNow) - start} ms."
