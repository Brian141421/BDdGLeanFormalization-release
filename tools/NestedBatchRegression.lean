import BDdGLeanFormalization.GeneralDegree.ArchivedMatrices.NestedBatch
import BDdGLeanFormalization.GeneralDegree.ArchivedMatrices.Data.Batch07
import BDdGLeanFormalization.Rank.NestedPilot.Compute

open BDD.GeneralDegree.ArchivedMatrices BDD.NestedPilot

/-- Only the 64-point initial subgroup batch of the 78-point archive entry. -/
def main : IO Unit := do
  let s := entry068.spec
  let .nested w _ := s.frames | throw (IO.userError "expected nested coordinates")
  let e := Exterior.make ⟨5,16,16,w,#[]⟩
  let bad := {e with characters := e.characters.modify 0 (· ^^^ 1)}
  if s.checkNestedBatch bad 4 4 3584 then throw (IO.userError "accepted corrupt XOR label")
  if s.checkNestedBatch e 4 5 3584 then throw (IO.userError "accepted a mixed-group batch")
  let start ← IO.monoMsNow
  unless s.checkNestedBatch e 4 4 3584 do throw (IO.userError "initial rank check failed")
  IO.println s!"Gr(5,16) first 64 points passed rank ≥ 3584 ({(← IO.monoMsNow)-start} ms)."
