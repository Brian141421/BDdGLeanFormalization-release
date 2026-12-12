import BDdGLeanFormalization.GeneralDegree.ArchivedMatrices.NestedRegistry

open BDD.GeneralDegree.ArchivedMatrices

/-- Check that every requested prefix ends at an orbit boundary and the
groups descend by powers of two. This tests scheduling only. -/
def completePrefix : List SignSeed → Nat → Nat → Bool
  | _, _, 0 => true
  | [], _, _+1 => false
  | z::zs, last, r+1 =>
    z.group == 2^z.group.log2 && z.group ≤ last && z.group ≤ r+1 &&
      completePrefix zs z.group (r+1-z.group)

def prefixOK (s : Spec) : Bool :=
  match s.frames with
  | .nested _ seeds => completePrefix seeds s.order s.order
  | _ => false

example : nestedArchiveKeys.all (fun key => prefixOK (archivedSpec key).spec) = true := by
  decide +kernel
