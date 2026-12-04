module

public import BDdGLeanFormalization.Rank.NumericalReplay.Binary
public import BDdGLeanFormalization.PureConeArchivedData

namespace BDD.NumericalReplay

@[expose] public section

open PureCone.Archived

/-- Feed the stored ordinary and paired frames into the packed eliminator. -/
def coneRun (rows : Array Nat) (n target : Nat) (ordinary paired : Array Frame) : BinaryState :=
  let initial := ordinary.foldl (fun state frame => state.cone target n frame false)
    (BinaryState.empty rows)
  paired.foldl (fun state frame => state.cone target n frame true) initial

def coneCheck (q h : Nat) : Bool :=
  let ordinary := ordinaryData q h
  let paired := pairedData q h
  let n := q+h-1
  let k := q-1
  let rows := masks n k
  let target := ordinary.size*(h+1)+paired.size*(2*h+1)
  checkBinaryRows rows n k rows.size &&
    decide (target ≤ (coneRun rows n target ordinary paired).rank)

/-- Check each requested auxiliary cone witness. -/
def coneBatch (keys : List (Nat × Nat)) : Bool :=
  keys.all (fun k => coneCheck k.1 k.2)

end
end BDD.NumericalReplay
