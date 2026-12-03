import BDdGLeanFormalization.Rank.NestedPilot.Inputs
import BDdGLeanFormalization.GeneralDegree.ArchivedMatrices.Data.Batch12

namespace BDD.NestedPilot

open BDD.GeneralDegree.ArchivedMatrices

/-- The runtime representation of the trusted graph-chart registry data. -/
def ofSpec (s : Spec) (group : Nat) : Option Input :=
  match s.frames with
  | .nested weights seeds =>
    some ⟨s.predDegree+1, s.predDegree+1+s.height, group, weights,
      seeds.toArray.map fun seed => ⟨seed.group, seed.rows⟩⟩
  | _ => none

theorem lower_gr5_45_input : ofSpec entry121.spec 1024 = some nested_gr5_45 := by decide +kernel

theorem upper_gr5_45_input : ofSpec entry122.spec 1024 = some nested_gr5_45 :=
  lower_gr5_45_input

theorem lower_gr6_16_input : ofSpec entry130.spec 32 = some nested_gr6_16 := by decide +kernel

theorem upper_gr6_16_input : ofSpec entry131.spec 32 = some nested_gr6_16 :=
  lower_gr6_16_input

end BDD.NestedPilot
