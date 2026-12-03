module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.OrdinaryAnnotated
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.SeededOrdinaryPlans
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.PacketData.Floor57
import Mathlib.Tactic

/-! # The ordinary archived floor route for Gr(4,57) -/

namespace BDD.GeneralDegree.CubicAlternative

open PacketData Floor57 OrdinaryArchive

@[expose] public section

set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

def floor57PlanIndices : List ℕ := List.range' 0 floorPlans.size

def floor57Eligible (i : ℕ) : Bool := decide (i ∈ floor57PlanIndices)

theorem gr57_floor_nodes_checked :
    (List.range' 0 34).all (OrdinaryArchive.ordinaryNodeCheck floorPlans floorSeedIds 0) = true := by
  decide +kernel

/-- All 34 additive archived plans have genuine cubic rank witnesses. -/
theorem gr57_floor_plans {K : Type*} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) (hs : SeedsOK floorSeedIds)
    {i : ℕ} (hi : i ∈ floor57PlanIndices) :
    OrdinaryCubicIndependent K floorPlans[i]!.spec.n floorPlans[i]!.spec.a
      floorPlans[i]!.spec.c floorPlans[i]!.spec.b := by
  apply OrdinaryArchive.ordinary_slice_sound floorPlans hc hs gr57_floor_nodes_checked
  simpa only [floor57PlanIndices,floorPlans_size] using hi

theorem gr57_floor_checked :
    ordinaryRootCheck floorPlans floor57Eligible root_4_53_1854 = true := by
  decide +kernel

theorem gr57_floor_seed_deps :
    ordinaryRootSeedDeps floorPlans root_4_53_1854 = floorSeedIds := by
  decide +kernel

/-- The selected floor route, with only its seven archived cubic seed ranks. -/
theorem gr57_floor {K : Type*} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) (hs : SeedsOK floorSeedIds) :
    AchievesRoot K ⟨4,53,1854⟩ :=
  ordinary_root_sound floorPlans hc
    (fun _ hi => gr57_floor_plans hc hs (of_decide_eq_true hi)) gr57_floor_checked

/-- The floor order is proved directly from the archived floor route. -/
theorem gr57_floor_rank {K : Type*} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) (hs : SeedsOK floorSeedIds) :
    fullGenericRank K 3 57 1854 = 394902 := by
  apply le_antisymm
  · have hh := rank_profile_upper (K := K) (p := 3) (n := 57) (by decide) 1854
    exact hh.trans (min_le_left _ _)
  · have hh := gr57_floor (K := K) hc hs
    change min (capacity 4 53) (1854 * tangentSize 4 53) ≤ _ at hh
    rw [← replayCapacity_eq] at hh
    exact hh

end
end BDD.GeneralDegree.CubicAlternative
