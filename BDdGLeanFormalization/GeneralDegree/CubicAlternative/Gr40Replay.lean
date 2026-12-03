module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.OrdinaryAnnotated
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.SeededOrdinaryPlans
import Mathlib.Tactic

namespace BDD.GeneralDegree.CubicAlternative

open PacketData Multiway

@[expose] public section

def eligible40 (i : ℕ) : Bool := decide (i ∈ gr4_40PlanIndices)

def gr4_40RootCheck (root : RootLiteral) : Bool :=
  OrdinaryArchive.ordinaryRootCheck allPlans eligible40 root

set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

theorem gr4_40_root630_checked : gr4_40RootCheck root_4_36_630 = true := by decide +kernel

theorem gr4_40_root631_checked : gr4_40RootCheck root_4_36_631 = true := by decide +kernel

abbrev ordinaryPlanSeedDeps := OrdinaryArchive.ordinaryPlanSeedDeps allPlans
abbrev ordinaryRootSeedDeps := OrdinaryArchive.ordinaryRootSeedDeps allPlans

theorem gr4_40_root630_seed_deps : ordinaryRootSeedDeps root_4_36_630 = gr4_40SeedIds := by
  decide +kernel

theorem gr4_40_root631_seed_deps : ordinaryRootSeedDeps root_4_36_631 = gr4_40SeedIds := by
  decide +kernel

variable {K : Type*} [Field K] [CharZero K]

/-- Soundness of a root with the two exact archived ordinary routes. -/
theorem gr4_40_root_sound (hc : BDD.Computations.ComputeOK) (hs : SeedsOK gr4_40SeedIds)
    {root : RootLiteral} (checked : gr4_40RootCheck root = true) : AchievesRoot K root.key :=
  OrdinaryArchive.ordinary_root_sound allPlans hc
    (fun _ hi => gr4_40_plans hc hs (of_decide_eq_true hi)) checked

theorem gr4_40_floor (hc : BDD.Computations.ComputeOK) (hs : SeedsOK gr4_40SeedIds) :
    AchievesRoot K ⟨4,36,630⟩ :=
  gr4_40_root_sound hc hs gr4_40_root630_checked

theorem gr4_40_ceil (hc : BDD.Computations.ComputeOK) (hs : SeedsOK gr4_40SeedIds) :
    AchievesRoot K ⟨4,36,631⟩ :=
  gr4_40_root_sound hc hs gr4_40_root631_checked

theorem gr4_40_profile (hc : BDD.Computations.ComputeOK) (hs : SeedsOK gr4_40SeedIds) (r : ℕ) :
    fullGenericRank K 3 40 r = min (145*r) 91390 := by
  have hlo : floorOrder 4 36 = 630 := by rw [floorOrder,← replayCapacity_eq]; decide +kernel
  have hhi : ceilOrder 4 36 = 631 := by rw [ceilOrder,← replayCapacity_eq]; decide +kernel
  have hp := ordinary_profile_of_checkpoints K (k := 4) (d := 36) (by decide)
    (hlo.symm ▸ gr4_40_floor hc hs) (hhi.symm ▸ gr4_40_ceil hc hs) r
  have hn : capacity 4 36 = 91390 := by rw [← replayCapacity_eq]; decide +kernel
  simpa only [hn,tangentSize,Nat.mul_comm r] using hp

theorem gr4_40_630_rank (hc : BDD.Computations.ComputeOK) (hs : SeedsOK gr4_40SeedIds) :
    fullGenericRank K 3 40 630 = 91350 :=
  (gr4_40_profile hc hs _).trans (by decide +kernel)

theorem gr4_40_631_rank (hc : BDD.Computations.ComputeOK) (hs : SeedsOK gr4_40SeedIds) :
    fullGenericRank K 3 40 631 = 91390 :=
  (gr4_40_profile hc hs _).trans (by decide +kernel)

end
end BDD.GeneralDegree.CubicAlternative
