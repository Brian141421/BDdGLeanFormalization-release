module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.SeededOrdinaryPlans
import Mathlib.Tactic

/-! Block-free cubic plans in the selected Gr(4,57) ceiling route. -/

namespace BDD.GeneralDegree.CubicAlternative

open PacketData

@[expose] public section

set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

def ceiling57OrdinaryIndices : List ℕ :=
  List.range' 95 29 ++ List.range' 125 2 ++ List.range' 142 1 ++ List.range' 152 2

def ceiling57OrdinarySeedIds : List ℕ := [13,17,18,20,24,28,29,33,35]

private theorem ceiling57OrdinaryChecks :
    (((List.range' 95 29).all (ordinaryNodeCheck ceiling57OrdinarySeedIds 95) &&
      (List.range' 125 2).all (ordinaryNodeCheck ceiling57OrdinarySeedIds 125)) &&
      (List.range' 142 1).all (ordinaryNodeCheck ceiling57OrdinarySeedIds 142)) &&
      (List.range' 152 2).all (ordinaryNodeCheck ceiling57OrdinarySeedIds 152) = true := by
  decide +kernel

/-- All 34 block-free plans in the historical ceiling route attain their
nominal ranks from the original numerical registry and listed seeds. -/
theorem gr57_ceiling_ordinary_plans {K : Type*} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) (hs : SeedsOK ceiling57OrdinarySeedIds)
    {i : ℕ} (hi : i ∈ ceiling57OrdinaryIndices) :
    OrdinaryCubicIndependent K allPlans[i]!.spec.n allPlans[i]!.spec.a
      allPlans[i]!.spec.c allPlans[i]!.spec.b := by
  have h := ceiling57OrdinaryChecks
  simp only [Bool.and_eq_true] at h
  simp only [ceiling57OrdinaryIndices,List.mem_append] at hi
  rcases hi with ((hi|hi)|hi)|hi
  · exact ordinary_slice_sound hc hs h.1.1.1 hi
  · exact ordinary_slice_sound hc hs h.1.1.2 hi
  · exact ordinary_slice_sound hc hs h.1.2 hi
  · exact ordinary_slice_sound hc hs h.2 hi

end
end BDD.GeneralDegree.CubicAlternative
