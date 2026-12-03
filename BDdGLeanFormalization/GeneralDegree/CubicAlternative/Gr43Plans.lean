module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.SeededOrdinaryPlans
import Mathlib.Tactic

namespace BDD.GeneralDegree.CubicAlternative

open PacketData

@[expose] public section

def gr4_43SeedIds : List ℕ := [0,1,2,3,5,6,7,8,9,10,11,12,14,15,16,18,20,22,52]

def gr4_43NewOrdinaryIndices : List ℕ := List.range' 78 3 ++ List.range' 82 1 ++ List.range' 90 5

set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

theorem gr4_43_ordinary_checked :
    ((List.range' 78 3).all (ordinaryNodeCheck gr4_43SeedIds 78) &&
      (List.range' 82 1).all (ordinaryNodeCheck gr4_43SeedIds 82) &&
      (List.range' 90 5).all (ordinaryNodeCheck gr4_43SeedIds 90)) = true := by decide +kernel

/-- The nine new block-free plan witnesses used by the selected Gr(4,43) route. -/
theorem gr4_43_new_ordinary_plans {K : Type*} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) (hs : SeedsOK gr4_43SeedIds) {j : ℕ}
    (hj : j ∈ gr4_43NewOrdinaryIndices) :
    OrdinaryCubicIndependent K allPlans[j]!.spec.n allPlans[j]!.spec.a allPlans[j]!.spec.c
      allPlans[j]!.spec.b := by
  have h := gr4_43_ordinary_checked
  simp only [Bool.and_eq_true] at h
  simp only [gr4_43NewOrdinaryIndices,List.mem_append] at hj
  rcases hj with (h₁|h₂)|h₃
  · exact ordinary_slice_sound hc hs h.1.1 h₁
  · exact ordinary_slice_sound hc hs h.1.2 h₂
  · exact ordinary_slice_sound hc hs h.2 h₃

end
end BDD.GeneralDegree.CubicAlternative
