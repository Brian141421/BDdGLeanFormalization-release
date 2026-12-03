module

public import BDdGLeanFormalization.GeneralDegree.Multiway.ReplayPaths
public import BDdGLeanFormalization.GeneralDegree.Multiway.StrictPaths
import all Mathlib.Data.List.Sort

/-! Kernel-checked correlated rank witnesses for the strict paths. -/

namespace BDD.GeneralDegree.Multiway.Pilots

@[expose] public section

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- The historical strict list precedes the four synthetic examples. -/
def historicalStrict : List MixedPath := strictPaths.take 25

def syntheticWithProvedTerminals : List MixedPath :=
  [synthetic_multi_3_T_false, synthetic_reverseMulti_3_A_false, synthetic_reverseMulti_3_A_true]

theorem historicalStrict_supported :
    historicalStrict.all (fun p => p.correlatedRectClosed) = true := by decide +kernel

theorem syntheticWithProvedTerminals_supported :
    syntheticWithProvedTerminals.all (fun p => p.correlatedRectClosed) = true := by decide +kernel

theorem historicalStrict_count : historicalStrict.length = 25 := by decide +kernel

theorem historicalStrict_achieves {K : Type*} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) {p : MixedPath} (hp : p ∈ historicalStrict) :
    CorrelatedAchieves K p.state :=
  p.sound_correlated_rectangular_closed hc
    (List.all_eq_true.mp historicalStrict_supported p hp)
    (List.all_eq_true.mp strictPaths_checked p (List.mem_of_mem_take hp))

theorem syntheticWithProvedTerminals_achieves {K : Type*} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) {p : MixedPath} (hp : p ∈ syntheticWithProvedTerminals) :
    CorrelatedAchieves K p.state :=
  p.sound_correlated_rectangular_closed hc
    (List.all_eq_true.mp syntheticWithProvedTerminals_supported p hp)
    (List.all_eq_true.mp strictPaths_checked p (by
      simp only [syntheticWithProvedTerminals, strictPaths,List.mem_cons,List.not_mem_nil,or_false] at hp ⊢
      tauto))

end
end BDD.GeneralDegree.Multiway.Pilots
