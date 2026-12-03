module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.Gr43Plans
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.OrdinaryAnnotated
import Mathlib.Tactic

namespace BDD.GeneralDegree.CubicAlternative

open PacketData Multiway

@[expose] public section

/-- The suffix after the two marked right splits of the selected Gr(4,43) root. -/
def gr4_43RightSuffix : MixedPath :=
  match root_4_39_786.rightPath with
  | .split _ _ (.split _ _ child) => child
  | p => p

def gr4_43RightSuffixLinks : List PlanLink :=
  root_4_39_786.links.filter (fun l => !l.leftSide && decide (2 ≤ l.index))

def eligible43Ordinary (j : ℕ) : Bool := ordinaryChainCheck gr4_43SeedIds (j+1) j

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
theorem gr4_43_right_suffix_checked :
    ordinaryAnnotatedCheck eligible43Ordinary gr4_43RightSuffixLinks gr4_43RightSuffix 2 = true := by
  decide +kernel

/-- The original ordinary suffix already has its actual parent witness, using
the exact Gr(4,43) seed set, including the original paired endpoint. -/
theorem gr4_43_right_suffix {K : Type*} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) (hs : SeedsOK gr4_43SeedIds) :
    CorrelatedAchieves K gr4_43RightSuffix.state :=
  ordinary_annotated_sound hc (fun _ hj => ordinary_chain_sound hc hs hj) gr4_43_right_suffix_checked


/-- The right branch never uses the seed-52 reverse enhancement. -/
def gr4_43RightSeedIds : List ℕ := gr4_43SeedIds.filter (· != 52)

private def eligible43Right (j : ℕ) : Bool := ordinaryChainCheck gr4_43RightSeedIds (j+1) j

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
private theorem gr4_43_right_suffix_right_seeds_checked :
    ordinaryAnnotatedCheck eligible43Right gr4_43RightSuffixLinks gr4_43RightSuffix 2 = true := by
  decide +kernel

/-- The checked suffix with only its actual right seed registry. -/
theorem gr4_43_right_suffix_of_right_seeds {K : Type*} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) (hs : SeedsOK gr4_43RightSeedIds) :
    CorrelatedAchieves K gr4_43RightSuffix.state :=
  ordinary_annotated_sound hc (fun _ hj => ordinary_chain_sound hc hs hj)
    gr4_43_right_suffix_right_seeds_checked

/-- The unmarked square child at the left boundary of the Gr(4,43) root. -/
def gr4_43LeftTerminal : MixedPath :=
  match root_4_39_786.leftPath with
  | .split _ _ child => child
  | p => p

set_option maxRecDepth 65536 in
theorem gr4_43_left_terminal {K : Type*} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) : CorrelatedAchieves K gr4_43LeftTerminal.state :=
  MixedPath.sound_correlated_full_rectangular_closed hc (p := gr4_43LeftTerminal)
    (by decide +kernel) (by decide +kernel)

end
end BDD.GeneralDegree.CubicAlternative
