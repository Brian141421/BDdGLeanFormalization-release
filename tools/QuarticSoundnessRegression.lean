import BDdGLeanFormalization.GeneralDegree.SmallBlocks.QuarticPilots

open Module exteriorPower exteriorPower.Hyperplane ExteriorSquare
open BDD.GeneralDegree BDD.GeneralDegree.SmallBlocks BDD.GeneralDegree.SmallBlocks.Pilots
open BDD.GeneralDegree.UnitTransfer

section

variable {K : Type*} [Field K] [CharZero K]

example (hc : BDD.Computations.ComputeOK) : fullGenericRank K 3 5004 1304624092 = 26093786464092 :=
  root_5000_1304624092_rank hc

example (hc : BDD.Computations.ComputeOK) : fullGenericRank K 3 5004 1304624093 = 26093786468751 :=
  root_5000_1304624093_rank hc

example (hc : BDD.Computations.ComputeOK) : fullGenericRank K 3 5005 1305406514 = 26114657312570 :=
  root_5001_1305406514_rank hc

example (hc : BDD.Computations.ComputeOK) : fullGenericRank K 3 5005 1305406515 = 26114657323755 :=
  root_5001_1305406515_rank hc

example (hc : BDD.Computations.ComputeOK) : fullGenericRank K 3 5006 1306189249 = 26135540683241 :=
  root_5002_1306189249_rank hc

example (hc : BDD.Computations.ComputeOK) : fullGenericRank K 3 5006 1306189250 = 26135540696265 :=
  root_5002_1306189250_rank hc

example (hc : BDD.Computations.ComputeOK) : fullGenericRank K 3 5008 1307755658 = 26177345006186 :=
  root_5004_1307755658_rank hc

example (hc : BDD.Computations.ComputeOK) : fullGenericRank K 3 5008 1307755659 = 26177345013820 :=
  root_5004_1307755659_rank hc

example (hc : BDD.Computations.ComputeOK) (r : ℕ) :
    fullGenericRank K 3 5004 r = min (r*tangentSize 4 5000) (capacity 4 5000) :=
  gr4_5004_profile hc r

example (hc : BDD.Computations.ComputeOK) (r : ℕ) :
    fullGenericRank K 3 5005 r = min (r*tangentSize 4 5001) (capacity 4 5001) :=
  gr4_5005_profile hc r

example (hc : BDD.Computations.ComputeOK) (r : ℕ) :
    fullGenericRank K 3 5006 r = min (r*tangentSize 4 5002) (capacity 4 5002) :=
  gr4_5006_profile hc r

example (hc : BDD.Computations.ComputeOK) (r : ℕ) :
    fullGenericRank K 3 5008 r = min (r*tangentSize 4 5004) (capacity 4 5004) :=
  gr4_5008_profile hc r

example (j : Kind) :
    ∃ (L : Submodule K (⋀[K]^4 (Coord K 9))) (R : Submodule K (⋀[K]^3 (Coord K 9))),
      finrank K R = (enhancedProjection j 6).right ∧
      OrbitRelated L (coneTemplate K 5 j) ∧
      OrbitRelated (p := 4) (joinedProduct (p := 3) L R) (enhancedTemplate K 6 (by decide) j) :=
  enhanced_model K (h := 6) (by decide) j

example (j : Kind) : finrank K (limitRight K (h := 5) (by decide) j) = (coneProjection j 5).right :=
  limitRight_rank K (h := 5) (by decide) j

example (j : Kind) :
    ∃ (L : Submodule K (⋀[K]^8 (Coord K 10))) (R : Submodule K (⋀[K]^7 (Coord K 10))),
      finrank K R = (tangentProjection j 8).right ∧
      OrbitRelated (p := 8) L (dualConeTemplate K 8 j) ∧
      OrbitRelated (p := 8) (joinedProduct (p := 7) L R) (dualTangentTemplate K 8 j) :=
  dual_tangent_model K (k := 6) (by decide) j

example (target : ℕ) (L : Submodule K (⋀[K]^4 (Coord K 9))) :
    MixedOrbitWitness 3 1 0 target (fun _ : Fin 0 ⊕ Fin 0 => L) →
      MixedOrbitWitness 3 1 0 target (fun _ : Fin 1 ⊕ Fin 0 =>
        (⊥ : Submodule K (⋀[K]^4 (Coord K 9)))) :=
  mixedWitness_add_zero_slots

example (target : ℕ) (L : Submodule K (⋀[K]^4 (Coord K 9))) :
    MixedOrbitWitness 3 1 0 target (fun _ : Fin 0 ⊕ Fin 0 => L) →
      MixedOrbitWitness 3 1 0 target (fun _ : Fin 0 ⊕ Fin 1 =>
        (⊥ : Submodule K (⋀[K]^4 (Coord K 9)))) :=
  mixedWitness_add_zero_slots

end
