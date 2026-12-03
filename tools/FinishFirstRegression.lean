import BDdGLeanFormalization.GeneralDegree.FiniteCompletion
import BDdGLeanFormalization.GeneralDegree.CubicAlternative.RetainedPeel
import BDdGLeanFormalization.GeneralDegree.CubicAlternative.Gr57CeilingOrdinary
import Mathlib.Tactic

open BDD.GeneralDegree BDD.GeneralDegree.ArchivedMatrices BDD.GeneralDegree.StrictHistorical

set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

theorem packet21R_cyclic_rank {K : Type*} [Field K] [CharZero K]
    (h : archivedRankOK 0) : fullGenericRank K 3 10 8 = 200 := by
  have he : min (archivedRootKey 0).ambient (archivedRootKey 0).nominal = 200 := by
    change min (capacity 4 6) (8 * tangentSize 4 6) = 200
    rw [← replayCapacity_eq]
    decide +kernel
  exact (archivedRoot_rank K 0 h).trans he

theorem packet21R_direct_rank {K : Type*} [Field K] [CharZero K]
    (h : archivedRankOK 59) : fullGenericRank K 4 11 14 = 434 := by
  have he : min (archivedRootKey 59).ambient (archivedRootKey 59).nominal = 434 := by
    change min (capacity 5 6) (14 * tangentSize 5 6) = 434
    rw [← replayCapacity_eq]
    decide +kernel
  exact (archivedRoot_rank K 59 h).trans he

theorem packet21R_nested_rank {K : Type*} [Field K] [CharZero K]
    (h : archivedRankOK 68) : fullGenericRank K 4 16 78 = 4368 := by
  have he : min (archivedRootKey 68).ambient (archivedRootKey 68).nominal = 4368 := by
    change min (capacity 5 11) (78 * tangentSize 5 11) = 4368
    rw [← replayCapacity_eq]
    decide +kernel
  exact (archivedRoot_rank K 68 h).trans he

example : (archivedSpec 68).spec.frames.validPrefix 1 = false := by decide +kernel
example : (archivedSpec 59).spec.frames.validPrefix 16 = false := by decide +kernel
example : diagonalSign 5 7 = 1 ∧ diagonalSign 4 7 = -1 := by decide +kernel

example : Batch00Records.length = 42 ∧ Batch01Records.length = 40 := by decide +kernel
example : Batch02Records.length = 48 ∧ Batch03Records.length = 48 ∧
    Batch04Records.length = 48 := by decide +kernel
example : finishingKeys.length = 465 := by decide +kernel

private def record := root_7_83_12837416

example : record.checkCorrelatedClosed = true := by decide +kernel
example : RootRecord.checkCorrelatedClosed
    {record with split := {record.split with leftOffset := record.split.leftOffset+1}} =
    false := by decide +kernel
example : RootRecord.checkCorrelatedClosed
    {record with key := {record.key with order := record.key.order+1}} = false := by decide +kernel

#print axioms packet21R_cyclic_rank
#print axioms packet21R_direct_rank
#print axioms packet21R_nested_rank


open BDD.GeneralDegree.CubicAlternative
open BDD.GeneralDegree.CubicAlternative.PacketData.Floor57

example (hc : BDD.Computations.ComputeOK) (hs : SeedsOK floorSeedIds) :
    fullGenericRank ℚ 3 57 1854 = 394902 := gr57_floor_rank hc hs

example : OrdinaryArchive.ordinaryNodeCheck
    (floorPlans.set! 1 {floorPlans[1]! with child := some 34}) floorSeedIds 0 1 = false := by
  decide +kernel

example : ((List.range' 0 34).all
    (OrdinaryArchive.ordinaryNodeCheck floorPlans (floorSeedIds.filter (· != 13)) 0)) = false := by
  decide +kernel

example : OrdinaryArchive.ordinaryRootCheck floorPlans floor57Eligible
    {root_4_53_1854 with step := {root_4_53_1854.step with leftOffset := -83}} = false := by
  decide +kernel

example : OrdinaryArchive.ordinaryPairedOverrideCheck floorPlans floor57Eligible
    ⟨4,25,13,863,[],.cone,false,0⟩ (.paired 806 0 58) ⟨true,27,true,31⟩ = false := by
  decide +kernel

example : OrdinaryArchive.ordinaryRootCheck floorPlans floor57Eligible
    {root_4_53_1854 with links := ⟨true,0,false,2⟩ :: root_4_53_1854.links.tail} = false := by
  decide +kernel

section TwoMarkedSlots

open exteriorPower Set Module BDD.GeneralDegree.UnitTransfer BDD.GeneralDegree.ExteriorOrbit

private abbrev H := Fin 6 → ℚ

private def supports3 : Bool → powersetCard (Fin 6) 3
  | false => ⟨{0,1,2}, by change ({0,1,2} : Finset (Fin 6)).card = 3; decide⟩
  | true => ⟨{3,4,5}, by change ({3,4,5} : Finset (Fin 6)).card = 3; decide⟩

private def supports2 : Bool → powersetCard (Fin 6) 2
  | false => ⟨{0,1}, by change ({0,1} : Finset (Fin 6)).card = 2; decide⟩
  | true => ⟨{3,4}, by change ({3,4} : Finset (Fin 6)).card = 2; decide⟩

private noncomputable def testSlots {q : ℕ} (s : Bool → powersetCard (Fin 6) q)
    (j : Bool) : Submodule ℚ (⋀[ℚ]^q H) :=
  Submodule.span ℚ {((Pi.basisFun ℚ (Fin 6)).exteriorPower q) (s j)}

private theorem slotsRank {q : ℕ} (s : Bool → powersetCard (Fin 6) q)
    (hinj : Function.Injective s) :
    finrank ℚ (orbitSum (testSlots s) fun _ => LinearEquiv.refl ℚ H) = 2 := by
  let b := (Pi.basisFun ℚ (Fin 6)).exteriorPower q
  have h : orbitSum (testSlots s) (fun _ => LinearEquiv.refl ℚ H) =
      Submodule.span ℚ (range (b ∘ s)) := by
    simp only [orbitSum,LinearEquiv.refl_toLinearMap,exteriorPower.map_id,Submodule.map_id,
      testSlots,← Submodule.span_iUnion]
    congr 1
    ext x
    simp [b]
  rw [h,finrank_span_eq_card (b.linearIndependent.comp s hinj)]
  rfl

example :
    CubicOrbitRank
      (fun j => (((testSlots supports3 j).prod (testSlots supports2 j)).map
        (exteriorPower.Hyperplane.join 2))) 0 0 0 4 := by
  have h₃ : Function.Injective supports3 := by decide +kernel
  have h₂ : Function.Injective supports2 := by decide +kernel
  have left : CubicOrbitRank (testSlots supports3) 0 0 0 2 := by
    refine ⟨fun _ => LinearEquiv.refl ℚ H,(cubicMixedRank_iff_planes_with_background _).mpr
      ⟨Fin.elim0,Fin.elim0,Fin.elim0,fun i => i.elim0,fun i => i.elim0,fun i => i.elim0,?_⟩⟩
    exact (slotsRank supports3 h₃).ge.trans (Submodule.finrank_mono le_sup_left)
  apply retained_cubic_orbit_peel (x := 0) (l := 2) (r := 2)
    (by simp [H]) (testSlots supports3) (testSlots supports2) (by simp [H]; decide) left
  refine ⟨Fin.elim0,Fin.elim0,fun _ => LinearEquiv.refl ℚ H,fun i => i.elim0,?_⟩
  exact (slotsRank supports2 h₂).ge.trans (Submodule.finrank_mono le_sup_right)

end TwoMarkedSlots


example (hc : BDD.Computations.ComputeOK) (hs : SeedsOK gr4_43SeedIds) :
    fullGenericRank ℚ 3 43 786 = 123402 := gr43_786_rank hc hs

example : (⟨1,175,1⟩ : InternalStep).checkCore
    BDD.GeneralDegree.CubicAlternative.PacketData.root_4_39_786.leftPath.state = none := by
  decide +kernel
