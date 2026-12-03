module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.MarkedPrefix
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.MarkedRight
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.GroupedReplay
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.OrdinaryPilots
import Mathlib.Tactic
import all Mathlib.Data.List.Sort
import all BDdGLeanFormalization.GeneralDegree.Replay

open Module exteriorPower exteriorPower.Hyperplane ExteriorSquare

namespace BDD.GeneralDegree.CubicAlternative

open Multiway UnitTransfer FixedRectangular SmallBlocks PacketData

@[expose] public section

set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

universe u
variable {K : Type u} [Field K] [CharZero K]

theorem plan8360 (hc : BDD.Computations.ComputeOK) :
    CubicMixedRank (cubicGroup (H := Fin 374 → K) (markedTangentPlanes K (s := 4) (by decide)))
      allPlans[0]!.spec.a allPlans[0]!.spec.c allPlans[0]!.spec.b allPlans[0]!.spec.nominal := by
  change CubicMixedRank (cubicGroup (H := Fin 374 → K) (markedTangentPlanes K (s := 4) (by decide)))
    6136 1 566850 9273497
  apply one_marked_tangent_prefix_of_computations hc (by decide) (by decide)
    (by rw [Nat.choose_eq_fast_choose]; decide +kernel)
    (by rw [Nat.choose_eq_fast_choose]; decide +kernel)

def markedPilotState : MixedState := ⟨381,3,6137,584840,[⟨.multi 4,1⟩],.tangent,true,1056⟩
def markedPilotChild : MixedState := ⟨381,2,1,24126,[⟨.multi 4,1⟩],.cone,true,0⟩
def markedPilotStep : InternalStep := ⟨1,17990,0⟩
def markedPilotRight : RightSystem :=
  ⟨9290431,[(6136,1141),(1,381),(566850,4),(1,4540)],17990,1056⟩

theorem markedPilot_spec_checked :
    internalCubicSpec markedPilotState markedPilotStep = some allPlans[0]!.spec := by decide +kernel

theorem markedPilotCore : markedPilotStep.checkCore markedPilotState =
    some (markedPilotChild,markedPilotRight) := by decide +kernel

omit [CharZero K] in
/-- The right orbit of the selected reverse MULTI split is the exact
common-line cubic background of plan 8360. -/
private theorem markedPilotRightBackground
    (vol : (⋀[K]^(finrank K (Coordinates K (Ax 4 → K) 374 × (Fin 1 → K)))
      (Coordinates K (Ax 4 → K) 374 × (Fin 1 → K))) ≃ₗ[K] K)
    (hd : 380+3 = finrank K (Coordinates K (Ax 4 → K) 374 × (Fin 1 → K))) :
    let M := (reverseTuple K (s := 4) (by decide)).tangentSplit 374 1 3 (by decide) rfl
    let e := productPairing (dualCoordinates K 4).symm 374 1
    M.right.map (complementDuality vol hd).toLinearMap =
      (cubicGroup (H := Fin 374 → K) (markedTangentPlanes K (s := 4) (by decide))).map
        (exteriorPower.map 3 e.toLinearMap) := by
  dsimp only
  let R := reverseTuple K (s := 4) (by decide)
  let F := forwardTuple K (s := 4) (by decide)
  let V := (R.common 374).withComplement 1
  let W := (F.common 1).withComplement 374
  change (⨆ i, wedgePiece (V.planes i) 379).map (complementDuality vol hd).toLinearMap =
    (⨆ i, wedgePiece ((markedTangentPlanes K (s := 4) (by decide) i).map
      (LinearMap.inl K _ (Fin 374 → K))) 2).map _
  rw [Submodule.map_iSup,Submodule.map_iSup]
  apply iSup_congr
  intro i
  have hP := productPairing_planes R F (dualCoordinates K 4).symm
    (reverse_forward_pairing (K := K) (s := 4) (by decide)) 374 1 i
  have hW : W.planes i = (markedTangentPlanes K (s := 4) (by decide) i).map
      (LinearMap.inl K _ (Fin 374 → K)) :=
    (F.common 1).withComplement_planes 374 i
  rw [← hW,RankCertificate.map_wedgePiece_equiv,
    map_tangent_complementDuality vol hd _ (V.plane_dim i)]
  exact congrArg (fun U => wedgePiece U 2) (hP.symm)

private theorem markedPilot_assemble {H : Type u} [AddCommGroup H] [Module K H]
    [FiniteDimensional K H] (hn : finrank K H = 383)
    {P : Submodule K (⋀[K]^381 (Coord K 384))}
    {C : Submodule K (⋀[K]^381 (Coord K 383))}
    (M : SplitModel K H (Coord K 384) (Coord K 383) P C 4540 true)
    (hP : P = correlatedTemplateAt K 381 3 .tangent true (.multi 4))
    (hC : C = correlatedTemplateAt K 381 2 .cone true (.multi 4))
    (vol : (⋀[K]^(finrank K H) H) ≃ₗ[K] K)
    (hdim : 380+3 = finrank K H)
    (hpre : CubicMixedRank (M.right.map (complementDuality vol hdim).toLinearMap) 6136 1 566850 9273497) :
    CorrelatedAchieves K markedPilotState := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hl : CorrelatedAchieves K markedPilotChild :=
    Terminal.groupedSquare_correlated_achieves (allocation := [0])
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let blocks : List BlockMultiplicity := [⟨.multi 4,1⟩]
  let pcs : List (BlockMultiplicity × Projection) := [⟨⟨.multi 4,1⟩,⟨12,0,12,false⟩⟩]
  let ps : List (BlockMultiplicity × Projection) := [⟨⟨.multi 4,1⟩,⟨4552,12,4540,true⟩⟩]
  obtain ⟨pcs',hp',hvalid,_,wl⟩ := hl
  have hp : markedPilotChild.projections = some pcs := rfl
  obtain rfl : pcs' = pcs := Option.some.inj (hp'.symm.trans hp)
  have lc : (nominal markedPilotChild pcs : ℤ) = (capacity 381 2 : ℤ)+0 := (budget_facts hvalid).2.2
  have vp : markedPilotState.validBudget ps = true := by decide +kernel
  have lp : (nominal markedPilotState ps : ℤ) = (capacity 381 3 : ℤ)+1056 := (budget_facts vp).2.2
  have pr := InternalStep.core_right_budget markedPilotCore
  change (markedPilotRight.nominal : ℤ) = (replayCapacity 380 3 : ℤ)+(1056-0) at pr
  rw [replayCapacity_eq] at pr
  let mc : Fin 1 → ℕ := fun _ => 1
  let G := Σ i, Fin (mc i)
  have : Nonempty G := ⟨⟨0,0⟩⟩
  let bslots : BlockSlots blocks ≃ G := Equiv.sigmaCongrRight (fun i =>
    finCongr (show (blocks.get i).count = mc i by fin_cases i; rfl))
  let d : Coord K 383 ≃ₗ[K] H := LinearEquiv.ofFinrankEq _ _ ((finrank_coord K _).trans hn.symm)
  have hco : OrbitRelated (H := H) (V := Coord K 383) M.left
      (correlatedTemplateAt K 381 2 .cone true (.multi 4)) := by
    exact hC ▸ M.childOrbit rfl
  have wleft : MixedOrbitWitness 380 1 24126 (min (capacity 381 2) (nominal markedPilotChild pcs))
      (fun _ : G => M.left) := by
    apply mixedWitness_extend_slots bslots.toEmbedding ?_ (wl.transport d)
    intro i
    have he : (blocks.get i.1).block = LocalBlock.multi 4 := by
      rcases i with ⟨i,j⟩
      fin_cases i
      rfl
    refine hco.trans ⟨d,?_⟩
    change (correlatedTemplateAt K 381 2 .cone true (.multi 4)).map
      (exteriorPower.map 381 d.toLinearMap) =
      (correlatedTemplateAt K 381 2 .cone true (blocks.get i.1).block).map
      (exteriorPower.map 381 d.toLinearMap)
    rw [he]
  obtain ⟨X,hX⟩ := plane_of_dimension (K := K) (H := H) 381 (by omega)
  obtain ⟨Y,hY⟩ := plane_of_dimension (K := K) (H := H) 380 (by omega)
  obtain ⟨Z,hZ⟩ := plane_of_dimension (K := K) (H := H) 379 (by omega)
  have hright := dual_cubic_right_witness (G := G) (a := 6137) (b := 584840) (α := 1) (β := 17990)
    (r := 9273497) hn X Y Z hX hY hZ M.right vol hdim hpre
  rw [hn] at hright
  have ht : min ((383 : ℕ).choose 3) (9273497+17990) = min (capacity 380 3) markedPilotRight.nominal := by
    rw [Nat.choose_eq_fast_choose,← replayCapacity_eq]
    decide +kernel
  rw [ht] at hright
  have w := assemble_internal_of_rightWitness (k := 379) (h := 3)
    (a := 6137) (b := 584840) (α := 1) (β := 17990)
    (by decide) (by decide) (by decide) X Y Z hX hY hZ lc lp (by decide)
    mc (fun _ => M.left) (fun _ => M.right) pr hright wleft
  let dP : (H×K) ≃ₗ[K] Coord K 384 :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_prod,Module.finrank_self,hn,finrank_coord])
  have w' : MixedOrbitWitness 380 6137 584840
      (min (capacity 381 3) (nominal markedPilotState ps))
      (fun _ : G => P) := w.transport_retemplate dP (fun _ : G => M.parentOrbit.symm)
  refine ⟨ps,rfl,vp,(by decide +kernel),?_⟩
  apply mixedWitness_extend_slots bslots.symm.toEmbedding ?_ w'
  intro i
  have he : (blocks.get (bslots.symm i).1).block = LocalBlock.multi 4 := by
    generalize (bslots.symm i).1 = j
    fin_cases j
    rfl
  refine ⟨LinearEquiv.refl K _,?_⟩
  change (correlatedTemplateAt K 381 3 .tangent true (blocks.get (bslots.symm i).1).block).map
    (exteriorPower.map 381 (LinearMap.id : Coord K 384 →ₗ[K] Coord K 384)) = P
  rw [hP,he,exteriorPower.map_id,Submodule.map_id]

/-- Verified alternative internal step of the Gr(4,385) route. -/
theorem markedPilot_internal (hc : BDD.Computations.ComputeOK) :
    CorrelatedAchieves K markedPilotState := by
  let H := Coordinates K (Ax 4 → K) 374 × (Fin 1 → K)
  let R := reverseTuple K (s := 4) (by decide)
  let E := (R.common 374).withComplement 1
  have hn : finrank K H = 383 := E.ambient
  let M := R.tangentSplit 374 1 3 (by decide) rfl
  let vol : (⋀[K]^(finrank K H) H) ≃ₗ[K] K :=
    LinearEquiv.ofFinrankEq _ _ (by rw [exteriorPower.finrank_eq,Nat.choose_self,Module.finrank_self])
  have hdim : 380+3 = finrank K H := hn.symm
  let e := productPairing (dualCoordinates K 4).symm 374 1
  have hpref := (plan8360 (K := K) hc).map_equiv e
  have hbg := markedPilotRightBackground (K := K) vol hdim
  have hpre : CubicMixedRank (M.right.map (complementDuality vol hdim).toLinearMap) 6136 1 566850 9273497 :=
    hbg.symm ▸ hpref
  exact markedPilot_assemble hn M (by rfl) (by rfl) vol hdim hpre

theorem gr4_385_590981 (hc : BDD.Computations.ComputeOK) : AchievesRoot K ⟨4,381,590981⟩ := by
  let r := root_4_381_590981
  exact RootStep.sound_correlated (step := r.step) (left := r.leftPath.state)
    (right := r.rightPath.state) (by decide +kernel)
    (MixedPath.sound_correlated_full_rectangular_closed hc (p := r.leftPath) (by decide +kernel) (by decide +kernel))
    (markedPilot_internal hc)

theorem gr4_385_590981_rank (hc : BDD.Computations.ComputeOK) :
    fullGenericRank K 3 385 590981 = 901244960 := by
  have hu := rank_profile_upper (K := K) (p := 3) (n := 385) (by decide) 590981
  have hl := gr4_385_590981 (K := K) hc
  have he : min (RootKey.ambient ⟨4,381,590981⟩) (RootKey.nominal ⟨4,381,590981⟩) = 901244960 := by
    rw [RootKey.ambient,← replayCapacity_eq]
    decide +kernel
  exact le_antisymm (hu.trans (by rw [Nat.choose_eq_fast_choose]; decide +kernel)) (he ▸ hl)

end
end BDD.GeneralDegree.CubicAlternative
