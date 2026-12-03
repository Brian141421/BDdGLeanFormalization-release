module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.EnhancedPilot
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.MarkedPilot
import Mathlib.Tactic
import all Mathlib.Data.List.Sort
import all BDdGLeanFormalization.GeneralDegree.Replay

open exteriorPower exteriorPower.Hyperplane Module ExteriorSquare

namespace BDD.GeneralDegree.CubicAlternative

open Multiway UnitTransfer FixedRectangular SmallBlocks PacketData ExteriorOrbit

@[expose] public section

set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

universe u
variable {K : Type u} [Field K] [CharZero K]

private def enhancedState : MixedState := ⟨4,385,608050,6280,[⟨.multi 22,1⟩],.enhanced,false,45⟩
private def enhancedChild : MixedState := ⟨4,384,602140,11141,[],.cone,false,0⟩
private def enhancedStep : InternalStep := ⟨602140,5231,0⟩
private def enhancedRight : RightSystem :=
  ⟨9660036,[(5910,1156),(602140,4),(1049,386),(1,9416)],5231,45⟩

private theorem enhancedCore : enhancedStep.checkCore enhancedState = some (enhancedChild,enhancedRight) := by
  decide +kernel

/-- The enhanced left path of Gr(4,390), using the actual local product of
plan 8368 and the original funnel child. -/
theorem gr4_390_left_internal (hc : BDD.Computations.ComputeOK) :
    CorrelatedAchieves K root_4_386_614352.leftPath.state := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  let H := (Ax 22 → K) × (Fin 344 → K)
  have hn : finrank K H = 388 := by
    simp [H,Module.finrank_prod,Module.finrank_fintype_fun_eq_card,Ax]
  obtain ⟨M,hbot,hpre⟩ := plan8368_split_model (K := K) hc
  let P := correlatedTemplateAt K 4 385 .enhanced false (.multi 22)
  let blocks : List BlockMultiplicity := [⟨.multi 22,1⟩]
  let ps : List (BlockMultiplicity × Projection) := [⟨⟨.multi 22,1⟩,⟨9416,0,9416,false⟩⟩]
  have vl : enhancedChild.validBudget [] = true := by decide +kernel
  have lc : (nominal enhancedChild [] : ℤ) = (capacity 4 384 : ℤ)+0 := (budget_facts vl).2.2
  have vp : enhancedState.validBudget ps = true := by decide +kernel
  have lp : (nominal enhancedState ps : ℤ) = (capacity 4 385 : ℤ)+45 := (budget_facts vp).2.2
  have pr := InternalStep.core_right_budget enhancedCore
  change (enhancedRight.nominal : ℤ) = (replayCapacity 3 385 : ℤ)+(45-0) at pr
  rw [replayCapacity_eq] at pr
  let mc : Fin 1 → ℕ := fun _ => 1
  let G := Σ i, Fin (mc i)
  have : Nonempty G := ⟨⟨0,0⟩⟩
  let bslots : BlockSlots blocks ≃ G := Equiv.sigmaCongrRight (fun i =>
    finCongr (show (blocks.get i).count = mc i by fin_cases i; rfl))
  let d : Coord K 388 ≃ₗ[K] H := LinearEquiv.ofFinrankEq _ _ ((finrank_coord K _).trans hn.symm)
  have hlo : OrdinaryAchieves K enhancedChild :=
    Terminal.funnel4_achieves_of_computations hc (by decide +kernel)
  have hm : OrdinaryMixedRank K (Coord K 388) 4 602140 11141
      (min (capacity 4 384) (nominal enhancedChild [])) := hlo.2
  obtain ⟨T,C,hT,hC,hr⟩ := ordinaryMixedRank_succ_iff.mp hm
  have wc : MixedOrbitWitness 3 602140 11141 (min (capacity 4 384) (nominal enhancedChild []))
      (fun _ : G => (⊥ : Submodule K (⋀[K]^4 (Coord K 388)))) := by
    refine ⟨T,C,fun _ => LinearEquiv.refl K _,hT,hC,?_⟩
    let Z : Submodule K (⋀[K]^4 (Coord K 388)) := ⊥
    have hzero : (⨆ _ : G, Z.map (exteriorPower.map 4 (LinearMap.id : Coord K 388 →ₗ[K] Coord K 388))) =
        ⊥ := iSup_eq_bot.mpr fun _ => Submodule.map_bot _
    change _ ≤ finrank K ↥(((⨆ i, wedgePiece (T i) 3) ⊔ (⨆ j, wedgePiece (C j) 3)) ⊔
      (⨆ _ : G, Z.map (exteriorPower.map 4 (LinearMap.id : Coord K 388 →ₗ[K] Coord K 388))))
    rw [hzero,sup_bot_eq]
    exact hr
  have wleft : MixedOrbitWitness 3 602140 11141 (min (capacity 4 384) (nominal enhancedChild []))
      (fun _ : G => M.left) := by
    rw [hbot]
    simpa only [Submodule.map_bot] using wc.transport d
  obtain ⟨X,hX⟩ := plane_of_dimension (K := K) (H := H) 4 (by omega)
  obtain ⟨Y,hY⟩ := plane_of_dimension (K := K) (H := H) 3 (by omega)
  obtain ⟨Z,hZ⟩ := plane_of_dimension (K := K) (H := H) 2 (by omega)
  have hright := direct_cubic_right_witness (G := G) (a := 608050) (b := 6280)
    (α := 602140) (β := 5231) (r := 9654850) (by omega) X Y Z hX hY hZ M.right hpre
  rw [hn] at hright
  have ht : min ((388 : ℕ).choose 3) (9654850+5231) = min (capacity 3 385) enhancedRight.nominal := by
    rw [Nat.choose_eq_fast_choose,← replayCapacity_eq]
    decide +kernel
  rw [ht] at hright
  have w := assemble_internal_of_rightWitness (k := 2) (h := 385)
    (a := 608050) (b := 6280) (α := 602140) (β := 5231)
    (by decide) (by decide) (by decide) X Y Z hX hY hZ lc lp (by decide)
    mc (fun _ => M.left) (fun _ => M.right) pr hright wleft
  let dP : (H×K) ≃ₗ[K] Coord K 389 :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_prod,Module.finrank_self,hn,finrank_coord])
  have w' : MixedOrbitWitness 3 608050 6280 (min (capacity 4 385) (nominal enhancedState ps))
      (fun _ : G => P) := w.transport_retemplate dP (fun _ : G => M.parentOrbit.symm)
  change CorrelatedAchieves K enhancedState
  refine ⟨ps,rfl,vp,(by decide +kernel),?_⟩
  apply mixedWitness_extend_slots bslots.symm.toEmbedding ?_ w'
  intro i
  have he : (blocks.get (bslots.symm i).1).block = LocalBlock.multi 22 := by
    generalize (bslots.symm i).1 = j
    fin_cases j
    rfl
  refine ⟨LinearEquiv.refl K _,?_⟩
  change (correlatedTemplateAt K 4 385 .enhanced false (blocks.get (bslots.symm i).1).block).map
    (exteriorPower.map 4 (LinearMap.id : Coord K 389 →ₗ[K] Coord K 389)) = P
  rw [he,exteriorPower.map_id,Submodule.map_id]

def reversePilotState : MixedState := ⟨386,3,6280,608050,[⟨.multi 22,1⟩],.tangent,true,180⟩
def reversePilotChild : MixedState := ⟨386,2,0,25004,[⟨.multi 22,1⟩],.cone,true,0⟩
def reversePilotStep : InternalStep := ⟨0,18724,0⟩
def reversePilotRight : RightSystem :=
  ⟨9660036,[(6280,1156),(0,386),(589326,4),(1,24508)],18724,180⟩

theorem reversePilot_spec_checked :
    internalCubicSpec reversePilotState reversePilotStep = some allPlans[2]!.spec := by decide +kernel

theorem reversePilotCore : reversePilotStep.checkCore reversePilotState =
    some (reversePilotChild,reversePilotRight) := by decide +kernel

omit [CharZero K] in
/-- The right orbit of the selected reverse MULTI split is the exact
common-line cubic background of plan 8369. -/
private theorem reversePilotRightBackground
    (vol : (⋀[K]^(finrank K (Coordinates K (Ax 22 → K) 343 × (Fin 1 → K)))
      (Coordinates K (Ax 22 → K) 343 × (Fin 1 → K))) ≃ₗ[K] K)
    (hd : 385+3 = finrank K (Coordinates K (Ax 22 → K) 343 × (Fin 1 → K))) :
    let M := (reverseTuple K (s := 22) (by decide)).tangentSplit 343 1 3 (by decide) rfl
    let e := productPairing (dualCoordinates K 22).symm 343 1
    M.right.map (complementDuality vol hd).toLinearMap =
      (cubicGroup (H := Fin 343 → K) (markedTangentPlanes K (s := 22) (by decide))).map
        (exteriorPower.map 3 e.toLinearMap) := by
  dsimp only
  let R := reverseTuple K (s := 22) (by decide)
  let F := forwardTuple K (s := 22) (by decide)
  let V := (R.common 343).withComplement 1
  let W := (F.common 1).withComplement 343
  change (⨆ i, wedgePiece (V.planes i) 384).map (complementDuality vol hd).toLinearMap =
    (⨆ i, wedgePiece ((markedTangentPlanes K (s := 22) (by decide) i).map
      (LinearMap.inl K _ (Fin 343 → K))) 2).map _
  rw [Submodule.map_iSup,Submodule.map_iSup]
  apply iSup_congr
  intro i
  have hP := productPairing_planes R F (dualCoordinates K 22).symm
    (reverse_forward_pairing (K := K) (s := 22) (by decide)) 343 1 i
  have hW : W.planes i = (markedTangentPlanes K (s := 22) (by decide) i).map
      (LinearMap.inl K _ (Fin 343 → K)) :=
    (F.common 1).withComplement_planes 343 i
  rw [← hW,RankCertificate.map_wedgePiece_equiv,
    map_tangent_complementDuality vol hd _ (V.plane_dim i)]
  exact congrArg (fun U => wedgePiece U 2) (hP.symm)

private theorem reversePilot_assemble {H : Type u} [AddCommGroup H] [Module K H]
    [FiniteDimensional K H] (hn : finrank K H = 388)
    {P : Submodule K (⋀[K]^386 (Coord K 389))}
    {C : Submodule K (⋀[K]^386 (Coord K 388))}
    (M : SplitModel K H (Coord K 389) (Coord K 388) P C 24508 true)
    (hP : P = correlatedTemplateAt K 386 3 .tangent true (.multi 22))
    (hC : C = correlatedTemplateAt K 386 2 .cone true (.multi 22))
    (vol : (⋀[K]^(finrank K H) H) ≃ₗ[K] K)
    (hdim : 385+3 = finrank K H)
    (hpre : CubicMixedRank (M.right.map (complementDuality vol hdim).toLinearMap) 6280 0 589326 9641492) :
    CorrelatedAchieves K reversePilotState := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hl : CorrelatedAchieves K reversePilotChild :=
    Terminal.groupedSquare_correlated_achieves (allocation := [0])
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let blocks : List BlockMultiplicity := [⟨.multi 22,1⟩]
  let pcs : List (BlockMultiplicity × Projection) := [⟨⟨.multi 22,1⟩,⟨66,0,66,false⟩⟩]
  let ps : List (BlockMultiplicity × Projection) := [⟨⟨.multi 22,1⟩,⟨24574,66,24508,true⟩⟩]
  obtain ⟨pcs',hp',hvalid,_,wl⟩ := hl
  have hp : reversePilotChild.projections = some pcs := rfl
  obtain rfl : pcs' = pcs := Option.some.inj (hp'.symm.trans hp)
  have lc : (nominal reversePilotChild pcs : ℤ) = (capacity 386 2 : ℤ)+0 := (budget_facts hvalid).2.2
  have vp : reversePilotState.validBudget ps = true := by decide +kernel
  have lp : (nominal reversePilotState ps : ℤ) = (capacity 386 3 : ℤ)+180 := (budget_facts vp).2.2
  have pr := InternalStep.core_right_budget reversePilotCore
  change (reversePilotRight.nominal : ℤ) = (replayCapacity 385 3 : ℤ)+(180-0) at pr
  rw [replayCapacity_eq] at pr
  let mc : Fin 1 → ℕ := fun _ => 1
  let G := Σ i, Fin (mc i)
  have : Nonempty G := ⟨⟨0,0⟩⟩
  let bslots : BlockSlots blocks ≃ G := Equiv.sigmaCongrRight (fun i =>
    finCongr (show (blocks.get i).count = mc i by fin_cases i; rfl))
  let d : Coord K 388 ≃ₗ[K] H := LinearEquiv.ofFinrankEq _ _ ((finrank_coord K _).trans hn.symm)
  have hco : OrbitRelated (H := H) (V := Coord K 388) M.left
      (correlatedTemplateAt K 386 2 .cone true (.multi 22)) := by
    exact hC ▸ M.childOrbit rfl
  have wleft : MixedOrbitWitness 385 0 25004 (min (capacity 386 2) (nominal reversePilotChild pcs))
      (fun _ : G => M.left) := by
    apply mixedWitness_extend_slots bslots.toEmbedding ?_ (wl.transport d)
    intro i
    have he : (blocks.get i.1).block = LocalBlock.multi 22 := by
      rcases i with ⟨i,j⟩
      fin_cases i
      rfl
    refine hco.trans ⟨d,?_⟩
    change (correlatedTemplateAt K 386 2 .cone true (.multi 22)).map
      (exteriorPower.map 386 d.toLinearMap) =
      (correlatedTemplateAt K 386 2 .cone true (blocks.get i.1).block).map
      (exteriorPower.map 386 d.toLinearMap)
    rw [he]
  obtain ⟨X,hX⟩ := plane_of_dimension (K := K) (H := H) 386 (by omega)
  obtain ⟨Y,hY⟩ := plane_of_dimension (K := K) (H := H) 385 (by omega)
  obtain ⟨Z,hZ⟩ := plane_of_dimension (K := K) (H := H) 384 (by omega)
  have hright := dual_cubic_right_witness (G := G) (a := 6280) (b := 608050) (α := 0) (β := 18724)
    (r := 9641492) hn X Y Z hX hY hZ M.right vol hdim hpre
  rw [hn] at hright
  have ht : min ((388 : ℕ).choose 3) (9641492+18724) = min (capacity 385 3) reversePilotRight.nominal := by
    rw [Nat.choose_eq_fast_choose,← replayCapacity_eq]
    decide +kernel
  rw [ht] at hright
  have w := assemble_internal_of_rightWitness (k := 384) (h := 3)
    (a := 6280) (b := 608050) (α := 0) (β := 18724)
    (by decide) (by decide) (by decide) X Y Z hX hY hZ lc lp (by decide)
    mc (fun _ => M.left) (fun _ => M.right) pr hright wleft
  let dP : (H×K) ≃ₗ[K] Coord K 389 :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_prod,Module.finrank_self,hn,finrank_coord])
  have w' : MixedOrbitWitness 385 6280 608050
      (min (capacity 386 3) (nominal reversePilotState ps))
      (fun _ : G => P) := w.transport_retemplate dP (fun _ : G => M.parentOrbit.symm)
  refine ⟨ps,rfl,vp,(by decide +kernel),?_⟩
  apply mixedWitness_extend_slots bslots.symm.toEmbedding ?_ w'
  intro i
  have he : (blocks.get (bslots.symm i).1).block = LocalBlock.multi 22 := by
    generalize (bslots.symm i).1 = j
    fin_cases j
    rfl
  refine ⟨LinearEquiv.refl K _,?_⟩
  change (correlatedTemplateAt K 386 3 .tangent true (blocks.get (bslots.symm i).1).block).map
    (exteriorPower.map 386 (LinearMap.id : Coord K 389 →ₗ[K] Coord K 389)) = P
  rw [hP,he,exteriorPower.map_id,Submodule.map_id]

/-- Verified alternative internal step of the Gr(4,390) route. -/
theorem gr4_390_right_internal (hc : BDD.Computations.ComputeOK) :
    CorrelatedAchieves K root_4_386_614352.rightPath.state := by
  let H := Coordinates K (Ax 22 → K) 343 × (Fin 1 → K)
  let R := reverseTuple K (s := 22) (by decide)
  let E := (R.common 343).withComplement 1
  have hn : finrank K H = 388 := E.ambient
  let M := R.tangentSplit 343 1 3 (by decide) rfl
  let vol : (⋀[K]^(finrank K H) H) ≃ₗ[K] K :=
    LinearEquiv.ofFinrankEq _ _ (by rw [exteriorPower.finrank_eq,Nat.choose_self,Module.finrank_self])
  have hdim : 385+3 = finrank K H := hn.symm
  let e := productPairing (dualCoordinates K 22).symm 343 1
  have hpref := (plan8369 (K := K) hc).map_equiv e
  have hbg := reversePilotRightBackground (K := K) vol hdim
  have hpre : CubicMixedRank (M.right.map (complementDuality vol hdim).toLinearMap) 6280 0 589326 9641492 :=
    hbg.symm ▸ hpref
  exact reversePilot_assemble hn M (by rfl) (by rfl) vol hdim hpre


theorem gr4_390_614352 (hc : BDD.Computations.ComputeOK) : AchievesRoot K ⟨4,386,614352⟩ := by
  let r := root_4_386_614352
  exact RootStep.sound_correlated (step := r.step) (left := r.leftPath.state)
    (right := r.rightPath.state) (by decide +kernel)
    (gr4_390_left_internal hc) (gr4_390_right_internal hc)

theorem gr4_390_614352_rank (hc : BDD.Computations.ComputeOK) :
    fullGenericRank K 3 390 614352 = 949173615 := by
  have hu := rank_profile_upper (K := K) (p := 3) (n := 390) (by decide) 614352
  have hl := gr4_390_614352 (K := K) hc
  have he : min (RootKey.ambient ⟨4,386,614352⟩) (RootKey.nominal ⟨4,386,614352⟩) = 949173615 := by
    rw [RootKey.ambient,← replayCapacity_eq]
    decide +kernel
  exact le_antisymm (hu.trans (by rw [Nat.choose_eq_fast_choose]; decide +kernel)) (he ▸ hl)

end
end BDD.GeneralDegree.CubicAlternative
