module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.OrdinaryAnnotated
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.MarkedPilot
import Mathlib.Tactic
import all Mathlib.Data.List.Sort
import all BDdGLeanFormalization.GeneralDegree.Replay

open exteriorPower exteriorPower.Hyperplane Module ExteriorSquare

namespace BDD.GeneralDegree.CubicAlternative

open Multiway UnitTransfer FixedRectangular SmallBlocks PacketData ExteriorOrbit

@[expose] public section

universe u
variable {K : Type u} [Field K] [CharZero K]

/-- Actual ordinary suffix of the historical left route, retaining the
original path indices in the annotation table. -/
def gr4_253_left_suffix : MixedPath :=
  match root_4_249_167197.leftPath with
  | .split _ _ next => next
  | p => p

def gr4_253_left_annotations : List PlanLink :=
  root_4_249_167197.links.filter (fun l => l.leftSide && decide (0 < l.index))

def eligible253 (i : ℕ) : Bool := decide (i ∈ gr4_253_ordinary_indices)

set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

theorem gr4_253_left_checked :
    ordinaryAnnotatedCheck eligible253 gr4_253_left_annotations gr4_253_left_suffix 1 = true := by
  decide +kernel

theorem gr4_253_left_tail (hc : BDD.Computations.ComputeOK) : CorrelatedAchieves K gr4_253_left_suffix.state :=
  ordinary_annotated_sound hc (fun _ hi => gr4_253_ordinary_plans hc (of_decide_eq_true hi))
    gr4_253_left_checked

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
/-- The degree-four enhanced split of the Gr(4,253) left path admits
the full frozen cubic rank on the right of its actual local product. -/
theorem plan12635_split_model {K : Type*} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) :
    ∃ M : SplitModel K ((Ax 15 → K) × (Fin 221 → K)) (Coord K 252) (Coord K 251)
        (correlatedTemplateAt K 4 248 .enhanced false (.multi 15)) ⊥ 4155 false,
      M.left = ⊥ ∧ CubicMixedRank M.right 2547 209 162006 2601735 := by
  let P := PairFamily.forward (K := K) (s := 15) (by decide)
  let v : Fin 15 → Fin 221 → K := forwardDirections (by decide)
  let M := P.enhancedSplit (W := Coord K 251) 0 248 (by decide) v
    (forwardDirections_injective (by decide))
  have hP : P.enhancedTemplate (q := 4) (h := 248) (by decide) (by decide) v =
      correlatedTemplateAt K 4 248 .enhanced false (.multi 15) := by
    simp only [correlatedTemplateAt, Bool.false_eq_true, ite_false, forwardTemplateAt,
      dite_eq_left (show 3 ≤ 15 by decide), dite_eq_left (show 3 ≤ 4 by decide),
      dite_eq_left (show 15 ≤ 248+1-(15*2-2) by decide)]
    rfl
  have hr := plan12635 (K := K) hc
  exact ⟨⟨M.left,M.right,hP ▸ M.parentOrbit,M.right_dim,M.childOrbit⟩,rfl,hr⟩


private def enhancedState : MixedState := ⟨4,248,164553,2629,[⟨.multi 15,1⟩],.enhanced,false,30⟩
private def enhancedChild : MixedState := ⟨4,247,162006,4967,[],.cone,false,0⟩
private def enhancedStep : InternalStep := ⟨162006,2420,0⟩
private def enhancedRight : RightSystem :=
  ⟨2604125,[(2547,745),(162006,4),(209,249),(1,4155)],2420,30⟩

theorem gr4_253_left_spec_checked :
    internalCubicSpec root_4_249_167197.leftPath.state ⟨162006,2420,0⟩ = some allPlans[154]!.spec := by decide +kernel

theorem gr4_253_boundary_links :
    root_4_249_167197.links.filter (fun l => l.index == 0) =
      [⟨true,0,false,154⟩,⟨false,0,false,189⟩] := by decide +kernel

private theorem enhancedCore : enhancedStep.checkCore enhancedState = some (enhancedChild,enhancedRight) := by
  decide +kernel

/-- The enhanced left path of Gr(4,253), using the actual local product of
plan 8368 and the original funnel child. -/
theorem gr4_253_left_internal (hc : BDD.Computations.ComputeOK) :
    CorrelatedAchieves K root_4_249_167197.leftPath.state := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  let H := (Ax 15 → K) × (Fin 221 → K)
  have hn : finrank K H = 251 := by
    simp [H,Module.finrank_prod,Module.finrank_fintype_fun_eq_card,Ax]
  obtain ⟨M,hbot,hpre⟩ := plan12635_split_model (K := K) hc
  let P := correlatedTemplateAt K 4 248 .enhanced false (.multi 15)
  let blocks : List BlockMultiplicity := [⟨.multi 15,1⟩]
  let ps : List (BlockMultiplicity × Projection) := [⟨⟨.multi 15,1⟩,⟨4155,0,4155,false⟩⟩]
  have vl : enhancedChild.validBudget [] = true := by decide +kernel
  have lc : (nominal enhancedChild [] : ℤ) = (capacity 4 247 : ℤ)+0 := (budget_facts vl).2.2
  have vp : enhancedState.validBudget ps = true := by decide +kernel
  have lp : (nominal enhancedState ps : ℤ) = (capacity 4 248 : ℤ)+30 := (budget_facts vp).2.2
  have pr := InternalStep.core_right_budget enhancedCore
  change (enhancedRight.nominal : ℤ) = (replayCapacity 3 248 : ℤ)+(30-0) at pr
  rw [replayCapacity_eq] at pr
  let mc : Fin 1 → ℕ := fun _ => 1
  let G := Σ i, Fin (mc i)
  have : Nonempty G := ⟨⟨0,0⟩⟩
  let bslots : BlockSlots blocks ≃ G := Equiv.sigmaCongrRight (fun i =>
    finCongr (show (blocks.get i).count = mc i by fin_cases i; rfl))
  let d : Coord K 251 ≃ₗ[K] H := LinearEquiv.ofFinrankEq _ _ ((finrank_coord K _).trans hn.symm)
  have hlo : OrdinaryAchieves K enhancedChild :=
    (fixedAchieves_iff_ordinary K rfl vl).mp
      ((correlatedAchieves_iff_fixed K rfl).mp (gr4_253_left_tail (K := K) hc))
  have hm : OrdinaryMixedRank K (Coord K 251) 4 162006 4967
      (min (capacity 4 247) (nominal enhancedChild [])) := hlo.2
  obtain ⟨T,C,hT,hC,hr⟩ := ordinaryMixedRank_succ_iff.mp hm
  have wc : MixedOrbitWitness 3 162006 4967 (min (capacity 4 247) (nominal enhancedChild []))
      (fun _ : G => (⊥ : Submodule K (⋀[K]^4 (Coord K 251)))) := by
    refine ⟨T,C,fun _ => LinearEquiv.refl K _,hT,hC,?_⟩
    let Z : Submodule K (⋀[K]^4 (Coord K 251)) := ⊥
    have hzero : (⨆ _ : G, Z.map (exteriorPower.map 4 (LinearMap.id : Coord K 251 →ₗ[K] Coord K 251))) =
        ⊥ := iSup_eq_bot.mpr fun _ => Submodule.map_bot _
    change _ ≤ finrank K ↥(((⨆ i, wedgePiece (T i) 3) ⊔ (⨆ j, wedgePiece (C j) 3)) ⊔
      (⨆ _ : G, Z.map (exteriorPower.map 4 (LinearMap.id : Coord K 251 →ₗ[K] Coord K 251))))
    rw [hzero,sup_bot_eq]
    exact hr
  have wleft : MixedOrbitWitness 3 162006 4967 (min (capacity 4 247) (nominal enhancedChild []))
      (fun _ : G => M.left) := by
    rw [hbot]
    simpa only [Submodule.map_bot] using wc.transport d
  obtain ⟨X,hX⟩ := plane_of_dimension (K := K) (H := H) 4 (by omega)
  obtain ⟨Y,hY⟩ := plane_of_dimension (K := K) (H := H) 3 (by omega)
  obtain ⟨Z,hZ⟩ := plane_of_dimension (K := K) (H := H) 2 (by omega)
  have hright := direct_cubic_right_witness (G := G) (a := 164553) (b := 2629)
    (α := 162006) (β := 2420) (r := 2601735) (by omega) X Y Z hX hY hZ M.right hpre
  rw [hn] at hright
  have ht : min ((251 : ℕ).choose 3) (2601735+2420) = min (capacity 3 248) enhancedRight.nominal := by
    rw [Nat.choose_eq_fast_choose,← replayCapacity_eq]
    decide +kernel
  rw [ht] at hright
  have w := assemble_internal_of_rightWitness (k := 2) (h := 248)
    (a := 164553) (b := 2629) (α := 162006) (β := 2420)
    (by decide) (by decide) (by decide) X Y Z hX hY hZ lc lp (by decide)
    mc (fun _ => M.left) (fun _ => M.right) pr hright wleft
  let dP : (H×K) ≃ₗ[K] Coord K 252 :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_prod,Module.finrank_self,hn,finrank_coord])
  have w' : MixedOrbitWitness 3 164553 2629 (min (capacity 4 248) (nominal enhancedState ps))
      (fun _ : G => P) := w.transport_retemplate dP (fun _ : G => M.parentOrbit.symm)
  change CorrelatedAchieves K enhancedState
  refine ⟨ps,rfl,vp,(by decide +kernel),?_⟩
  apply mixedWitness_extend_slots bslots.symm.toEmbedding ?_ w'
  intro i
  have he : (blocks.get (bslots.symm i).1).block = LocalBlock.multi 15 := by
    generalize (bslots.symm i).1 = j
    fin_cases j
    rfl
  refine ⟨LinearEquiv.refl K _,?_⟩
  change (correlatedTemplateAt K 4 248 .enhanced false (blocks.get (bslots.symm i).1).block).map
    (exteriorPower.map 4 (LinearMap.id : Coord K 252 →ₗ[K] Coord K 252)) = P
  rw [he,exteriorPower.map_id,Submodule.map_id]

private def reverse253State : MixedState := ⟨249,3,2629,164553,[⟨.multi 15,1⟩],.tangent,true,4⟩
private def reverse253Child : MixedState := ⟨249,2,1,10277,[⟨.multi 15,1⟩],.cone,true,0⟩
private def reverse253Step : InternalStep := ⟨1,7649,0⟩
private def reverse253Right : RightSystem :=
  ⟨2604125,[(2628,745),(1,249),(156904,4),(1,10755)],7649,4⟩

theorem gr4_253_right_spec_checked :
    internalCubicSpec root_4_249_167197.rightPath.state ⟨1,7649,0⟩ = some allPlans[189]!.spec := by decide +kernel

private theorem reverse253Core : reverse253Step.checkCore reverse253State =
    some (reverse253Child,reverse253Right) := by decide +kernel

omit [CharZero K] in
/-- The right orbit of the selected reverse MULTI split is the exact
common-line cubic background of plan 8369. -/
private theorem reverse253RightBackground
    (vol : (⋀[K]^(finrank K (Coordinates K (Ax 15 → K) 220 × (Fin 1 → K)))
      (Coordinates K (Ax 15 → K) 220 × (Fin 1 → K))) ≃ₗ[K] K)
    (hd : 248+3 = finrank K (Coordinates K (Ax 15 → K) 220 × (Fin 1 → K))) :
    let M := (reverseTuple K (s := 15) (by decide)).tangentSplit 220 1 3 (by decide) rfl
    let e := productPairing (dualCoordinates K 15).symm 220 1
    M.right.map (complementDuality vol hd).toLinearMap =
      (cubicGroup (H := Fin 220 → K) (markedTangentPlanes K (s := 15) (by decide))).map
        (exteriorPower.map 3 e.toLinearMap) := by
  dsimp only
  let R := reverseTuple K (s := 15) (by decide)
  let F := forwardTuple K (s := 15) (by decide)
  let V := (R.common 220).withComplement 1
  let W := (F.common 1).withComplement 220
  change (⨆ i, wedgePiece (V.planes i) 247).map (complementDuality vol hd).toLinearMap =
    (⨆ i, wedgePiece ((markedTangentPlanes K (s := 15) (by decide) i).map
      (LinearMap.inl K _ (Fin 220 → K))) 2).map _
  rw [Submodule.map_iSup,Submodule.map_iSup]
  apply iSup_congr
  intro i
  have hP := productPairing_planes R F (dualCoordinates K 15).symm
    (reverse_forward_pairing (K := K) (s := 15) (by decide)) 220 1 i
  have hW : W.planes i = (markedTangentPlanes K (s := 15) (by decide) i).map
      (LinearMap.inl K _ (Fin 220 → K)) :=
    (F.common 1).withComplement_planes 220 i
  rw [← hW,RankCertificate.map_wedgePiece_equiv,
    map_tangent_complementDuality vol hd _ (V.plane_dim i)]
  exact congrArg (fun U => wedgePiece U 2) (hP.symm)

private theorem reverse253_assemble {H : Type u} [AddCommGroup H] [Module K H]
    [FiniteDimensional K H] (hn : finrank K H = 251)
    {P : Submodule K (⋀[K]^249 (Coord K 252))}
    {C : Submodule K (⋀[K]^249 (Coord K 251))}
    (M : SplitModel K H (Coord K 252) (Coord K 251) P C 10755 true)
    (hP : P = correlatedTemplateAt K 249 3 .tangent true (.multi 15))
    (hC : C = correlatedTemplateAt K 249 2 .cone true (.multi 15))
    (vol : (⋀[K]^(finrank K H) H) ≃ₗ[K] K)
    (hdim : 248+3 = finrank K H)
    (hpre : CubicMixedRank (M.right.map (complementDuality vol hdim).toLinearMap) 2628 1 156904 2596480) :
    CorrelatedAchieves K reverse253State := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hl : CorrelatedAchieves K reverse253Child :=
    Terminal.groupedSquare_correlated_achieves (allocation := [0])
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let blocks : List BlockMultiplicity := [⟨.multi 15,1⟩]
  let pcs : List (BlockMultiplicity × Projection) := [⟨⟨.multi 15,1⟩,⟨45,0,45,false⟩⟩]
  let ps : List (BlockMultiplicity × Projection) := [⟨⟨.multi 15,1⟩,⟨10800,45,10755,true⟩⟩]
  obtain ⟨pcs',hp',hvalid,_,wl⟩ := hl
  have hp : reverse253Child.projections = some pcs := rfl
  obtain rfl : pcs' = pcs := Option.some.inj (hp'.symm.trans hp)
  have lc : (nominal reverse253Child pcs : ℤ) = (capacity 249 2 : ℤ)+0 := (budget_facts hvalid).2.2
  have vp : reverse253State.validBudget ps = true := by decide +kernel
  have lp : (nominal reverse253State ps : ℤ) = (capacity 249 3 : ℤ)+4 := (budget_facts vp).2.2
  have pr := InternalStep.core_right_budget reverse253Core
  change (reverse253Right.nominal : ℤ) = (replayCapacity 248 3 : ℤ)+(4-0) at pr
  rw [replayCapacity_eq] at pr
  let mc : Fin 1 → ℕ := fun _ => 1
  let G := Σ i, Fin (mc i)
  have : Nonempty G := ⟨⟨0,0⟩⟩
  let bslots : BlockSlots blocks ≃ G := Equiv.sigmaCongrRight (fun i =>
    finCongr (show (blocks.get i).count = mc i by fin_cases i; rfl))
  let d : Coord K 251 ≃ₗ[K] H := LinearEquiv.ofFinrankEq _ _ ((finrank_coord K _).trans hn.symm)
  have hco : OrbitRelated (H := H) (V := Coord K 251) M.left
      (correlatedTemplateAt K 249 2 .cone true (.multi 15)) := by
    exact hC ▸ M.childOrbit rfl
  have wleft : MixedOrbitWitness 248 1 10277 (min (capacity 249 2) (nominal reverse253Child pcs))
      (fun _ : G => M.left) := by
    apply mixedWitness_extend_slots bslots.toEmbedding ?_ (wl.transport d)
    intro i
    have he : (blocks.get i.1).block = LocalBlock.multi 15 := by
      rcases i with ⟨i,j⟩
      fin_cases i
      rfl
    refine hco.trans ⟨d,?_⟩
    change (correlatedTemplateAt K 249 2 .cone true (.multi 15)).map
      (exteriorPower.map 249 d.toLinearMap) =
      (correlatedTemplateAt K 249 2 .cone true (blocks.get i.1).block).map
      (exteriorPower.map 249 d.toLinearMap)
    rw [he]
  obtain ⟨X,hX⟩ := plane_of_dimension (K := K) (H := H) 249 (by omega)
  obtain ⟨Y,hY⟩ := plane_of_dimension (K := K) (H := H) 248 (by omega)
  obtain ⟨Z,hZ⟩ := plane_of_dimension (K := K) (H := H) 247 (by omega)
  have hright := dual_cubic_right_witness (G := G) (a := 2629) (b := 164553) (α := 1) (β := 7649)
    (r := 2596480) hn X Y Z hX hY hZ M.right vol hdim hpre
  rw [hn] at hright
  have ht : min ((251 : ℕ).choose 3) (2596480+7649) = min (capacity 248 3) reverse253Right.nominal := by
    rw [Nat.choose_eq_fast_choose,← replayCapacity_eq]
    decide +kernel
  rw [ht] at hright
  have w := assemble_internal_of_rightWitness (k := 247) (h := 3)
    (a := 2629) (b := 164553) (α := 1) (β := 7649)
    (by decide) (by decide) (by decide) X Y Z hX hY hZ lc lp (by decide)
    mc (fun _ => M.left) (fun _ => M.right) pr hright wleft
  let dP : (H×K) ≃ₗ[K] Coord K 252 :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_prod,Module.finrank_self,hn,finrank_coord])
  have w' : MixedOrbitWitness 248 2629 164553
      (min (capacity 249 3) (nominal reverse253State ps))
      (fun _ : G => P) := w.transport_retemplate dP (fun _ : G => M.parentOrbit.symm)
  refine ⟨ps,rfl,vp,(by decide +kernel),?_⟩
  apply mixedWitness_extend_slots bslots.symm.toEmbedding ?_ w'
  intro i
  have he : (blocks.get (bslots.symm i).1).block = LocalBlock.multi 15 := by
    generalize (bslots.symm i).1 = j
    fin_cases j
    rfl
  refine ⟨LinearEquiv.refl K _,?_⟩
  change (correlatedTemplateAt K 249 3 .tangent true (blocks.get (bslots.symm i).1).block).map
    (exteriorPower.map 249 (LinearMap.id : Coord K 252 →ₗ[K] Coord K 252)) = P
  rw [hP,he,exteriorPower.map_id,Submodule.map_id]

/-- Verified alternative internal step of the Gr(4,253) route. -/
theorem gr4_253_right_internal (hc : BDD.Computations.ComputeOK) :
    CorrelatedAchieves K root_4_249_167197.rightPath.state := by
  let H := Coordinates K (Ax 15 → K) 220 × (Fin 1 → K)
  let R := reverseTuple K (s := 15) (by decide)
  let E := (R.common 220).withComplement 1
  have hn : finrank K H = 251 := E.ambient
  let M := R.tangentSplit 220 1 3 (by decide) rfl
  let vol : (⋀[K]^(finrank K H) H) ≃ₗ[K] K :=
    LinearEquiv.ofFinrankEq _ _ (by rw [exteriorPower.finrank_eq,Nat.choose_self,Module.finrank_self])
  have hdim : 248+3 = finrank K H := hn.symm
  let e := productPairing (dualCoordinates K 15).symm 220 1
  have hpref := (plan12670 (K := K) hc).map_equiv e
  have hbg := reverse253RightBackground (K := K) vol hdim
  have hpre : CubicMixedRank (M.right.map (complementDuality vol hdim).toLinearMap) 2628 1 156904 2596480 :=
    hbg.symm ▸ hpref
  exact reverse253_assemble hn M (by rfl) (by rfl) vol hdim hpre


theorem gr4_253_167197 (hc : BDD.Computations.ComputeOK) : AchievesRoot K ⟨4,249,167197⟩ := by
  let r := root_4_249_167197
  exact RootStep.sound_correlated (step := r.step) (left := r.leftPath.state)
    (right := r.rightPath.state) (by decide +kernel)
    (gr4_253_left_internal hc) (gr4_253_right_internal hc)

theorem gr4_253_167197_rank (hc : BDD.Computations.ComputeOK) :
    fullGenericRank K 3 253 167197 = 166695375 := by
  have hu := rank_profile_upper (K := K) (p := 3) (n := 253) (by decide) 167197
  have hl := gr4_253_167197 (K := K) hc
  have he : min (RootKey.ambient ⟨4,249,167197⟩) (RootKey.nominal ⟨4,249,167197⟩) = 166695375 := by
    rw [RootKey.ambient,← replayCapacity_eq]
    decide +kernel
  exact le_antisymm (hu.trans (by rw [Nat.choose_eq_fast_choose]; decide +kernel)) (he ▸ hl)

end
end BDD.GeneralDegree.CubicAlternative
