module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.Gr43Retained
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.Gr43OrdinaryReplay
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.MarkedRight
import Mathlib.Tactic

open exteriorPower exteriorPower.Hyperplane Module ExteriorSquare

namespace BDD.GeneralDegree.CubicAlternative

open Multiway UnitTransfer FixedRectangular SmallBlocks PacketData ExteriorOrbit

@[expose] public section

universe u
variable {K H : Type u} [Field K] [CharZero K] [AddCommGroup H] [Module K H]
  [FiniteDimensional K H]

private def blocks43 : List BlockMultiplicity := [⟨.reverseMulti 3, 1⟩]
private def copies43 : Fin 1 → ℕ := fun _ => 1
private abbrev Slots43 := Σ i, Fin (copies43 i)

private instance : Nonempty Slots43 := ⟨⟨0,⟨0,by decide⟩⟩⟩

private def slots43 : BlockSlots blocks43 ≃ Slots43 :=
  Equiv.sigmaCongrRight fun i => finCongr (by fin_cases i; rfl)

private theorem label43 (i : BlockSlots blocks43) : (blocks43.get i.1).block = .reverseMulti 3 := by
  rcases i with ⟨i,j⟩
  fin_cases i
  rfl

def gr43RightMarkedCone : MixedState := ⟨4,37,646,129,[⟨.reverseMulti 3, 1⟩],.cone,true,0⟩
private def coneChild43 : MixedState := ⟨4,36,592,150,[],.cone,true,0⟩
def gr43RightMarkedTangent : MixedState := ⟨4,38,710,73,[⟨.reverseMulti 3, 1⟩],.tangent,true,-6⟩
private def coneProjections43 : List (BlockMultiplicity × Projection) :=
  [(⟨.reverseMulti 3, 1⟩, ⟨114,0,114,false⟩)]
private def tangentProjections43 : List (BlockMultiplicity × Projection) :=
  [(⟨.reverseMulti 3, 1⟩, ⟨447,114,333,true⟩)]

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

private theorem finish43 {h a b p : ℕ} {tag : GroupTag} {o : ℤ}
    (hn : finrank K H = 4+(h-1))
    (ps : List (BlockMultiplicity × Projection))
    (hp : (⟨4,h,a,b,blocks43,tag,true,o⟩ : MixedState).projections = some ps)
    (hv : (⟨4,h,a,b,blocks43,tag,true,o⟩ : MixedState).validBudget ps = true)
    (hs : (⟨4,h,a,b,blocks43,tag,true,o⟩ : MixedState).correlatedSupported = true)
    (hh : 1 ≤ h)
    (P : Submodule K (⋀[K]^4 (H×K)))
    (horbit : OrbitRelated P (correlatedTemplateAt K 4 h tag true (.reverseMulti 3)))
    (hw : MixedOrbitWitness 3 a b (min (capacity 4 h) p) (fun _ : Slots43 => P))
    (he : p = nominal ⟨4,h,a,b,blocks43,tag,true,o⟩ ps) :
    CorrelatedAchieves K ⟨4,h,a,b,blocks43,tag,true,o⟩ := by
  let d : (H×K) ≃ₗ[K] Coord K (4+h) := LinearEquiv.ofFinrankEq _ _ (by
    rw [finrank_prod,finrank_self,hn,finrank_coord]
    omega)
  have hmap := hw.transport_retemplate d (fun _ : Slots43 => horbit.symm)
  rw [he] at hmap
  refine ⟨ps,hp,hv,hs,?_⟩
  apply mixedWitness_extend_slots slots43.symm.toEmbedding ?_ hmap
  intro i
  refine ⟨LinearEquiv.refl K _,?_⟩
  change (correlatedTemplateAt K 4 h tag true (blocks43.get (slots43.symm i).1).block).map
    (exteriorPower.map 4 (LinearMap.id : Coord K (4+h) →ₗ[K] Coord K (4+h))) = _
  rw [label43,exteriorPower.map_id,Submodule.map_id]

private theorem emptyChild43 (hc : BDD.Computations.ComputeOK) (hs : SeedsOK gr4_43RightSeedIds)
    (hn : finrank K H = 40) :
    MixedOrbitWitness 3 592 150 (min (capacity 4 36) (nominal coneChild43 []))
      (fun _ : Slots43 => (⊥ : Submodule K (⋀[K]^4 H))) := by
  have hcan : CorrelatedAchieves K coneChild43 := gr4_43_right_suffix_of_right_seeds hc hs
  have hr := ((fixedAchieves_iff_ordinary K (s := coneChild43) rfl (by decide +kernel)).mp
    ((correlatedAchieves_iff_fixed K (s := coneChild43) rfl).mp hcan)).2
  obtain ⟨T,C,hT,hC,h⟩ := ordinaryMixedRank_succ_iff.mp hr
  let Z : Submodule K (⋀[K]^4 (Coord K 40)) := ⊥
  have w : MixedOrbitWitness 3 592 150 (min (capacity 4 36) (nominal coneChild43 []))
      (fun _ : Slots43 => Z) := by
    refine ⟨T,C,fun _ => LinearEquiv.refl K _,hT,hC,?_⟩
    have he : orbitSum (fun _ : Slots43 => Z) (fun _ => LinearEquiv.refl K _) = ⊥ :=
      iSup_eq_bot.mpr fun _ => Submodule.map_bot _
    rw [he,sup_bot_eq]
    exact h
  let d : Coord K 40 ≃ₗ[K] H := LinearEquiv.ofFinrankEq _ _ ((finrank_coord K _).trans hn.symm)
  simpa only [Z,Submodule.map_bot] using w.transport d

private theorem cone43Core :
    (⟨592,96,0⟩ : InternalStep).checkCore gr43RightMarkedCone = some
      (coneChild43, ⟨9880,[(54,112),(592,4),(33,38),(1,114)],96,0⟩) := by
  decide +kernel

/-- Checked marked cone on the right of the selected Gr(4,43) route. -/
theorem gr43_right_cone (hc : BDD.Computations.ComputeOK) (hs : SeedsOK gr4_43RightSeedIds) :
    CorrelatedAchieves K gr43RightMarkedCone := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  let H := (Ax 3 → K) × (Fin 34 → K)
  let S := forwardTuple K (s := 3) (by decide)
  have hn : finrank K H = 40 := (S.withComplement 34).ambient
  let M := S.coneSplit (W := Coord K 40) 0 34 37 rfl
  have ho : OrbitRelated (H := H×K) (V := Coord K 41) (p := 4)
      ((M.left.prod M.right).map (join 3))
      (correlatedTemplateAt K 4 37 .cone true (.reverseMulti 3)) := by
    exact M.parentOrbit
  obtain ⟨X,hX⟩ := plane_of_dimension (K := K) (H := H) 4 (by omega)
  obtain ⟨Y,hY⟩ := plane_of_dimension (K := K) (H := H) 3 (by omega)
  obtain ⟨Z,hZ⟩ := plane_of_dimension (K := K) (H := H) 2 (by omega)
  have wr := direct_cubic_right_witness (G := Slots43) (a := 646) (b := 129)
    (α := 592) (β := 96) (r := 9784) (by omega) X Y Z hX hY hZ M.right
    (gr43_cone_split_cubic (hs _ (by decide +kernel)))
  rw [hn] at wr
  have ht : min ((40 : ℕ).choose 3) (9784+96) = min (capacity 3 37) 9880 := by
    rw [Nat.choose_eq_fast_choose, ← replayCapacity_eq]
    decide +kernel
  rw [ht] at wr
  have wc : MixedOrbitWitness 3 592 (646-592+96) (min (capacity 4 (37-1)) (nominal coneChild43 []))
      (fun _ : Slots43 => M.left) := emptyChild43 hc hs hn
  have hv : gr43RightMarkedCone.validBudget coneProjections43 = true := by decide +kernel
  have hl : ((nominal coneChild43 [] : ℕ) : ℤ) = (capacity 4 (37-1) : ℤ)+0 :=
    (budget_facts (s := coneChild43) (ps := []) (by decide +kernel)).2.2
  have hp : ((nominal gr43RightMarkedCone coneProjections43 : ℕ) : ℤ) = (capacity 4 37 : ℤ)+0 :=
    (budget_facts hv).2.2
  have hr := InternalStep.core_right_budget cone43Core
  change (9880 : ℤ) = (replayCapacity 3 37 : ℤ) + (0-0) at hr
  rw [replayCapacity_eq] at hr
  have w := assemble_internal_of_rightWitness (k := 2) (h := 37)
    (a := 646) (b := 129) (α := 592) (β := 96) (by decide) (by decide) (by decide)
    X Y Z hX hY hZ hl hp (by decide) copies43 (fun _ => M.left) (fun _ => M.right) hr wr wc
  exact finish43 hn coneProjections43 rfl hv (by decide +kernel) (by decide) _ ho w rfl

private theorem tangent43Core :
    (⟨646,65,0⟩ : InternalStep).checkCore gr43RightMarkedTangent = some
      (gr43RightMarkedCone, ⟨10660,[(64,115),(646,4),(8,39),(1,333)],65,-6⟩) := by
  decide +kernel

private theorem markedChild43 (hn : finrank K H = 41)
    (L : Submodule K (⋀[K]^4 H))
    (hrel : OrbitRelated L (correlatedTemplateAt K 4 37 .cone true (.reverseMulti 3)))
    (hw : CorrelatedAchieves K gr43RightMarkedCone) :
    MixedOrbitWitness 3 646 129 (min (capacity 4 37) (nominal gr43RightMarkedCone coneProjections43))
      (fun _ : Slots43 => L) := by
  obtain ⟨ps,hp,hv,_,w⟩ := hw
  have hpc : gr43RightMarkedCone.projections = some coneProjections43 := rfl
  obtain rfl : ps = coneProjections43 := Option.some.inj (hp.symm.trans hpc)
  let d : Coord K 41 ≃ₗ[K] H := LinearEquiv.ofFinrankEq _ _ ((finrank_coord K _).trans hn.symm)
  apply mixedWitness_extend_slots slots43.toEmbedding ?_ (w.transport d)
  intro i
  refine hrel.trans ⟨d,?_⟩
  change (correlatedTemplateAt K 4 37 .cone true (.reverseMulti 3)).map
    (exteriorPower.map 4 d.toLinearMap) =
    (correlatedTemplateAt K 4 37 .cone true (blocks43.get i.1).block).map
    (exteriorPower.map 4 d.toLinearMap)
  rw [label43]

/-- Both marked right splits of the Gr(4,43) route, with their actual
ordered tangent and cone models. -/
theorem gr43_right_internal (hc : BDD.Computations.ComputeOK) (hs : SeedsOK gr4_43RightSeedIds) :
    CorrelatedAchieves K root_4_39_786.rightPath.state := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  let H := ((Ax 3 → K)×K) × (Fin 34 → K)
  let S := forwardTuple K (s := 3) (by decide)
  have hn : finrank K H = 41 := ((S.common 1).withComplement 34).ambient
  let M := S.tangentSplit 1 34 38 (by decide) rfl
  have ho : OrbitRelated (H := H×K) (V := Coord K 42) (p := 4)
      ((M.left.prod M.right).map (join 3))
      (correlatedTemplateAt K 4 38 .tangent true (.reverseMulti 3)) :=
    M.parentOrbit
  have hchild : OrbitRelated (H := Coordinates K (Ax 3 → K) 1 × (Fin 34 → K))
      (V := Coord K 41) (p := 4) M.left
      (correlatedTemplateAt K 4 37 .cone true (.reverseMulti 3)) :=
    M.childOrbit rfl
  obtain ⟨X,hX⟩ := plane_of_dimension (K := K) (H := H) 4 (by omega)
  obtain ⟨Y,hY⟩ := plane_of_dimension (K := K) (H := H) 3 (by omega)
  obtain ⟨Z,hZ⟩ := plane_of_dimension (K := K) (H := H) 2 (by omega)
  have wr := direct_cubic_right_witness (G := Slots43) (a := 710) (b := 73)
    (α := 646) (β := 65) (r := 10589) (by omega) X Y Z hX hY hZ M.right
    (gr43_tangent_split_cubic hc)
  rw [hn] at wr
  have ht : min ((41 : ℕ).choose 3) (10589+65) = min (capacity 3 38) 10654 := by
    rw [Nat.choose_eq_fast_choose, ← replayCapacity_eq]
    decide +kernel
  rw [ht] at wr
  have wc := markedChild43 (K := K) (H := ((Ax 3 → K)×K) × (Fin 34 → K)) hn M.left hchild (gr43_right_cone hc hs)
  have hv : gr43RightMarkedTangent.validBudget tangentProjections43 = true := by decide +kernel
  have hl : ((nominal gr43RightMarkedCone coneProjections43 : ℕ) : ℤ) = (capacity 4 (38-1) : ℤ)+0 :=
    (budget_facts (s := gr43RightMarkedCone) (ps := coneProjections43) (by decide +kernel)).2.2
  have hp : ((nominal gr43RightMarkedTangent tangentProjections43 : ℕ) : ℤ) = (capacity 4 38 : ℤ)+(-6) :=
    (budget_facts hv).2.2
  have hr := InternalStep.core_right_budget tangent43Core
  change (10654 : ℤ) = (replayCapacity 3 38 : ℤ) + (-6-0) at hr
  rw [replayCapacity_eq] at hr
  have w := assemble_internal_of_rightWitness (k := 2) (h := 38)
    (a := 710) (b := 73) (α := 646) (β := 65) (by decide) (by decide) (by decide)
    X Y Z hX hY hZ hl hp (by decide) copies43 (fun _ => M.left) (fun _ => M.right) hr wr wc
  exact finish43 hn tangentProjections43 rfl hv (by decide +kernel) (by decide) _ ho w rfl

end
end BDD.GeneralDegree.CubicAlternative
