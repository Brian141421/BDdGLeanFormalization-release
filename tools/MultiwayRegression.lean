import BDdGLeanFormalization.GeneralDegree.Multiway.RootSoundness
import BDdGLeanFormalization.GeneralDegree.Multiway.RootData
import BDdGLeanFormalization.GeneralDegree.Multiway.SemanticPilots
import BDdGLeanFormalization.GeneralDegree.Multiway.GroupedData
import BDdGLeanFormalization.GeneralDegree.Multiway.MarkedGraph
import Mathlib.Tactic

open Module exteriorPower exteriorPower.Hyperplane
open BDD.GeneralDegree BDD.GeneralDegree.Multiway BDD.GeneralDegree.Multiway.Pilots
open BDD.GeneralDegree.SmallBlocks ThreePlane

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

example : InternalStep.checkCore root_4_39_786_left
    { root_4_39_786_left_split with leftOffset := 1 } = none := by decide +kernel

private def changedLabel : MixedState :=
  { root_4_39_786_right with blocks := [⟨.multi 3,1⟩] }

example : root_4_39_786_right_split.checkCore changedLabel ≠
    some (root_4_39_786_right_child,root_4_39_786_right_system) := by decide +kernel

example : root_4_39_786_right_split.check root_4_39_786_right = none :=
  root_4_39_786_right_split_rejected

example : root_4_39_786_right_split.checkCore root_4_39_786_right =
    some (root_4_39_786_right_child,root_4_39_786_right_system) :=
  root_4_39_786_right_core

example : (allGrouped.all fun x => Terminal.check x.1 (.groupedSquare x.2)) = true := by
  decide +kernel
example : Terminal.check grouped36Mixed (.groupedSquare grouped36Allocation) = true := grouped36_checked
example : Terminal.check grouped36Mixed (.groupedSquare [1,2,1,0,0]) = false := grouped36_badAllocation

example {K : Type} [Field K] [CharZero K] (hc : BDD.Computations.ComputeOK) :
    CorrelatedAchieves K path_4_219_114357_left.state :=
  historicalStrict_achieves hc (by simp [historicalStrict,strictPaths])
example {K : Type} [Field K] [CharZero K] (hc : BDD.Computations.ComputeOK) :
    CorrelatedAchieves K path_5_57_22626_left.state :=
  historicalStrict_achieves hc (by simp [historicalStrict,strictPaths])
example {K : Type} [Field K] [CharZero K] (hc : BDD.Computations.ComputeOK) :
    CorrelatedAchieves K synthetic_multi_3_T_false.state :=
  syntheticWithProvedTerminals_achieves hc (by simp [syntheticWithProvedTerminals])
example {K : Type} [Field K] [CharZero K] (hc : BDD.Computations.ComputeOK) :
    CorrelatedAchieves K synthetic_reverseMulti_3_A_false.state :=
  syntheticWithProvedTerminals_achieves hc (by simp [syntheticWithProvedTerminals])
example {K : Type} [Field K] [CharZero K] (hc : BDD.Computations.ComputeOK) :
    CorrelatedAchieves K synthetic_reverseMulti_3_A_true.state :=
  syntheticWithProvedTerminals_achieves hc (by simp [syntheticWithProvedTerminals])

-- The rank 40 here is of the actual reverse enhancement with two extra axes.
-- The comparison to the three explicit families of cubic support remains separate.
example :
    finrank ℚ ((PairFamily.reverse (K := ℚ) (s := 4) (by decide)).enhancement
      (reverseDirections (n := 2) (by decide))) = 40 :=
  (PairFamily.reverse (K := ℚ) (s := 4) (by decide)).enhancement_rank _
    (reverseDirections_injective (by decide))

-- Forward check over characteristic two with actual independent motion axes.
example :
    finrank (ZMod 2) ((PairFamily.forward (K := ZMod 2) (s := 3) (by decide)).enhancement
      (forwardDirections (n := 3) (by decide))) = 33 :=
  (PairFamily.forward (K := ZMod 2) (s := 3) (by decide)).enhancement_rank _
    (forwardDirections_injective (by decide))

private abbrev PrefixSpace := Space ℚ (Fin 2 × Fin 2)
private noncomputable def oldBivector : ⋀[ℚ]^2 PrefixSpace :=
  exteriorPower.map 2
    ((LinearMap.inl ℚ ((Fin 2 × Fin 2) → ℚ) (Triple ℚ)).comp
      (LinearEquiv.piCongrLeft ℚ (fun _ => ℚ) (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm).toLinearMap)
    ((Pi.basisFun ℚ (Fin 4)).exteriorPower 2
      ⟨{0,1},by change ({0,1} : Finset (Fin 4)).card = 2; decide⟩)

private noncomputable def oldPrefix : Submodule ℚ (⋀[ℚ]^2 PrefixSpace) :=
  ℚ ∙ oldBivector

private noncomputable def prefixExtended : Submodule ℚ (⋀[ℚ]^2 PrefixSpace) :=
  oldPrefix ⊔ basePower ⊔
    ⨆ i, powerPiece ((graphMap (repeatArray (multiPairArray (K := ℚ))) i).range) 2

private theorem prefix_rank : finrank ℚ prefixExtended = 16 := by
  have hn : oldBivector ≠ 0 := by
    intro hz
    let f : (Fin 4 → ℚ) →ₗ[ℚ] PrefixSpace :=
      (LinearMap.inl ℚ ((Fin 2 × Fin 2) → ℚ) (Triple ℚ)).comp
        (LinearEquiv.piCongrLeft ℚ (fun _ => ℚ) (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm).toLinearMap
    have hf : Function.Injective f := LinearMap.inl_injective.comp
      (LinearEquiv.piCongrLeft ℚ (fun _ => ℚ) (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm).injective
    change exteriorPower.map 2 f _ = 0 at hz
    rw [← map_zero (exteriorPower.map 2 f)] at hz
    exact Basis.ne_zero _ _ (exteriorPower.map_injective_field hf hz)
  have hp : finrank ℚ oldPrefix = 1 := finrank_span_singleton hn
  have hs : oldPrefix ≤ oldPower := by
    apply Submodule.span_le.mpr
    apply Set.singleton_subset_iff.mpr
    unfold oldBivector oldPower
    rw [exteriorPower.map_comp]
    exact LinearMap.mem_range_self _ _
  rw [prefixExtended, graph_prefix_rank _ (repeatArray_kernel multiPair_kernel) _ hs, hp]
  decide

private theorem prefixAmbient_dim : finrank ℚ PrefixSpace = 7 := by
  simp [PrefixSpace,Space,Triple,Module.finrank_prod]

example : ∃ W : Fin 2 → Submodule ℚ PrefixSpace, (∀ i, finrank ℚ (W i) = 2) ∧
    finrank ℚ ↥(prefixExtended ⊔ ⨆ i, powerPiece (W i) 2) = 18 := by
  obtain ⟨W,hW,hr⟩ := radial_padding (by rw [prefixAmbient_dim]; decide)
    prefixExtended 2
  rw [prefix_rank,exteriorPower.finrank_eq,prefixAmbient_dim] at hr
  exact ⟨W,hW,hr⟩

example : ∃ W : Fin 7 → Submodule ℚ PrefixSpace, (∀ i, finrank ℚ (W i) = 2) ∧
    finrank ℚ ↥(prefixExtended ⊔ ⨆ i, powerPiece (W i) 2) = 21 := by
  obtain ⟨W,hW,hr⟩ := radial_padding (by rw [prefixAmbient_dim]; decide)
    prefixExtended 7
  rw [prefix_rank,exteriorPower.finrank_eq,prefixAmbient_dim] at hr
  exact ⟨W,hW,hr⟩

open BDD.GeneralDegree.FixedRectangular BDD.GeneralDegree.UnitTransfer ExteriorSquare

-- The actual tuples for the two orientations of the supplied local roots.
example (vol : (⋀[ℚ]^(finrank ℚ (Coord ℚ 42)) (Coord ℚ 42)) ≃ₗ[ℚ] ℚ)
    (hd : (36+2)+(3+1) = finrank ℚ (Coord ℚ 42)) :
    ∃ B : RootBlock ℚ (Coord ℚ 42) 36 3,
      OrbitRelated (PureCone.leftTrace B.piece)
        (correlatedTemplateAt ℚ 39 3 .enhanced false (.reverseMulti 3)) ∧
      OrbitRelated ((PureCone.rightTrace B.piece).map (complementDuality vol hd).toLinearMap)
        (correlatedTemplateAt ℚ 4 38 .tangent true (.reverseMulti 3)) :=
  multi_root_model ℚ (label := .reverseMulti 3) rfl (by decide) (by decide)
    (by decide) trivial vol hd

example (vol : (⋀[ℚ]^(finrank ℚ (Coord ℚ 43)) (Coord ℚ 43)) ≃ₗ[ℚ] ℚ)
    (hd : (1+2)+(39+1) = finrank ℚ (Coord ℚ 43)) :
    ∃ B : RootBlock ℚ (Coord ℚ 43) 1 5,
      OrbitRelated (PureCone.leftTrace B.piece)
        (correlatedTemplateAt ℚ 4 39 .enhanced false (.multi 5)) ∧
      OrbitRelated ((PureCone.rightTrace B.piece).map (complementDuality vol hd).toLinearMap)
        (correlatedTemplateAt ℚ 40 3 .tangent true (.multi 5)) :=
  multi_root_model ℚ (label := .multi 5) rfl (by decide) (by decide)
    (by decide) (fun _ => by decide) vol hd
