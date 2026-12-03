module

public import BDdGLeanFormalization.GeneralDegree.Multiway.CommonFiltration
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.ReverseSeed
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.Gr43MarkedReplay
public import BDdGLeanFormalization.GeneralDegree.Multiway.RootSoundness
import Mathlib.Tactic

open Module exteriorPower exteriorPower.Hyperplane ExteriorSquare Set Set.powersetCard

namespace BDD.GeneralDegree.CubicAlternative

open Multiway PacketData UnitTransfer FixedRectangular SmallBlocks ExteriorOrbit

@[expose] public section

universe u

set_option maxRecDepth 65536
set_option maxHeartbeats 3500000

noncomputable def seed52Eight (K : Type u) [Field K] :
    Submodule K (Fin (seedAt 52).n → K) :=
  coordinateSpan (Pi.basisFun K _) {i | i.val < 8}

theorem seed52Eight_finrank (K : Type u) [Field K] :
    finrank K (seed52Eight K) = 8 := by
  let S := (Finset.univ : Finset (Fin (seedAt 52).n)).filter (fun i => i.val < 8)
  have he : {i : Fin (seedAt 52).n | i.val < 8} = (S : Set _) := by
    ext i
    simp [S]
  rw [seed52Eight,he,finrank_coordinateSpan_finset]
  decide +kernel

private theorem seed52_extra_axis_lt :
    ∀ (i : Fin (seedAt 52).extras.size) (j : Fin 3),
      (rowCoords (checkedExtraRow (seedAt 52) i (seedAt_extras 52)) j).val < 8 := by
  decide +kernel

/-- Seed 52 certifies the full exterior cube of its eight-axis support. -/
theorem seed52Extra_eq_eight_cube (K : Type u) [Field K] :
    seedExtraSpace K 52 = powerPiece (seed52Eight K) 3 := by
  apply Submodule.eq_of_le_of_finrank_le
  · rw [seed52Eight,powerPiece_coordinateSpan]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply basis_mem_coordinateSpan
    intro x hx
    obtain ⟨j,hj⟩ := (mem_range_ofFinEmbEquiv_symm_iff_mem _ _).mpr hx
    change x.val < 8
    rw [← hj]
    change ((ofFinEmbEquiv.symm (rowSupport _)) j).val < 8
    rw [rowSupport_coords]
    exact seed52_extra_axis_lt i j
  · rw [finrank_powerPiece,seed52Eight_finrank,seed52Extra_rank]
    decide +kernel

abbrev Reverse43Ambient (K : Type u) [Field K] := Coordinates K (Ax 3 → K) 33 × (Fin 2 → K)

theorem reverse43_dim (K : Type u) [Field K] [CharZero K] : finrank K (Reverse43Ambient K) = 41 :=
  (((reverseTuple K (s := 3) (by decide)).common 33).withComplement 2).ambient

/-- The actual high-degree reverse enhancement fits inside the dual cube
certified by seed 52. Full nominal independence then passes to its
24-dimensional subspace. -/
theorem gr43_reverse_split_cubic {K : Type u} [Field K] [CharZero K]
    (hs : SeedRankOK (52 : Fin 54))
    (vol : (⋀[K]^(finrank K (Reverse43Ambient K)) (Reverse43Ambient K)) ≃ₗ[K] K)
    (hd : 38+3 = finrank K (Reverse43Ambient K)) :
    CubicMixedRank
      ((((PairFamily.reverse (K := K) (s := 3) (by decide)).common 33).enhancement
        (reverseDirections (n := 2) (by decide))).map
        (complementDuality vol hd).toLinearMap) 72 1 535 10483 := by
  let H := Reverse43Ambient K
  let P := PairFamily.reverse (K := K) (s := 3) (by decide)
  let v : Fin 3 → Fin 2 → K := reverseDirections (by decide)
  let A := (commonFactor K (Ax 3 → K) 33).map (LinearMap.inl K _ (Fin 2 → K))
  let Q := ((P.common 33).enhancement v).map (complementDuality vol hd).toLinearMap
  have hn := reverse43_dim K
  have hdual : finrank K (Dual K H) = 41 := (Subspace.dual_finrank_eq).trans hn
  have hA : finrank K A = 33 :=
    (Submodule.equivMapOfInjective _ LinearMap.inl_injective _).finrank_eq.symm.trans
      (commonFactor_finrank 33)
  have hAnn : finrank K A.dualAnnihilator = 8 := by
    have hh := Subspace.finrank_add_finrank_dualAnnihilator_eq A
    rw [hA,hn] at hh
    omega
  have hc : finrank K (Fin (seedAt 52).n → K) = 41 :=
    (finrank_coord _ _).trans (by decide +kernel)
  let d : (Fin (seedAt 52).n → K) ≃ₗ[K] Dual K H :=
    LinearEquiv.ofFinrankEq _ _ (hc.trans hdual.symm)
  obtain ⟨g,hg⟩ := exists_equiv_map_plane (seed52Eight K |>.map d.toLinearMap) A.dualAnnihilator
    ((d.finrank_map_eq _).trans ((seed52Eight_finrank K).trans hAnn.symm))
  let e := d.trans g
  have he : (seed52Eight K).map e.toLinearMap = A.dualAnnihilator := by
    rw [show e.toLinearMap = g.toLinearMap.comp d.toLinearMap from rfl,Submodule.map_comp]
    exact hg
  have hpre : CubicMixedRank (seedExtraSpace K 52) 72 1 535 10515 :=
    seed_cubic_of_rank (K := K) 52 (by decide +kernel) hs
  have hm := hpre.map_equiv e
  rw [seed52Extra_eq_eight_cube,powerPiece_map_linear,he] at hm
  have hQ : Q ≤ powerPiece A.dualAnnihilator 3 :=
    P.enhancement_dual_le_annihilator v 33 vol hd
  have hdimQ : finrank K Q = 24 := by
    change finrank K (((P.common 33).enhancement v).map (complementDuality vol hd).toLinearMap) = _
    rw [LinearEquiv.finrank_map_eq,(P.common 33).enhancement_rank v
      (reverseDirections_injective (by decide))]
    decide +kernel
  have hbefore : CubicMixedRank (powerPiece A.dualAnnihilator 3) 72 1 535
      (finrank K (powerPiece A.dualAnnihilator 3) +
        ordinaryCubicNominal (finrank K (Dual K H)) 72 1 535) := by
    rw [finrank_powerPiece,hAnn,hdual]
    exact hm
  have hsmall : 6 ≤ finrank K (Dual K H) := hdual.symm ▸ (by decide : 6 ≤ 41)
  have hout := cubic_background_shrink hsmall hQ hbefore
  rw [hdimQ,hdual] at hout
  exact hout

private def reverse43State : MixedState := ⟨39,3,73,710,[⟨.reverseMulti 3,1⟩],.enhanced,false,-2⟩
private def reverse43Child : MixedState := ⟨39,2,1,247,[],.cone,false,0⟩
private def reverse43Step : InternalStep := ⟨1,175,0⟩
private def reverse43Right : RightSystem := ⟨10660,[(72,115),(1,39),(535,4),(1,24)],175,-2⟩

private theorem reverse43Core :
    reverse43Step.checkCore reverse43State = some (reverse43Child, reverse43Right) := by
  decide +kernel

/-- Replay the actual reverse marked left branch with its original signed
right budget and the proved ordinary square child. -/
theorem gr43_left_internal {K : Type u} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) (hs : SeedRankOK (52 : Fin 54)) :
    CorrelatedAchieves K root_4_39_786.leftPath.state := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  let H := Reverse43Ambient K
  have hn := reverse43_dim K
  let P := PairFamily.reverse (K := K) (s := 3) (by decide)
  let v : Fin 3 → Fin 2 → K := reverseDirections (by decide)
  let M := P.enhancedSplit (W := Coord K 41) 33 3 (by decide) v
    (reverseDirections_injective (by decide))
  let vol : (⋀[K]^(finrank K H) H) ≃ₗ[K] K :=
    LinearEquiv.ofFinrankEq _ _ (by rw [exteriorPower.finrank_eq,Nat.choose_self,Module.finrank_self])
  let hdim : 38+3 = finrank K H := hn.symm
  have hpre : CubicMixedRank (M.right.map (complementDuality vol hdim).toLinearMap) 72 1 535 10483 :=
    gr43_reverse_split_cubic hs vol hdim
  let blocks : List BlockMultiplicity := [⟨.reverseMulti 3,1⟩]
  let ps : List (BlockMultiplicity × Projection) := [⟨⟨.reverseMulti 3,1⟩,⟨24,0,24,false⟩⟩]
  have vl : reverse43Child.validBudget [] = true := by decide +kernel
  have lc : (nominal reverse43Child [] : ℤ) = (capacity 39 2 : ℤ)+0 := (budget_facts vl).2.2
  have vp : reverse43State.validBudget ps = true := by decide +kernel
  have lp : (nominal reverse43State ps : ℤ) = (capacity 39 3 : ℤ)+(-2) := (budget_facts vp).2.2
  have pr := InternalStep.core_right_budget reverse43Core
  change (reverse43Right.nominal : ℤ) = (replayCapacity 38 3 : ℤ)+(-2-0) at pr
  rw [replayCapacity_eq] at pr
  let mc : Fin 1 → ℕ := fun _ => 1
  let G := Σ i, Fin (mc i)
  have : Nonempty G := ⟨⟨0,0⟩⟩
  let bslots : BlockSlots blocks ≃ G := Equiv.sigmaCongrRight fun i =>
    finCongr (show (blocks.get i).count = mc i by fin_cases i; rfl)
  let d : Coord K 41 ≃ₗ[K] H :=
    LinearEquiv.ofFinrankEq _ _ ((finrank_coord K _).trans hn.symm)
  have hlo : OrdinaryAchieves K reverse43Child :=
    (fixedAchieves_iff_ordinary K rfl vl).mp
      ((correlatedAchieves_iff_fixed K rfl).mp (gr4_43_left_terminal (K := K) hc))
  have hm : OrdinaryMixedRank K (Coord K 41) 39 1 247
      (min (capacity 39 2) (nominal reverse43Child [])) := hlo.2
  obtain ⟨T,C,hT,hC,hr⟩ := ordinaryMixedRank_succ_iff.mp hm
  let Z₀ : Submodule K (⋀[K]^39 (Coord K 41)) := ⊥
  have wc : MixedOrbitWitness 38 1 247 (min (capacity 39 2) (nominal reverse43Child []))
      (fun _ : G => Z₀) := by
    refine ⟨T,C,fun _ => LinearEquiv.refl K _,hT,hC,?_⟩
    have hz : orbitSum (fun _ : G => Z₀) (fun _ => LinearEquiv.refl K _) = ⊥ :=
      iSup_eq_bot.mpr fun _ => Submodule.map_bot _
    rw [hz,sup_bot_eq]
    exact hr
  have wleft : MixedOrbitWitness 38 1 247 (min (capacity 39 2) (nominal reverse43Child []))
      (fun _ : G => M.left) := by
    rw [show M.left = ⊥ from rfl]
    simpa only [Z₀,Submodule.map_bot] using wc.transport d
  obtain ⟨X,hX⟩ := plane_of_dimension (K := K) (H := H) 39 (by omega)
  obtain ⟨Y,hY⟩ := plane_of_dimension (K := K) (H := H) 38 (by omega)
  obtain ⟨Z,hZ⟩ := plane_of_dimension (K := K) (H := H) 37 (by omega)
  have hright := dual_cubic_right_witness (G := G) (a := 73) (b := 710) (α := 1) (β := 175)
    (r := 10483) hn X Y Z hX hY hZ M.right vol hdim hpre
  rw [hn] at hright
  have ht : min ((41 : ℕ).choose 3) (10483+175) = min (capacity 38 3) reverse43Right.nominal := by
    rw [Nat.choose_eq_fast_choose,← replayCapacity_eq]
    decide +kernel
  rw [ht] at hright
  have w := assemble_internal_of_rightWitness (k := 37) (h := 3)
    (a := 73) (b := 710) (α := 1) (β := 175)
    (by decide) (by decide) (by decide) X Y Z hX hY hZ lc lp (by decide)
    mc (fun _ => M.left) (fun _ => M.right) pr hright wleft
  let dP : (H×K) ≃ₗ[K] Coord K 42 :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_prod,Module.finrank_self,hn,finrank_coord])
  let Q := correlatedTemplateAt K 39 3 .enhanced false (.reverseMulti 3)
  have hQ : OrbitRelated (H := H×K) (V := Coord K 42) (p := 39)
      ((M.left.prod M.right).map (join 38)) Q := M.parentOrbit
  have w' : MixedOrbitWitness 38 73 710 (min (capacity 39 3) (nominal reverse43State ps))
      (fun _ : G => Q) := w.transport_retemplate dP (fun _ : G => hQ.symm)
  change CorrelatedAchieves K reverse43State
  refine ⟨ps,rfl,vp,(by decide +kernel),?_⟩
  apply mixedWitness_extend_slots bslots.symm.toEmbedding ?_ w'
  intro i
  have he : (blocks.get (bslots.symm i).1).block = LocalBlock.reverseMulti 3 := by
    generalize (bslots.symm i).1 = j
    fin_cases j
    rfl
  refine ⟨LinearEquiv.refl K _,?_⟩
  change (correlatedTemplateAt K 39 3 .enhanced false (blocks.get (bslots.symm i).1).block).map
    (exteriorPower.map 39 (LinearMap.id : Coord K 42 →ₗ[K] Coord K 42)) = Q
  rw [he,exteriorPower.map_id,Submodule.map_id]

/-- The selected historical critical Gr(4,43) root. -/
theorem gr43_786 {K : Type u} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) (hs : SeedsOK gr4_43SeedIds) :
    AchievesRoot K ⟨4,39,786⟩ := by
  have hrs : SeedsOK gr4_43RightSeedIds := fun i hi => hs i (List.mem_filter.mp hi).1
  let r := root_4_39_786
  exact RootStep.sound_correlated (step := r.step) (left := r.leftPath.state)
    (right := r.rightPath.state) (by decide +kernel)
    (gr43_left_internal hc (hs 52 (by decide +kernel))) (gr43_right_internal hc hrs)

theorem gr43_786_rank {K : Type u} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) (hs : SeedsOK gr4_43SeedIds) :
    fullGenericRank K 3 43 786 = 123402 := by
  apply le_antisymm
  · have hh := rank_profile_upper (K := K) (p := 3) (n := 43) (by decide) 786
    exact hh.trans (min_le_left _ _)
  · have hh := gr43_786 (K := K) hc hs
    change min (capacity 4 39) (786 * tangentSize 4 39) ≤ _ at hh
    rw [← replayCapacity_eq] at hh
    exact hh

end
end BDD.GeneralDegree.CubicAlternative
