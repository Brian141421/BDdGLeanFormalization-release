module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.Seed53Local
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.Gr43OrdinaryReplay
public import BDdGLeanFormalization.GeneralDegree.Multiway.RootData
public import BDdGLeanFormalization.GeneralDegree.Multiway.RootSoundness
import Mathlib.Tactic

open Module exteriorPower exteriorPower.Hyperplane ExteriorSquare Set Set.powersetCard

namespace BDD.GeneralDegree.CubicAlternative

open Multiway Multiway.Pilots PacketData UnitTransfer FixedRectangular SmallBlocks ExteriorOrbit Reverse

@[expose] public section

universe u

set_option maxRecDepth 65536
set_option maxHeartbeats 3500000

private theorem seed53_split_dim (K : Type u) [Field K] [CharZero K] :
    finrank K (Seed53SplitAmbient K) = 55 :=
  (splitTwo (K := K) (H := Coordinates K (Ax 4 → K) 45)).finrank_eq.symm.trans
    (((reverseTuple K (s := 4) (by decide)).common 45).withComplement 2).ambient

private def gr57LeftTerminal : MixedPath :=
  match PacketData.root_4_53_1855.leftPath with
  | .split _ _ child => child
  | p => p

private theorem gr57_left_terminal {K : Type u} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) : CorrelatedAchieves K gr57LeftTerminal.state :=
  MixedPath.sound_correlated_full_rectangular_closed hc (p := gr57LeftTerminal)
    (by decide +kernel) (by decide +kernel)

/-- Replay the actual reverse marked left branch with its original signed
right budget and the proved ordinary square child. -/
theorem gr57_left_internal {K : Type u} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) (hs : SeedRankOK (53 : Fin 54)) :
    CorrelatedAchieves K PacketData.root_4_53_1855.leftPath.state := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  let H := Seed53SplitAmbient K
  have hn := seed53_split_dim K
  let P := PairFamily.reverse (K := K) (s := 4) (by decide)
  let v : Fin 4 → Fin 2 → K := reverseDirections (by decide)
  let raw := P.enhancedSplit (W := Coord K 55) 45 3 (by decide) v
    (reverseDirections_injective (by decide))
  let M := raw.place (splitTwo (K := K) (H := Coordinates K (Ax 4 → K) 45))
  let vol : (⋀[K]^(finrank K H) H) ≃ₗ[K] K :=
    LinearEquiv.ofFinrankEq _ _ (by rw [exteriorPower.finrank_eq,Nat.choose_self,Module.finrank_self])
  let hdim : 52+3 = finrank K H := hn.symm
  have hpre : CubicMixedRank (M.right.map (complementDuality vol hdim).toLinearMap) 130 0 1356 25874 :=
    seed53_reverse_split_cubic hs vol hdim
  let blocks : List BlockMultiplicity := [⟨.reverseMulti 4,1⟩]
  let ps : List (BlockMultiplicity × Projection) := [⟨⟨.reverseMulti 4,1⟩,⟨40,0,40,false⟩⟩]
  have vl : root_4_53_1855_left_child.validBudget [] = true := by decide +kernel
  have lc : (nominal root_4_53_1855_left_child [] : ℤ) = (capacity 53 2 : ℤ)+0 := (budget_facts vl).2.2
  have vp : root_4_53_1855_left.validBudget ps = true := by decide +kernel
  have lp : (nominal root_4_53_1855_left ps : ℤ) = (capacity 53 3 : ℤ)+4 := (budget_facts vp).2.2
  have pr := InternalStep.core_right_budget root_4_53_1855_left_core
  change (root_4_53_1855_left_system.nominal : ℤ) = (replayCapacity 52 3 : ℤ)+(4-0) at pr
  rw [replayCapacity_eq] at pr
  let mc : Fin 1 → ℕ := fun _ => 1
  let G := Σ i, Fin (mc i)
  have : Nonempty G := ⟨⟨0,0⟩⟩
  let bslots : BlockSlots blocks ≃ G := Equiv.sigmaCongrRight fun i =>
    finCongr (show (blocks.get i).count = mc i by fin_cases i; rfl)
  let d : Coord K 55 ≃ₗ[K] H :=
    LinearEquiv.ofFinrankEq _ _ ((finrank_coord K _).trans hn.symm)
  have hlo : OrdinaryAchieves K root_4_53_1855_left_child :=
    (fixedAchieves_iff_ordinary K rfl vl).mp
      ((correlatedAchieves_iff_fixed K rfl).mp (gr57_left_terminal (K := K) hc))
  have hm : OrdinaryMixedRank K (Coord K 55) 53 0 495
      (min (capacity 53 2) (nominal root_4_53_1855_left_child [])) := hlo.2
  obtain ⟨T,C,hT,hC,hr⟩ := ordinaryMixedRank_succ_iff.mp hm
  let Z₀ : Submodule K (⋀[K]^53 (Coord K 55)) := ⊥
  have wc : MixedOrbitWitness 52 0 495 (min (capacity 53 2) (nominal root_4_53_1855_left_child []))
      (fun _ : G => Z₀) := by
    refine ⟨T,C,fun _ => LinearEquiv.refl K _,hT,hC,?_⟩
    have hz : orbitSum (fun _ : G => Z₀) (fun _ => LinearEquiv.refl K _) = ⊥ :=
      iSup_eq_bot.mpr fun _ => Submodule.map_bot _
    rw [hz,sup_bot_eq]
    exact hr
  have wleft : MixedOrbitWitness 52 0 495 (min (capacity 53 2) (nominal root_4_53_1855_left_child []))
      (fun _ : G => M.left) := by
    rw [show M.left = ⊥ by change (⊥ : Submodule K (⋀[K]^53 _)).map _ = ⊥; exact Submodule.map_bot _]
    simpa only [Z₀,Submodule.map_bot] using wc.transport d
  obtain ⟨X,hX⟩ := plane_of_dimension (K := K) (H := H) 53 (by omega)
  obtain ⟨Y,hY⟩ := plane_of_dimension (K := K) (H := H) 52 (by omega)
  obtain ⟨Z,hZ⟩ := plane_of_dimension (K := K) (H := H) 51 (by omega)
  have hright := dual_cubic_right_witness (G := G) (a := 130) (b := 1721) (α := 0) (β := 365)
    (r := 25874) hn X Y Z hX hY hZ M.right vol hdim hpre
  rw [hn] at hright
  have ht : min ((55 : ℕ).choose 3) (25874+365) = min (capacity 52 3) root_4_53_1855_left_system.nominal := by
    rw [Nat.choose_eq_fast_choose,← replayCapacity_eq]
    decide +kernel
  rw [ht] at hright
  have w := assemble_internal_of_rightWitness (k := 51) (h := 3)
    (a := 130) (b := 1721) (α := 0) (β := 365)
    (by decide) (by decide) (by decide) X Y Z hX hY hZ lc lp (by decide)
    mc (fun _ => M.left) (fun _ => M.right) pr hright wleft
  let dP : (H×K) ≃ₗ[K] Coord K 56 :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_prod,Module.finrank_self,hn,finrank_coord])
  let Q := correlatedTemplateAt K 53 3 .enhanced false (.reverseMulti 4)
  have hQ : OrbitRelated (H := H×K) (V := Coord K 56) (p := 53)
      ((M.left.prod M.right).map (join 52)) Q := M.parentOrbit
  have w' : MixedOrbitWitness 52 130 1721 (min (capacity 53 3) (nominal root_4_53_1855_left ps))
      (fun _ : G => Q) := w.transport_retemplate dP (fun _ : G => hQ.symm)
  change CorrelatedAchieves K root_4_53_1855_left
  refine ⟨ps,rfl,vp,(by decide +kernel),?_⟩
  apply mixedWitness_extend_slots bslots.symm.toEmbedding ?_ w'
  intro i
  have he : (blocks.get (bslots.symm i).1).block = LocalBlock.reverseMulti 4 := by
    generalize (bslots.symm i).1 = j
    fin_cases j
    rfl
  refine ⟨LinearEquiv.refl K _,?_⟩
  change (correlatedTemplateAt K 53 3 .enhanced false (blocks.get (bslots.symm i).1).block).map
    (exteriorPower.map 53 (LinearMap.id : Coord K 56 →ₗ[K] Coord K 56)) = Q
  rw [he,exteriorPower.map_id,Submodule.map_id]

end
end BDD.GeneralDegree.CubicAlternative
