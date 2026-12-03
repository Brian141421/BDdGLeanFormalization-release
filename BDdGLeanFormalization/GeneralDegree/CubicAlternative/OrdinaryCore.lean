module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.MarkedRight
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.GroupedReplay
import Mathlib.Tactic

open Module exteriorPower exteriorPower.Hyperplane ExteriorSquare

namespace BDD.GeneralDegree.CubicAlternative

open Multiway UnitTransfer FixedRectangular SmallBlocks ExteriorOrbit

@[expose] public section

/-- The block-free signed core can use a cubic rank witness on its actual
right slots, in direct degree four or in complementary height three. -/
theorem ordinary_core_of_cubic {K : Type*} [Field K] [CharZero K]
    {s child : MixedState} {step : InternalStep} {right : RightSystem}
    (hb : s.blocks = []) (checked : step.checkCore s = some (child,right))
    (scope : s.degree = 4 ∨ s.height = 3)
    {r : ℕ} (target : r+step.insideCones = right.nominal)
    (cubic : let n := s.degree+s.height-1
      let a := s.tangents-step.insideTangents
      let c := s.cones-step.insideCones
      let b := step.insideTangents
      if s.degree = 4 then CubicMixedRank (⊥ : Submodule K (⋀[K]^3 (Coord K n))) a c b r
      else CubicMixedRank (⊥ : Submodule K (⋀[K]^3 (Coord K n))) a b c r)
    (left : CorrelatedAchieves K child) : CorrelatedAchieves K s := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hrbudget := InternalStep.core_right_budget checked
  obtain ⟨ps,cs,hps,hcs,vp,vc,hh,ha,hb',hcompat,hchild,hright,_⟩ :=
    InternalStep.core_facts checked
  have eps : ps = [] := by simpa [MixedState.projections,hb] using hps.symm
  subst ps
  subst child
  have hbudget : (right.nominal : ℤ) = (replayCapacity (s.degree-1) s.height : ℤ)+
      (s.offset-step.leftOffset) := by
    rw [hrbudget]
    rw [hright]
  subst right
  have ecs : cs = [] := by simpa [MixedState.projections] using hcs.symm
  subst cs
  have hq := (budget_facts vp).1
  obtain ⟨k,hk⟩ : ∃ k, s.degree = k+2 := ⟨s.degree-2, by omega⟩
  let h := s.height
  let H := Coord K (s.degree+s.height-1)
  have hn : finrank K H = k+1+h := by rw [finrank_coord,hk]; dsimp [h]; omega
  let cl : MixedState := ⟨s.degree,s.height-1,step.insideTangents,
    s.tangents-step.insideTangents+step.insideCones,[],.cone,s.dual,step.leftOffset⟩
  have lo : OrdinaryAchieves K cl := by
    apply (fixedAchieves_iff_ordinary K (rfl : cl.blocks = []) vc).mp
    exact (correlatedAchieves_iff_fixed K (rfl : cl.blocks.all (fun b => b.block.fixed) = true)).mp left
  let m : Fin 0 → ℕ := Fin.elim0
  let G := Σ i, Fin (m i)
  have : IsEmpty G := ⟨fun i => i.1.elim0⟩
  let L : Fin 0 → Submodule K (⋀[K]^(k+2) H) := Fin.elim0
  let R : Fin 0 → Submodule K (⋀[K]^(k+1) H) := Fin.elim0
  have pl : (nominal cl [] : ℤ) = (capacity (k+2) (h-1) : ℤ)+step.leftOffset := by
    have he := (budget_facts vc).2.2
    change (nominal cl [] : ℤ) = (capacity s.degree (h-1) : ℤ)+step.leftOffset at he
    rwa [hk] at he
  have pn : (nominal s [] : ℤ) = (capacity (k+2) h : ℤ)+s.offset := by
    rw [← hk]
    exact (budget_facts vp).2.2
  have hc : s.degree+(s.height-1) = s.degree+s.height-1 := by omega
  have lm : OrdinaryMixedRank K H (k+2) step.insideTangents
      (s.tangents-step.insideTangents+step.insideCones)
      (min (capacity (k+2) (h-1)) (nominal cl [])) := by
    have w := lo.2
    change OrdinaryMixedRank K (Coord K (s.degree+(s.height-1))) s.degree _ _
      (min (capacity s.degree (h-1)) (nominal cl [])) at w
    change OrdinaryMixedRank K H (k+2) _ _ _
    rw [hc] at w
    change OrdinaryMixedRank K H s.degree step.insideTangents
      (s.tangents-step.insideTangents+step.insideCones)
      (min (capacity s.degree (h-1)) (nominal cl [])) at w
    exact (congrArg (fun q => OrdinaryMixedRank K H q step.insideTangents
      (s.tangents-step.insideTangents+step.insideCones)
      (min (capacity q (h-1)) (nominal cl []))) hk).mp w
  have wl : MixedOrbitWitness (k+1) step.insideTangents
      (s.tangents-step.insideTangents+step.insideCones)
      (min (capacity (k+2) (h-1)) (nominal cl [])) (fun i : G => L i.1) := by
    obtain ⟨T,C,hT,hC,hw⟩ := ordinaryMixedRank_succ_iff.mp lm
    refine ⟨T,C,fun i => isEmptyElim i,hT,hC,?_⟩
    have hz : orbitSum (fun i : G => L i.1) (fun i => isEmptyElim i) = ⊥ := iSup_of_empty _
    rw [hz,sup_bot_eq]
    exact hw
  obtain ⟨X,hX⟩ := plane_of_dimension (K := K) (H := H) (k+2) (by omega)
  obtain ⟨Y,hY⟩ := plane_of_dimension (K := K) (H := H) (k+1) (by omega)
  obtain ⟨Z,hZ⟩ := plane_of_dimension (K := K) (H := H) k (by omega)
  have wr : ∃ g : SplitSlots s.tangents s.cones step.insideTangents step.insideCones G → H ≃ₗ[K] H,
      min (capacity (k+1) h) (r+step.insideCones) ≤ finrank K ↥(orbitSum
        (splitSlots (fun _ => powerPiece X (k+1)) (fun _ => wedgePiece Y k)
          (fun _ => powerPiece Y (k+1)) (fun _ => wedgePiece Z k) (fun i => R i.1)) g) := by
    by_cases hd : s.degree = 4
    · obtain rfl : k = 2 := by omega
      simp only [hd,ite_true] at cubic
      have cp : CubicMixedRank (⨆ i : G, R i.1) (s.tangents-step.insideTangents)
          (s.cones-step.insideCones) step.insideTangents r := by
        rw [iSup_of_empty]
        exact cubic
      have hcap : capacity 3 h = (finrank K H).choose 3 := by rw [hn]; rfl
      rw [hcap]
      exact direct_cubic_right_family (by omega) X Y Z hX hY hZ (fun i : G => R i.1) cp
    · have hh3 : h = 3 := scope.resolve_left hd
      have he : finrank K H = k+4 := by omega
      have hd' : k+1+3 = finrank K H := by omega
      let vol : (⋀[K]^(finrank K H) H) ≃ₗ[K] K :=
        LinearEquiv.ofFinrankEq _ _ (by rw [exteriorPower.finrank_eq,Nat.choose_self,finrank_self])
      let e : H ≃ₗ[K] Dual K H := LinearEquiv.ofFinrankEq _ _ (Subspace.dual_finrank_eq).symm
      simp only [hd,ite_false] at cubic
      have cp := cubic.map_equiv e
      rw [Submodule.map_bot] at cp
      have cp' : CubicMixedRank ((⨆ i : G, R i.1).map (complementDuality vol hd').toLinearMap)
          (s.tangents-step.insideTangents) step.insideTangents (s.cones-step.insideCones) r := by
        rw [iSup_of_empty,Submodule.map_bot]
        exact cp
      have hcap : capacity (k+1) h = (finrank K H).choose 3 := by
        rw [hh3,hn,hh3,capacity]
        exact Nat.choose_symm_add
      rw [hcap]
      exact dual_cubic_right_family he X Y Z hX hY hZ (fun i : G => R i.1) vol hd' cp'
  have pr : ((r+step.insideCones : ℕ) : ℤ) = (capacity (k+1) h : ℤ)+(s.offset-step.leftOffset) := by
    rw [target]
    rw [← show s.degree-1 = k+1 by omega, ← replayCapacity_eq]
    exact hbudget
  have w := assemble_internal_of_rightWitness (k := k) (h := h)
    hh ha hb' X Y Z hX hY hZ pl pn hcompat m L R pr wr wl
  have he : finrank K (H × K) = finrank K (Coord K (s.degree+s.height)) := by
    rw [Module.finrank_prod,hn,finrank_coord,hk,Module.finrank_self]
    dsimp only [h]
    omega
  let e : (H × K) ≃ₗ[K] Coord K (s.degree+s.height) := LinearEquiv.ofFinrankEq _ _ he
  obtain ⟨T,C,g,hT,hC,hw⟩ := w.transport e
  have hz (Q : G → Submodule K (⋀[K]^(k+2) (Coord K (s.degree+s.height)))) :
      orbitSum Q g = ⊥ := iSup_of_empty _
  rw [hz _,sup_bot_eq] at hw
  apply (correlatedAchieves_iff_fixed K (by simp [hb])).mpr
  apply (fixedAchieves_iff_ordinary K hb vp).mpr
  refine ⟨hb,?_⟩
  have out : OrdinaryMixedRank K (Coord K (s.degree+s.height)) (k+2)
      s.tangents s.cones (min (capacity (k+2) h) (nominal s [])) :=
    ordinaryMixedRank_succ_iff.mpr ⟨T,C,hT,hC,hw⟩
  exact (congrArg (fun q => OrdinaryMixedRank K (Coord K (s.degree+s.height)) q
    s.tangents s.cones (min (capacity q h) (nominal s []))) hk).mpr out

end
end BDD.GeneralDegree.CubicAlternative
