module

public import BDdGLeanFormalization.GeneralDegree.SmallBlocks.QuarticRootSlots
public import BDdGLeanFormalization.GeneralDegree.Classification
import BDdGLeanFormalization.GeneralDegree.UniformRootCounts
import Mathlib.Tactic

/-! # Soundness of the original normalized FIVE/TWO root checker -/

open Module exteriorPower exteriorPower.Hyperplane ExteriorSquare BDD.GeneralDegree.ExteriorOrbit
namespace BDD.GeneralDegree

open SmallBlocks UnitTransfer

@[expose] public section

set_option maxHeartbeats 2500000 in
theorem RootStep.sound_small_quartic {K : Type*} [Field K] [CharZero K]
    {d r u v : ℕ} {step : RootStep} {left right : MixedState}
    (hd : 8 ≤ d) (hs : step.swap = false) (hb : step.blocks = SmallBlocks.blocks u v)
    (checked : step.check ⟨4,d,r⟩ = some (left,right))
    (hl : SmallAchieves K left) (hr : SmallAchieves K right) : AchievesRoot K ⟨4,d,r⟩ := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  let a := step.inside
  let b := step.outside-(3*u+4*v)
  have F := rootFacts hs hb checked
  have bl : left.blocks = SmallBlocks.blocks u v := by rw [F.left_eq]; exact hb
  have br : right.blocks = SmallBlocks.blocks u v := by rw [F.right_eq]; exact hb
  let psL := projectionList u v (fun j => enhancedProjection j (d-1))
  let psR := projectionList u v (fun j => tangentProjection j d)
  have hpL : left.projections = some psL := by
    apply projections_eq bl
    rw [F.left_eq]
    exact fun j => localProjection_enhanced j (show 6 ≤ d-1 by omega)
  have hpR : right.projections = some psR := by
    apply projections_eq br
    rw [F.right_eq]
    exact fun j => localProjection_dual_tangent j hd
  have vl : left.validBudget psL = true := by
    obtain ⟨ps,hps,hv⟩ := F.leftValid
    rwa [Option.some.inj (hps.symm.trans hpL)] at hv
  have vr : right.validBudget psR = true := by
    obtain ⟨ps,hps,hv⟩ := F.rightValid
    rwa [Option.some.inj (hps.symm.trans hpR)] at hv
  let L := capacity 4 (d-1)
  let R := capacity d 3
  let pl := nominal left psL
  let pr := nominal right psR
  have eL : (pl : ℤ) = L+step.leftOffset := calc
    _ = capacity left.degree left.height+left.offset := (budget_facts vl).2.2
    _ = _ := by rw [F.left_eq]
  have eR : (pr : ℤ) = R+step.rightOffset := calc
    _ = capacity right.degree right.height+right.offset := (budget_facts vr).2.2
    _ = _ := by rw [F.right_eq]
  have eN : L+R = capacity 4 d := by
    change capacity 4 (d-1)+capacity d 3 = capacity 4 d
    rw [UniformRoot.capacity_swap d 3]
    exact UniformMixed.capacity_split (by decide) (by omega)
  have ce := F.compatible
  have he : pl+pr = r*tangentSize 4 d := by have := ce.1; omega
  have hcompat : Compatible ((pl : ℤ)+pr-L-R) ((pl : ℤ)-L) ((pr : ℤ)-R) := by
    have h₁ : (pl : ℤ)-L = step.leftOffset := by omega
    have h₂ : (pr : ℤ)-R = step.rightOffset := by omega
    have h₃ : (pl : ℤ)+pr-L-R = ((r*tangentSize 4 d : ℕ) : ℤ)-capacity 4 d := by omega
    rwa [h₁,h₂,h₃]
  let H := Coord K (d+3)
  have hn : finrank K H = d+3 := finrank_coord K _
  let vol : (⋀[K]^(finrank K H) H) ≃ₗ[K] K :=
    LinearEquiv.ofFinrankEq _ _ (by rw [exteriorPower.finrank_eq,Nat.choose_self,Module.finrank_self])
  have hv : 3+(d-1+1) = finrank K H := by omega
  let D := complementDuality vol hv
  choose B hBleft hBright using quartic_root_model K hd vol hv
  let G := Fin u ⊕ Fin v
  let I := QuarticSlots a b G
  let blocksAt (i : G) := B (slotKind i)
  obtain ⟨X,hX⟩ := plane_of_dimension (K := K) (H := H) 4 (by omega)
  obtain ⟨Y,hY⟩ := plane_of_dimension (K := K) (H := H) 3 (by omega)
  let Q : I → Submodule K ((⋀[K]^4 H) × (⋀[K]^3 H)) :=
    quarticSlots (fun _ => (wedgePiece X 3).prod (powerPiece X 3))
      (fun _ => (wedgePiece Y 3).prod (wedgePiece Y 2)) (fun i => (blocksAt i).piece)
  have hleft : ∃ g : I → H ≃ₗ[K] H,
      min L pl ≤ finrank K ↥(orbitSum (fun i => PureCone.leftTrace (Q i)) g) := by
    have w := small_witness_of_achieves bl hpL hl
    have w' : MixedOrbitWitness 3 a b (min L pl)
        (fun i : G => enhancedTemplate K (d-1) (by omega) (slotKind i)) := by
      rw [F.left_eq] at w
      let s₀ : MixedState := ⟨4,d-1,a,b,step.blocks,.enhanced,false,step.leftOffset⟩
      have hn' : nominal s₀ psL = pl := congrArg (fun s => nominal s psL) F.left_eq.symm
      change MixedOrbitWitness 3 a b (min L (nominal s₀ psL))
        (fun i : G => SmallBlocks.templateAt K 4 (d-1) .enhanced false (slotKind i)) at w
      rw [hn'] at w
      simpa only [templateAt_quartic_enhanced K (show 6 ≤ d-1 by omega)] using w
    let f : Coord K (4+(d-1)) ≃ₗ[K] H :=
      LinearEquiv.ofFinrankEq _ _ ((finrank_coord K _).trans (by omega))
    have h' := quartic_left_witness X Y hX hY _
      (w'.transport_retemplate f (fun i => hBleft (slotKind i)))
    have eq0 : (fun i => PureCone.leftTrace (Q i)) = quarticSlots (fun _ => wedgePiece X 3)
        (fun _ => wedgePiece Y 3) (fun i => PureCone.leftTrace (blocksAt i).piece) := by
      funext i
      rcases i with i|i|i
      · exact Submodule.prod_comap_inl _ _
      · exact Submodule.prod_comap_inl _ _
      · rfl
    rwa [eq0]
  have hright : ∃ g : I → H ≃ₗ[K] H,
      min R pr ≤ finrank K ↥(orbitSum (fun i => PureCone.rightTrace (Q i)) g) := by
    have w := small_witness_of_achieves br hpR hr
    have w' : MixedOrbitWitness (d-1) b a (min R pr)
        (fun i : G => dualTangentTemplate K d (slotKind i)) := by
      rw [F.right_eq] at w
      let s₀ : MixedState := ⟨d,3,b,a,step.blocks,.tangent,true,step.rightOffset⟩
      have hn' : nominal s₀ psR = pr := congrArg (fun s => nominal s psR) F.right_eq.symm
      change MixedOrbitWitness (d-1) b a (min R (nominal s₀ psR))
        (fun i : G => SmallBlocks.templateAt K d 3 .tangent true (slotKind i)) at w
      rw [hn'] at w
      simpa only [templateAt_dual_tangent K hd] using w
    let f : Coord K (d+3) ≃ₗ[K] Dual K H :=
      LinearEquiv.ofFinrankEq _ _ (by rw [finrank_coord,Subspace.dual_finrank_eq,hn])
    have ww := w'.transport_retemplate f (fun i => hBright (slotKind i))
    have eq0 : (fun i => PureCone.rightTrace (Q i)) = quarticSlots (fun _ => powerPiece X 3)
        (fun _ => wedgePiece Y 2) (fun i => ⨆ j, wedgePiece ((blocksAt i).basePlanes j) 2) := by
      funext i
      rcases i with i|i|i
      · exact Submodule.prod_map_snd _ _
      · exact Submodule.prod_map_snd _ _
      · exact (blocksAt i).right_eq
    have eq1 : (fun i => (PureCone.rightTrace (blocksAt i).piece).map D.toLinearMap) =
        (fun i => (⨆ j, wedgePiece ((blocksAt i).basePlanes j) 2).map D.toLinearMap) :=
      funext fun i => congrArg (Submodule.map D.toLinearMap) (blocksAt i).right_eq
    rw [eq1] at ww
    rw [eq0]
    exact quartic_right_witness vol hv X Y hX hY (fun i => (blocksAt i).basePlanes)
      (fun i => (blocksAt i).base_dim) ww
  obtain ⟨g,hg⟩ := glue_actual_slots Q hleft hright hcompat
  rw [he,eN] at hg
  have W := reconstruct_quartic_root X Y hX hY blocksAt g hg
  have hsum : ∑ i : G, (slotKind i).planes = 3*u+4*v := by
    change ∑ i : Fin u ⊕ Fin v, (slotKind i).planes = _
    simp [Fintype.sum_sum_type,slotKind,Kind.planes,Kind.block,LocalBlock.shape,Nat.mul_comm]
  rw [hsum] at W
  have hcount : a+b+(3*u+4*v) = r := by
    dsimp [a,b]
    have := F.total
    have := F.available
    omega
  rw [hcount] at W
  let f : (H×K) ≃ₗ[K] Coord K (4+d) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_prod,Module.finrank_self,hn,finrank_coord]; omega)
  exact rank_le_generic_of_tangents (OrdinaryMixedRank.map (k := 3) f W)

end
end BDD.GeneralDegree
