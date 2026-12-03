module

public import BDdGLeanFormalization.GeneralDegree.Multiway.RootModels
public import BDdGLeanFormalization.GeneralDegree.FixedRectangular.RootSlots
public import BDdGLeanFormalization.GeneralDegree.FixedRectangular.ReplayFacts
public import BDdGLeanFormalization.GeneralDegree.Classification
import BDdGLeanFormalization.GeneralDegree.UniformRootCounts
import Mathlib.Tactic

/-! Soundness of actual correlated roots in either orientation. -/

open Module exteriorPower exteriorPower.Hyperplane ExteriorSquare BDD.GeneralDegree.ExteriorOrbit

namespace BDD.GeneralDegree

open FixedRectangular SmallBlocks UnitTransfer Multiway

@[expose] public section

private theorem weighted_block_slots (bs : List BlockMultiplicity) :
    (∑ z : BlockSlots bs, (bs.get z.1).block.shape.planes) =
      (bs.map fun x => x.count*x.block.shape.planes).sum := by
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← List.sum_ofFn]
  simp only [Nat.cast_id, List.get_eq_getElem]
  exact congrArg List.sum (List.ofFn_getElem_eq_map bs (fun x => x.count*x.block.shape.planes))

set_option maxHeartbeats 5000000 in
/-- The two checked child witnesses can be realized simultaneously on one
family of ambient automorphisms, one per full correlated block. -/
theorem RootStep.sound_correlated {K : Type*} [Field K] [CharZero K]
    {key : RootKey} {step : RootStep} {left right : MixedState}
    (checked : step.check key = some (left,right))
    (hl : CorrelatedAchieves K left) (hr : CorrelatedAchieves K right) : AchievesRoot K key := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have F := checked |> RootStep.fixed_rect_facts
  let q := step.orientedDegree key
  let h := step.orientedHeight key
  have hk := (key.wellFormed_iff.mp F.wellFormed).1
  have hk' := (key.wellFormed_iff.mp F.wellFormed).2.1
  have hqh : 4 ≤ q ∧ 4 ≤ h := by
    cases hs : step.swap <;> simp [q,h,RootStep.orientedDegree,RootStep.orientedHeight,hs] <;> omega
  obtain ⟨j, eqQ⟩ : ∃ j, q = j+3 := ⟨q-3, by omega⟩
  obtain ⟨p, eqH⟩ : ∃ p, h = p+1 := ⟨h-1, by omega⟩
  let a := step.inside
  let J := (step.blocks.map fun x => x.count*x.block.shape.planes).sum
  let b := step.outside-J
  let sl : MixedState := ⟨j+3,p,a,b,step.blocks,.enhanced,false,step.leftOffset⟩
  let sr : MixedState := ⟨p+1,j+2,b,a,step.blocks,.tangent,true,step.rightOffset⟩
  have esl : left = sl := by
    rw [F.left_eq]
    change (⟨q,h-1,a,b,step.blocks,.enhanced,false,step.leftOffset⟩ : MixedState) = sl
    rw [eqQ,eqH]
    rfl
  have esr : right = sr := by
    rw [F.right_eq]
    change (⟨h,q-1,b,a,step.blocks,.tangent,true,step.rightOffset⟩ : MixedState) = sr
    rw [eqQ,eqH]
    rfl
  rw [esl] at hl
  rw [esr] at hr
  obtain ⟨ps,_,vl,hsl,hl⟩ := hl
  obtain ⟨cs,_,vr,_,hr⟩ := hr
  let L := capacity (j+3) p
  let R := capacity (p+1) (j+2)
  let pl := nominal sl ps
  let pr := nominal sr cs
  have hPL : (pl : ℤ) = L + step.leftOffset := (budget_facts vl).2.2
  have hPR : (pr : ℤ) = R + step.rightOffset := (budget_facts vr).2.2
  have hcap : L+R = key.ambient := by
    have eq : L+R = capacity q (h-1)+capacity h (q-1) := by
      simp only [L, R, eqQ, eqH, Nat.add_sub_cancel, show j+3-1 = j+2 from rfl]
    rw [eq, UniformRoot.capacity_swap h (q-1), UniformMixed.capacity_split (by omega) (by omega)]
    cases hs : step.swap <;> simp [q,h,RootStep.orientedDegree,RootStep.orientedHeight,hs,
      RootKey.ambient, UniformRoot.capacity_swap key.height key.degree]
  have hnom : pl+pr = key.nominal := by have := F.compatible.1; omega
  have hcompat : Compatible ((pl : ℤ)+pr-L-R) ((pl : ℤ)-L) ((pr : ℤ)-R) := by
    rw [show (pl : ℤ)+pr-L-R = (key.nominal : ℤ)-key.ambient by omega,
      show (pl : ℤ)-L = step.leftOffset by omega, show (pr : ℤ)-R = step.rightOffset by omega]
    exact F.compatible
  let H := Coord K ((j+2)+(p+1))
  have hn : finrank K H = (j+2)+(p+1) := finrank_coord K _
  let vol : (⋀[K]^(finrank K H) H) ≃ₗ[K] K :=
    LinearEquiv.ofFinrankEq _ _ (by rw [exteriorPower.finrank_eq,Nat.choose_self,Module.finrank_self])
  let D := complementDuality vol hn.symm
  let G := BlockSlots step.blocks
  let m (i : G) := (step.blocks.get i.1).block.shape.planes
  let label (i : G) := (step.blocks.get i.1).block
  have models (i : G) : ∃ B : RootBlock K H j (m i),
      OrbitRelated (PureCone.leftTrace B.piece)
        (correlatedTemplateAt K (j+3) p .enhanced false (label i)) ∧
      OrbitRelated ((PureCone.rightTrace B.piece).map D.toLinearMap)
        (correlatedTemplateAt K (p+1) (j+2) .tangent true (label i)) := by
    have hm := List.get_mem step.blocks i.1
    have hh := (F.seedSupport _ hm).2
    have hq := (F.seedSupport _ hm).1
    change (label i).shape.degree+1 ≤ q at hq
    change (label i).shape.height+1 ≤ h at hh
    rw [eqQ] at hq
    rw [eqH] at hh
    have hloc := correlated_supported_item hsl (show step.blocks.get i.1 ∈ sl.blocks from hm)
    obtain ⟨hb,hv,_,_,hrm,_⟩ := hloc
    have hrm' : MotionRoom .enhanced p (label i) := hrm
    rcases Bool.or_eq_true_iff.mp hb with hfix|hmulti
    · rw [correlatedTemplateAt_eq_fixed _ _ _ _ _ hfix,
        correlatedTemplateAt_eq_fixed _ _ _ _ _ hfix]
      exact fixed_root_model K hfix hq hh vol hn.symm
    · exact multi_root_model K hmulti hv hq hh hrm' vol hn.symm
  choose B hBleft hBright using models
  obtain ⟨X,hX⟩ := plane_of_dimension (K := K) (H := H) (j+3) (by omega)
  obtain ⟨Y,hY⟩ := plane_of_dimension (K := K) (H := H) (j+2) (by omega)
  let I := QuarticSlots a b G
  let Q : I → Submodule K ((⋀[K]^(j+3) H) × (⋀[K]^(j+2) H)) :=
    quarticSlots (fun _ => (wedgePiece X (j+2)).prod (powerPiece X (j+2)))
      (fun _ => (wedgePiece Y (j+2)).prod (wedgePiece Y (j+1))) (fun i => (B i).piece)
  have hleft : ∃ g : I → H ≃ₗ[K] H,
      min L pl ≤ finrank K ↥(orbitSum (fun i => PureCone.leftTrace (Q i)) g) := by
    have wl : MixedOrbitWitness (j+2) a b (min L pl)
        (fun i : G => correlatedTemplateAt K (j+3) p .enhanced false (label i)) := hl
    let f : Coord K (j+3+p) ≃ₗ[K] H :=
      LinearEquiv.ofFinrankEq _ _ ((finrank_coord K _).trans (by omega))
    have h' := root_left_witness X Y hX hY _ (wl.transport_retemplate f hBleft)
    have ee : (fun i => PureCone.leftTrace (Q i)) = quarticSlots (fun _ => wedgePiece X (j+2))
        (fun _ => wedgePiece Y (j+2)) (fun i => PureCone.leftTrace (B i).piece) := by
      funext i
      rcases i with i|i|i
      · exact Submodule.prod_comap_inl _ _
      · exact Submodule.prod_comap_inl _ _
      · rfl
    rwa [ee]
  have hright : ∃ g : I → H ≃ₗ[K] H,
      min R pr ≤ finrank K ↥(orbitSum (fun i => PureCone.rightTrace (Q i)) g) := by
    have wr : MixedOrbitWitness p b a (min R pr)
        (fun i : G => correlatedTemplateAt K (p+1) (j+2) .tangent true (label i)) := hr
    let f : Coord K (p+1+(j+2)) ≃ₗ[K] Dual K H :=
      LinearEquiv.ofFinrankEq _ _ (by rw [finrank_coord,Subspace.dual_finrank_eq,hn]; omega)
    have ww := wr.transport_retemplate f hBright
    have eq₁ : (fun i : G => (PureCone.rightTrace (B i).piece).map D.toLinearMap) =
        (fun i : G => (⨆ z, wedgePiece ((B i).basePlanes z) (j+1)).map D.toLinearMap) :=
      funext fun i => congrArg (Submodule.map D.toLinearMap) (B i).right_eq
    rw [eq₁] at ww
    have eq₀ : (fun i => PureCone.rightTrace (Q i)) = quarticSlots (fun _ => powerPiece X (j+2))
        (fun _ => wedgePiece Y (j+1)) (fun i => ⨆ z, wedgePiece ((B i).basePlanes z) (j+1)) := by
      funext i
      rcases i with i|i|i
      · exact Submodule.prod_map_snd _ _
      · exact Submodule.prod_map_snd _ _
      · exact (B i).right_eq
    rw [eq₀]
    exact root_right_witness vol hn.symm X Y hX hY (fun i => (B i).basePlanes)
      (fun i => (B i).base_dim) ww
  obtain ⟨g,hg⟩ := glue_actual_slots Q hleft hright hcompat
  rw [hnom,hcap] at hg
  have W := reconstruct_fixed_root X Y hX hY (m := m) B g hg
  have hcount : a+b+(∑ i : G, m i) = key.order := by
    have ha := F.order
    have hj := F.enoughOutside
    change J ≤ step.outside at hj
    change a+(step.outside-J)+(∑ z : BlockSlots step.blocks, (step.blocks.get z.1).block.shape.planes) = _
    rw [weighted_block_slots]
    change a+(step.outside-J)+J = _
    omega
  rw [hcount] at W
  have hn' : q+h = key.degree+key.height := by
    cases hs : step.swap <;> simp [q,h,RootStep.orientedDegree,RootStep.orientedHeight,hs,Nat.add_comm]
  let f : (H×K) ≃ₗ[K] Coord K (key.degree+key.height) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_prod,Module.finrank_self,hn,finrank_coord]; omega)
  have rr := rank_le_generic_of_tangents (OrdinaryMixedRank.map (k := j+2) f W)
  have rq : q-1 = j+2 := by omega
  rw [← rq] at rr
  unfold AchievesRoot
  cases hs : step.swap
  · simpa [q,RootStep.orientedDegree,hs] using rr
  · have he : (key.degree-1)+1+((q-1)+1) = key.degree+key.height := by
      have hh : q = key.height := by simp [q,RootStep.orientedDegree,hs]
      omega
    rw [rank_profile_dual he]
    exact rr

end
end BDD.GeneralDegree
