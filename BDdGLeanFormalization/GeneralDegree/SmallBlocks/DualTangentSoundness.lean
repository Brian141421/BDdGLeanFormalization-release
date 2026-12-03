module

public import BDdGLeanFormalization.GeneralDegree.SmallBlocks.EnhancedSoundness
import Mathlib.Tactic

set_option maxHeartbeats 1800000

/-! # Checked dual tangent removal at height three -/

open Module exteriorPower exteriorPower.Hyperplane ExteriorSquare
namespace BDD.GeneralDegree.SmallBlocks

open UnitTransfer

@[expose] public section

universe w
variable {K H : Type w} [Field K] [AddCommGroup H] [Module K H] [FiniteDimensional K H]

private theorem dual_tangent_raw {k m c l : ℕ} {U : Type w} [AddCommGroup U] [Module K U]
    (S : Configuration K H m c l) (hc : c = k+1)
    (W : Fin (m+1) → Submodule K U) (f : U →ₗ[K] H) (hf : Function.Injective f)
    (hW : ∀ i, S.planes i = (W i).map f)
    (gL : U →ₗ[K] Coord K (k+2+2)) (hgL : Function.Injective gL)
    (gP : U →ₗ[K] Coord K (k+2+3)) (hgP : Function.Injective gP) :
    ∃ (L : Submodule K (⋀[K]^(k+2) (Coord K (k+2+2))))
      (R : Submodule K (⋀[K]^(k+1) (Coord K (k+2+2)))),
      finrank K R + l = (m+1)*(3*(k+1)+1) ∧
      OrbitRelated (p := k+2) L (placePiece (n := k+2+2) (⨆ i, wedgePiece ((W i).map gL).dualAnnihilator (k+1))
        ((Subspace.dual_finrank_eq (K := K) (V := Coord K (k+2+2))).trans (finrank_coord K _))) ∧
      OrbitRelated (p := k+2) (joinedProduct (p := k+1) L R)
        (placePiece (n := k+2+3) (⨆ i, wedgePiece ((W i).map gP).dualAnnihilator (k+1))
          ((Subspace.dual_finrank_eq (K := K) (V := Coord K (k+2+3))).trans (finrank_coord K _))) := by
  subst c
  have hLdim : finrank K H = k+2+2 := S.ambient.trans (by omega)
  have hPdim : finrank K (H×K) = k+2+3 := by
    rw [Module.finrank_prod, Module.finrank_self, hLdim]
  let eL := LinearEquiv.ofFinrankEq H (Coord K (k+2+2)) (hLdim.trans (finrank_coord _ _).symm)
  let eP := LinearEquiv.ofFinrankEq (H×K) (Coord K (k+2+3)) (hPdim.trans (finrank_coord _ _).symm)
  let e := LinearEquiv.ofFinrankEq (Dual K H) (Coord K (k+2+2))
    (Subspace.dual_finrank_eq.trans (hLdim.trans (finrank_coord _ _).symm))
  let L := moved S.dualCone e
  let R := moved (S.dualTangent k) e
  have hleft : OrbitRelated S.dualCone (⨆ i, wedgePiece ((W i).map gL).dualAnnihilator (k+1)) := by
    simpa only [Configuration.dualCone,hW] using embedded_dual_wedge_orbits eL f gL hf hgL W (k+1)
  have hA : ∀ i, S.addComplement.planes i = (W i).map ((LinearMap.inl K H K).comp f) := by
    intro i
    change (S.planes i).map _ = _
    rw [hW, Submodule.map_comp]
  have hpar : OrbitRelated (S.addComplement.dualTangent (k+1))
      (⨆ i, wedgePiece ((W i).map gP).dualAnnihilator (k+1)) := by
    simpa only [Configuration.dualTangent,hA] using
      embedded_dual_wedge_orbits eP ((LinearMap.inl K H K).comp f) gP
        (LinearMap.inl_injective.comp hf) hgP W (k+1)
  have hJ : OrbitRelated (p := k+2) (joinedProduct (p := k+1) S.dualCone (S.dualTangent k))
      ((L.prod R).map (join (k+1))) :=
    ⟨e.prodCongr (LinearEquiv.refl K K), join_product_transport e (k+1) _ _⟩
  have hD : OrbitRelated (p := k+2) (joinedProduct (p := k+1) S.dualCone (S.dualTangent k))
      (S.addComplement.dualTangent (k+1)) :=
    ⟨dualExtend (LinearEquiv.refl K (Dual K H)), S.dualTangent_append_eq k⟩
  have hL : OrbitRelated (p := k+2) S.dualCone L := ⟨e,rfl⟩
  exact ⟨L,R, (moved_finrank (S.dualTangent k) e).symm ▸ S.dualTangent_rank k rfl,
    hL.symm.trans (hleft.trans (placePiece_related _ _)),
    hJ.symm.trans (hD.trans (hpar.trans (placePiece_related _ _)))⟩

set_option backward.isDefEq.respectTransparency false in
theorem dual_tangent_model (K : Type*) [Field K] {k : ℕ} (hk : 8 ≤ k+2) (j : Kind) :
    ∃ (L : Submodule K (⋀[K]^(k+2) (Coord K (k+2+2))))
      (R : Submodule K (⋀[K]^(k+1) (Coord K (k+2+2)))),
      finrank K R = (tangentProjection j (k+2)).right ∧
      OrbitRelated (p := k+2) L (dualConeTemplate K (k+2) j) ∧
      OrbitRelated (p := k+2) (joinedProduct (p := k+1) L R) (dualTangentTemplate K (k+2) j) := by
  cases j
  · obtain ⟨L,R,hr,hl,hp⟩ := dual_tangent_raw (k := k) (Five.extended K (k+2-5))
      (by omega) (fivePlane K) (seedIncl _) (seedIncl_injective _)
      (fun i => (extend_planes_map (Five.configuration K) _ i).trans
        (congrArg (fun V => V.map (seedIncl (k+2-5))) (fiveConfiguration_planes K i)))
      (includeCoordinates K 7 _) (includeCoordinates_injective K (by omega))
      (includeCoordinates K 7 _) (includeCoordinates_injective K (by omega))
    refine ⟨L,R,?_,?_,?_⟩
    · change finrank K R = 3*((k+2-1)*3+1)-5
      omega
    · unfold dualConeTemplate fiveDualCone
      exact hl
    · unfold dualTangentTemplate
      exact hp
  · obtain ⟨L,R,hr,hl,hp⟩ := dual_tangent_raw (k := k) (Two.extended K (k+2-7))
      (by omega) (twoPlane K) (seedIncl _) (seedIncl_injective _)
      (fun i => (extend_planes_map (Two.configuration K) _ i).trans
        (congrArg (fun V => V.map (seedIncl (k+2-7))) (twoConfiguration_planes K i)))
      (includeCoordinates K 9 _) (includeCoordinates_injective K (by omega))
      (includeCoordinates K 9 _) (includeCoordinates_injective K (by omega))
    refine ⟨L,R,?_,?_,?_⟩
    · change finrank K R = 4*((k+2-1)*3+1)-2
      omega
    · unfold dualConeTemplate twoDualCone
      exact hl
    · unfold dualTangentTemplate
      exact hp

theorem templateAt_dual_tangent (K : Type*) [Field K] {q : ℕ} (hq : 8 ≤ q) (j : Kind) :
    templateAt K q 3 .tangent true j = dualTangentTemplate K q j := by
  simp [templateAt, hq]

theorem templateAt_dual_cone (K : Type*) [Field K] {q : ℕ} (hq : 8 ≤ q) (j : Kind) :
    templateAt K q 2 .cone true j = dualConeTemplate K q j := by
  simp [templateAt, hq]

end
end BDD.GeneralDegree.SmallBlocks

namespace BDD.GeneralDegree

open SmallBlocks UnitTransfer

@[expose] public section

set_option maxHeartbeats 1600000 in
theorem InternalStep.sound_small_quartic_dual_tangent {K : Type*} [Field K] [CharZero K]
    {s child : MixedState} {step : InternalStep} {right : RightSystem} {u v : ℕ}
    (hq : 8 ≤ s.degree) (hh : s.height = 3) (ht : s.tag = .tangent) (hd : s.dual = true)
    (hb : s.blocks = blocks u v) (checked : step.check s = some (child,right))
    (hw : SmallAchieves K child) : SmallAchieves K s := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  obtain ⟨q,h,a,b,groups,tag,dual,e⟩ := s
  obtain ⟨α,β,el⟩ := step
  change 8 ≤ q at hq
  change h = 3 at hh
  change tag = .tangent at ht
  change dual = true at hd
  change groups = blocks u v at hb
  subst h tag dual groups
  obtain ⟨k,rfl⟩ : ∃ k, q=k+2 := ⟨q-2, by omega⟩
  let P j := tangentProjection j (k+2)
  have F := internalFacts (u := u) (v := v) (P := P) (continues := true) rfl (fun j => localProjection_dual_tangent j hq)
    (fun _ => rfl) checked
  have hb' : child.blocks = blocks u v := by rw [F.child_eq]; rfl
  have hpc : child.projections = some (projectionList u v (fun j => coneProjection j 2)) := by
    apply projections_eq hb'
    rw [F.child_eq]
    exact fun j => localProjection_dual_cone j hq
  have hv : child.validBudget (projectionList u v (fun j => coneProjection j 2)) = true := by
    obtain ⟨ps,hps,hv⟩ := F.childValid
    rwa [Option.some.inj (hps.symm.trans hpc)] at hv
  have w := small_witness_of_achieves hb' hpc hw
  rw [F.child_eq] at w
  simp only [routedChild, templateAt_dual_cone K hq] at w
  choose L R hR hL hQ using dual_tangent_model K hq
  let H := Coord K (k+2+2)
  have hn : finrank K H = k+1+3 := (finrank_coord K _).trans (by omega)
  let f : (H×K) ≃ₗ[K] Coord K (k+2+3) := LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_prod, Module.finrank_self, hn, finrank_coord])
  have w' : MixedOrbitWitness (k+1) α (a-α+β)
      (min (capacity (k+2) 2) (nominal (routedChild
        ⟨k+2,3,a,b,blocks u v,.tangent,true,e⟩ ⟨α,β,el⟩ true)
          (projectionList u v (fun j => coneProjection j 2))))
      (fun i : Fin u ⊕ Fin v => L (slotKind i)) :=
    MixedOrbitWitness.retemplate (K := K) (H := H) (p := k+1) w (fun i => hL (slotKind i))
  have assembled := assemble_internal (k := k) F hv hn L R hR (by rw [F.child_eq]; exact w')
  refine ⟨u,v,projectionList u v P,rfl,projections_eq rfl (fun j => localProjection_dual_tangent j hq),
    F.parentValid,.inr (.inr (.inr (.inl ⟨hq,rfl,rfl,rfl⟩))),?_⟩
  change MixedOrbitWitness (k+1) a b _
    (fun i : Fin u ⊕ Fin v => templateAt K (k+2) 3 .tangent true (slotKind i))
  simpa only [templateAt_dual_tangent K hq] using
    assembled.transport_retemplate f (fun i => (hQ (slotKind i)).symm)

end
end BDD.GeneralDegree
