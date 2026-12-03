module

public import BDdGLeanFormalization.GeneralDegree.SmallBlocks.InternalAssembly
import Mathlib.Tactic

set_option maxHeartbeats 1800000

/-! # Checked enhanced quartic splits -/

open Module exteriorPower exteriorPower.Hyperplane ExteriorSquare
namespace BDD.GeneralDegree.SmallBlocks

open UnitTransfer

@[expose] public section

universe w
variable {K H : Type w} [Field K] [AddCommGroup H] [Module K H] [FiniteDimensional K H]

omit [FiniteDimensional K H] in
noncomputable abbrev joinedProduct {p : ℕ} (L : Submodule K (⋀[K]^(p+1) H))
    (R : Submodule K (⋀[K]^p H)) : Submodule K (⋀[K]^(p+1) (H×K)) :=
  (L.prod R).map (join (H := H) p)

theorem placePiece_related {p n : ℕ} (Q : Submodule K (⋀[K]^p H)) (hd : finrank K H = n) :
    OrbitRelated Q (placePiece Q hd) :=
  ⟨LinearEquiv.ofFinrankEq H (Coord K n) (hd.trans (finrank_coord K n).symm), rfl⟩

private theorem enhanced_raw_model {c l m n h : ℕ} {U : Type w} [AddCommGroup U] [Module K U]
    (S : Configuration K H m c l) (e : H ≃ₗ[K] Coord K n)
    (W : Fin (m+1) → Submodule K U) (f : U →ₗ[K] H) (g : U →ₗ[K] Coord K n)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hW : ∀ i, S.planes i = (W i).map f) (hc : finrank K (H×K) = 4+h) :
    ∃ (L : Submodule K (⋀[K]^4 (Coord K n))) (R : Submodule K (⋀[K]^3 (Coord K n))),
      finrank K R = m+1+l ∧
      OrbitRelated L (⨆ i, wedgePiece ((W i).map g) 3) ∧
      OrbitRelated (p := 4) (joinedProduct (p := 3) L R) (placePiece S.enhanced hc) := by
  let L := ⨆ i, wedgePiece (S.planes i) 3
  have hL : OrbitRelated L (⨆ i, wedgePiece ((W i).map g) 3) := by
    simpa only [L,hW] using embedded_wedge_orbits e f g hf hg W 3
  have hP : OrbitRelated (p := 4) S.enhanced (joinedProduct (p := 3) (moved L e) (moved S.radialExtra e)) :=
    ⟨e.prodCongr (LinearEquiv.refl K K), join_product_transport e 3 L S.radialExtra⟩
  exact ⟨moved L e, moved S.radialExtra e, (moved_finrank _ _).trans S.radial_relation,
    (OrbitRelated.symm ⟨e,rfl⟩).trans hL, hP.symm.trans (placePiece_related _ hc)⟩

theorem enhanced_model (K : Type*) [Field K] {h : ℕ} (hh : 6 ≤ h) (j : Kind) :
    ∃ (L : Submodule K (⋀[K]^4 (Coord K (4+(h-1)))))
      (R : Submodule K (⋀[K]^3 (Coord K (4+(h-1))))),
      finrank K R = (enhancedProjection j h).right ∧
      OrbitRelated L (coneTemplate K (h-1) j) ∧
      OrbitRelated (p := 4) (joinedProduct (p := 3) L R) (enhancedTemplate K h hh j) := by
  cases j
  · let S := Five.extended K (h-4)
    have hd : finrank K (UnitTransfer.Coordinates K (Fin 7 → K) (h-4)) = 4+(h-1) :=
      S.ambient.trans (by omega)
    let e := LinearEquiv.ofFinrankEq _ (Coord K (4+(h-1))) (hd.trans (finrank_coord _ _).symm)
    have hc : finrank K (UnitTransfer.Coordinates K (Fin 7 → K) (h-4) × K) = 4+h := by
      rw [Module.finrank_prod, Module.finrank_self, hd]
      omega
    exact enhanced_raw_model S e (fivePlane K) (seedIncl _) (includeCoordinates K _ _)
      (seedIncl_injective _) (includeCoordinates_injective K (by omega))
      (fun i => (extend_planes_map (Five.configuration K) _ i).trans
        (congrArg (fun U => U.map (seedIncl (h-4))) (fiveConfiguration_planes K i))) hc
  · let S := Two.extended K (h-6)
    have hd : finrank K (UnitTransfer.Coordinates K (Fin 9 → K) (h-6)) = 4+(h-1) :=
      S.ambient.trans (by omega)
    let e := LinearEquiv.ofFinrankEq _ (Coord K (4+(h-1))) (hd.trans (finrank_coord _ _).symm)
    have hc : finrank K (UnitTransfer.Coordinates K (Fin 9 → K) (h-6) × K) = 4+h := by
      rw [Module.finrank_prod, Module.finrank_self, hd]
      omega
    exact enhanced_raw_model S e (twoPlane K) (seedIncl _) (includeCoordinates K _ _)
      (seedIncl_injective _) (includeCoordinates_injective K (by omega))
      (fun i => (extend_planes_map (Two.configuration K) _ i).trans
        (congrArg (fun U => U.map (seedIncl (h-6))) (twoConfiguration_planes K i))) hc

theorem templateAt_quartic_enhanced (K : Type*) [Field K] {h : ℕ} (hh : 6 ≤ h) (j : Kind) :
    templateAt K 4 h .enhanced false j = enhancedTemplate K h hh j := by
  simp [templateAt, hh]

theorem templateAt_quartic_cone (K : Type*) [Field K] {h : ℕ} (hh : 5 ≤ h) (j : Kind) :
    templateAt K 4 h .cone false j = coneTemplate K h j := by
  simp [templateAt, hh]

end
end BDD.GeneralDegree.SmallBlocks

namespace BDD.GeneralDegree

open SmallBlocks UnitTransfer

@[expose] public section

set_option maxHeartbeats 1200000 in
theorem InternalStep.sound_small_quartic_enhanced {K : Type*} [Field K] [CharZero K]
    {s child : MixedState} {step : InternalStep} {right : RightSystem} {u v : ℕ}
    (hq : s.degree = 4) (hh : 6 ≤ s.height) (ht : s.tag = .enhanced) (hd : s.dual = false)
    (hb : s.blocks = blocks u v) (checked : step.check s = some (child,right))
    (hw : SmallAchieves K child) : SmallAchieves K s := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  obtain ⟨q,h,a,b,groups,tag,dual,e⟩ := s
  obtain ⟨α,β,el⟩ := step
  change q = 4 at hq
  change tag = .enhanced at ht
  change dual = false at hd
  change groups = blocks u v at hb
  subst q tag dual groups
  have hs : 6 ≤ h := hh
  let P j := enhancedProjection j h
  let Pc j := coneProjection j (h-1)
  have F := internalFacts (u := u) (v := v) (P := P) (continues := true) rfl (fun j => localProjection_enhanced j hs)
    (fun _ => rfl) checked
  have hb' : child.blocks = blocks u v := by rw [F.child_eq]; rfl
  have hpc : child.projections = some (projectionList u v Pc) := by
    apply projections_eq hb'
    rw [F.child_eq]
    exact fun j => localProjection_cone j (show 5 ≤ h-1 by omega)
  have hv : child.validBudget (projectionList u v Pc) = true := by
    obtain ⟨ps,hps,hv⟩ := F.childValid
    rwa [Option.some.inj (hps.symm.trans hpc)] at hv
  have w := small_witness_of_achieves hb' hpc hw
  rw [F.child_eq] at w
  simp only [routedChild, templateAt_quartic_cone K (show 5 ≤ h-1 by omega)] at w
  choose L R hR hL hQ using enhanced_model K hs
  let H := Coord K (4+(h-1))
  have hn : finrank K H = 3+h := (finrank_coord K _).trans (by omega)
  let f : (H×K) ≃ₗ[K] Coord K (4+h) := LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_prod, Module.finrank_self, hn, finrank_coord]
    omega)
  have w' : MixedOrbitWitness 3 α (a-α+β)
      (min (capacity 4 (h-1)) (nominal (routedChild
        ⟨4,h,a,b,blocks u v,.enhanced,false,e⟩ ⟨α,β,el⟩ true) (projectionList u v Pc)))
      (fun i : Fin u ⊕ Fin v => L (slotKind i)) :=
    MixedOrbitWitness.retemplate (K := K) (H := H) (p := 3) w (fun i => hL (slotKind i))
  have assembled := assemble_internal (k := 2) F hv hn L R hR (by rw [F.child_eq]; exact w')
  refine ⟨u,v,projectionList u v P,rfl,projections_eq rfl (fun j => localProjection_enhanced j hs),
    F.parentValid,.inr (.inl ⟨rfl,hs,rfl,rfl⟩),?_⟩
  change MixedOrbitWitness 3 a b _ (fun i : Fin u ⊕ Fin v => templateAt K 4 h .enhanced false (slotKind i))
  simpa only [templateAt_quartic_enhanced K hs] using
    assembled.transport_retemplate f (fun i => (hQ (slotKind i)).symm)

end
end BDD.GeneralDegree
