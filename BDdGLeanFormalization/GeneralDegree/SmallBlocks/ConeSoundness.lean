module

public import BDdGLeanFormalization.GeneralDegree.SmallBlocks.EnhancedSoundness
public import BDdGLeanFormalization.GeneralDegree.SmallBlocks.ConeLimit
public import BDdGLeanFormalization.GeneralDegree.SmallBlocks.AffineWitness
import Mathlib.Tactic

set_option maxHeartbeats 1800000

/-! # Checked quartic cone removal by one common affine deformation -/

open Module exteriorPower exteriorPower.Hyperplane ExteriorSquare Set
namespace BDD.GeneralDegree.SmallBlocks

open UnitTransfer

@[expose] public section

variable (K : Type*) [Field K]

def coneFrame {h : ℕ} (hh : 5 ≤ h) (t : K) :
    (j : Kind) → Fin j.planes → Fin 3 → Coord K (4+(h-1)) × K
  | .five => fun i a => limitPlace K (m := 6) (by omega) (fiveAffine K t i a)
  | .two => fun i a => limitPlace K (m := 8) (by omega) (twoAffine K t i a)

theorem conePlacement_bound {h : ℕ} (hh : 5 ≤ h) (k : Kind) :
    2*k.planes ≤ 4+(h-1) := by
  cases k
  · change 6 ≤ _
    omega
  · change 8 ≤ _
    omega

noncomputable def limitRight {h : ℕ} (hh : 5 ≤ h) (j : Kind) :
    Submodule K (⋀[K]^3 (Coord K (4+(h-1)))) :=
  ⨆ i : Fin j.planes, wedgePiece (limitPlane K (conePlacement_bound hh j) i) 2

theorem limitRight_rank {h : ℕ} (hh : 5 ≤ h) (k : Kind) :
    finrank K (limitRight K hh k) = (coneProjection k h).right := by
  have he : 4+(h-1)-2 = h+1 := by omega
  exact (limit_right_rank K (conePlacement_bound hh k)).trans (congrArg (fun n => k.planes*n) he)

private theorem zeroFrame_index {m : ℕ} (i : Fin m) (j : Fin 2) :
    Fin.ofNat (2*m+1) (2*i.val+j.val+1) = (pairIndex i j).succ := by
  apply Fin.ext
  change (2*i.val+j.val+1) % (2*m+1) = (2*i.val+j.val)+1
  rw [Nat.mod_eq_of_lt]
  have := i.isLt
  have := j.isLt
  omega

private theorem coneFrame_zero_plane {h : ℕ} (hh : 5 ≤ h) (k : Kind) (i : Fin k.planes) :
    Submodule.span K (range (coneFrame K hh 0 k i)) =
      outside (limitPlane K (conePlacement_bound hh k) i) 0 := by
  cases k with
  | five =>
    change Fin 3 at i
    have he : coneFrame K hh 0 .five i = fun j : Fin 3 => limitPlace K (m := 6) (by omega)
        (![axis K 0,axis K (pairIndex i 0).succ,axis K (pairIndex i 1).succ] j) := by
      funext j
      change limitPlace K (by omega) (fiveAffine K 0 i j) = _
      rw [fiveAffine_zero, show Fin.ofNat 7 (2*i.val+1) = (pairIndex i 0).succ from zeroFrame_index i 0,
        show Fin.ofNat 7 (2*i.val+2) = (pairIndex i 1).succ from zeroFrame_index i 1]
    rw [he]
    exact zeroPlane_outside K _ i
  | two =>
    change Fin 4 at i
    have he : coneFrame K hh 0 .two i = fun j : Fin 3 => limitPlace K (m := 8) (by omega)
        (![axis K 0,axis K (pairIndex i 0).succ,axis K (pairIndex i 1).succ] j) := by
      funext j
      change limitPlace K (by omega) (twoAffine K 0 i j) = _
      rw [twoAffine_zero, show Fin.ofNat 9 (2*i.val+1) = (pairIndex i 0).succ from zeroFrame_index i 0,
        show Fin.ofNat 9 (2*i.val+2) = (pairIndex i 1).succ from zeroFrame_index i 1]
    rw [he]
    exact zeroPlane_outside K _ i

theorem coneFrame_zero_product {h : ℕ} (hh : 5 ≤ h) (k : Kind) :
    (⨆ i, wedgePiece (Submodule.span K (range (coneFrame K hh 0 k i))) 3) =
      joinedProduct (p := 3) (⊥ : Submodule K (⋀[K]^4 (Coord K (4+(h-1))))) (limitRight K hh k) := by
  simp_rw [coneFrame_zero_plane K hh k]
  exact zeroWedges_product K (conePlacement_bound hh k)

theorem coneFrame_affine {h : ℕ} (hh : 5 ≤ h) (t : K) (k : Kind) (i : Fin k.planes) (j : Fin 3) :
    coneFrame K hh t k i j = coneFrame K hh 0 k i j +
      t • (coneFrame K hh 1 k i j - coneFrame K hh 0 k i j) := by
  cases k with
  | five =>
    change Fin 3 at i
    change limitPlace K _ (fiveAffine K t i j) = _
    rw [fiveAffine_eq, map_add, map_smul, map_sub]
    rfl
  | two =>
    change Fin 4 at i
    change limitPlace K _ (twoAffine K t i j) = _
    rw [twoAffine_eq, map_add, map_smul, map_sub]
    rfl

theorem coneFrame_orbit {h : ℕ} (hh : 5 ≤ h)
    (e : (Coord K (4+(h-1)) × K) ≃ₗ[K] Coord K (4+h)) (t : K) (ht : t ≠ 0) (k : Kind) :
    OrbitRelated (p := 4) (⨆ i, wedgePiece (Submodule.span K (range (coneFrame K hh t k i))) 3)
      (coneTemplate K h k) := by
  cases k with
  | five =>
    let f := limitPlace K (m := 6) (n := 4+(h-1)) (by omega)
    have he (i : Fin 3) : Submodule.span K (range (coneFrame K hh t .five i)) =
        (fivePlane K i).map (f.comp (fiveEquiv K t ht).toLinearMap) := by
      change Submodule.span K (range (f ∘ fiveAffine K t i)) = _
      rw [range_comp, ← Submodule.map_span, ← fiveAffine_orbit K t ht, Submodule.map_comp]
    change OrbitRelated (p := 4) (⨆ i : Fin 3, wedgePiece (Submodule.span K (range (coneFrame K hh t .five i))) 3) _
    have he' := iSup_congr (fun i : Fin 3 => congrArg (fun P => wedgePiece P 3) (he i))
    rw [he']
    exact embedded_wedge_orbits e (f.comp (fiveEquiv K t ht).toLinearMap)
      (includeCoordinates K 7 (4+h))
      ((limitPlace_injective K (m := 6) (n := 4+(h-1)) (by omega)).comp (fiveEquiv K t ht).injective)
      (includeCoordinates_injective K (by omega)) (fivePlane K) 3
  | two =>
    let f := limitPlace K (m := 8) (n := 4+(h-1)) (by omega)
    have he (i : Fin 4) : Submodule.span K (range (coneFrame K hh t .two i)) =
        (twoPlane K i).map (f.comp (twoEquiv K t ht).toLinearMap) := by
      change Submodule.span K (range (f ∘ twoAffine K t i)) = _
      rw [range_comp, ← Submodule.map_span, ← twoAffine_orbit K t ht, Submodule.map_comp]
    change OrbitRelated (p := 4) (⨆ i : Fin 4, wedgePiece (Submodule.span K (range (coneFrame K hh t .two i))) 3) _
    have he' := iSup_congr (fun i : Fin 4 => congrArg (fun P => wedgePiece P 3) (he i))
    rw [he']
    exact embedded_wedge_orbits e (f.comp (twoEquiv K t ht).toLinearMap)
      (includeCoordinates K 9 (4+h))
      ((limitPlace_injective K (m := 8) (n := 4+(h-1)) (by omega)).comp (twoEquiv K t ht).injective)
      (includeCoordinates_injective K (by omega)) (twoPlane K) 3

end
end BDD.GeneralDegree.SmallBlocks

namespace BDD.GeneralDegree

open SmallBlocks UnitTransfer

@[expose] public section

set_option maxHeartbeats 1600000 in
theorem InternalStep.sound_small_quartic_cone {K : Type*} [Field K] [CharZero K]
    {s child : MixedState} {step : InternalStep} {right : RightSystem} {u v : ℕ}
    (hq : s.degree = 4) (hh : 5 ≤ s.height) (ht : s.tag = .cone) (hd : s.dual = false)
    (hb : s.blocks = blocks u v) (checked : step.check s = some (child,right))
    (hw : SmallAchieves K child) : SmallAchieves K s := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  obtain ⟨q,h,a,b,groups,tag,dual,e⟩ := s
  obtain ⟨α,β,el⟩ := step
  change q = 4 at hq
  change tag = .cone at ht
  change dual = false at hd
  change groups = blocks u v at hb
  subst q tag dual groups
  have hs : 5 ≤ h := hh
  let P j := coneProjection j h
  have F := internalFacts (u := u) (v := v) (P := P) (continues := false) rfl (fun j => localProjection_cone j hs)
    (fun _ => rfl) checked
  have hb' : child.blocks = blocks 0 0 := by rw [F.child_eq]; rfl
  have hpc : child.projections = some [] := by rw [F.child_eq]; rfl
  have hv : child.validBudget [] = true := by
    obtain ⟨ps,hps,hv⟩ := F.childValid
    rwa [Option.some.inj (hps.symm.trans hpc)] at hv
  have w := small_witness_of_achieves hb' hpc hw
  rw [F.child_eq] at w
  have w' := mixedWitness_add_zero_slots (G := Fin u ⊕ Fin v) w
  let H := Coord K (4+(h-1))
  have hn : finrank K H = 3+h := (finrank_coord K _).trans (by omega)
  let d : (H×K) ≃ₗ[K] Coord K (4+h) := LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_prod, Module.finrank_self, hn, finrank_coord]
    omega)
  have assembled := assemble_internal (k := 2) F hv hn (fun _ => ⊥) (limitRight K hs)
    (limitRight_rank K hs) (by rw [F.child_eq]; exact w')
  let m (i : Fin u ⊕ Fin v) := (slotKind i).planes
  let A (i : Fin u ⊕ Fin v) : Fin (m i) → Fin 3 → H×K := coneFrame K hs 0 (slotKind i)
  let B (i : Fin u ⊕ Fin v) (j : Fin (m i)) (l : Fin 3) : H×K := coneFrame K hs 1 (slotKind i) j l - A i j l
  have hA :
      (fun i : Fin u ⊕ Fin v => ⨆ j, wedgePiece (Submodule.span K (range (A i j))) 3) =
      (fun i => joinedProduct (p := 3) (⊥ : Submodule K (⋀[K]^4 H)) (limitRight K hs (slotKind i))) :=
    funext fun i => coneFrame_zero_product K hs (slotKind i)
  have horbit (t : K) (ht : t ≠ 0) (i : Fin u ⊕ Fin v) :
      OrbitRelated (p := 4) (⨆ j, wedgePiece (Submodule.span K (range (fun l => A i j l+t • B i j l))) 3)
        (coneTemplate K h (slotKind i)) := by
    have he : (⨆ j, wedgePiece (Submodule.span K (range (fun l => A i j l+t • B i j l))) 3) =
        ⨆ j, wedgePiece (Submodule.span K (range (coneFrame K hs t (slotKind i) j))) 3 := by
      apply iSup_congr
      intro j
      exact congrArg (fun F : Fin 3 → H×K => wedgePiece (Submodule.span K (range F)) 3)
        (funext fun l => (coneFrame_affine K hs t (slotKind i) j l).symm)
    exact he.symm ▸ coneFrame_orbit K hs d t ht (slotKind i)
  have w'' := lift_affine_mixed_witness m A B _ d horbit (hA.symm ▸ assembled)
  refine ⟨u,v,projectionList u v P,rfl,projections_eq rfl (fun j => localProjection_cone j hs),
    F.parentValid,.inr (.inr (.inl ⟨rfl,hs,rfl,rfl⟩)),?_⟩
  change MixedOrbitWitness 3 a b _ (fun i : Fin u ⊕ Fin v => templateAt K 4 h .cone false (slotKind i))
  simpa only [templateAt_quartic_cone K hs] using w''

end
end BDD.GeneralDegree
