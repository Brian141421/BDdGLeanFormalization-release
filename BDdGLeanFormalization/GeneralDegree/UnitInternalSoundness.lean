module

public import BDdGLeanFormalization.GeneralDegree.UnitSlots
public import BDdGLeanFormalization.GeneralDegree.UniformMixedChecks
import Mathlib.Tactic

/-! # Semantic soundness of the internal unit checker -/

open Module exteriorPower exteriorPower.Hyperplane BDD.GeneralDegree.ExteriorOrbit

namespace BDD.GeneralDegree.UnitTransfer

@[expose] public section

universe u
variable {K H : Type u} [Field K] [CharZero K] [AddCommGroup H] [Module K H]
  [FiniteDimensional K H]

set_option maxHeartbeats 1600000 in
omit [CharZero K] in
theorem internal_parent_of_slots {V : Type u} [AddCommGroup V] [Module K V]
    {k a b m α β r : ℕ}
    (L : Submodule K (⋀[K]^(k+2) H)) (R : Submodule K (⋀[K]^(k+1) H)) (X Y Z : Submodule K H)
    (hX : finrank K X = k+2) (hY : finrank K Y = k+1) (hZ : finrank K Z = k)
    (ha : α ≤ a) (hb : β ≤ b)
    (d : (H × K) ≃ₗ[K] V)
    (Q : Submodule K (⋀[K]^(k+2) V))
    (he : OrbitRelated ((L.prod R).map (join (H := H) (k+1))) Q)
    (g : InternalSlots a b m α β → H ≃ₗ[K] H)
    (hr : r ≤ finrank K ↥(⨆ i,
      (((moved (internalSlots (fun _ => wedgePiece X (k+1)) (fun _ => wedgePiece Y (k+1))
          (fun _ => wedgePiece Y (k+1)) (fun _ => ⊥) (fun _ => L) i) (g i)).prod
        (moved (internalSlots (fun _ => powerPiece X (k+1)) (fun _ => wedgePiece Y k)
          (fun _ => powerPiece Y (k+1)) (fun _ => wedgePiece Z k) (fun _ => R) i)
          (g i))).map (join (H := H) (k+1))))) :
    Witness (k+1) a b m r Q := by
  let f (i : InternalSlots a b m α β) := (g i).prodCongr (LinearEquiv.refl K K)
  obtain ⟨u,hu⟩ := he.symm
  let T : Fin α ⊕ Fin (a-α) → Submodule K (H×K)
    | .inl i => (X.map (LinearMap.inl K H K)).map (f (.inl i)).toLinearMap
    | .inr i => (outside Y 0).map (f (.inr (.inl i))).toLinearMap
  let C : Fin β ⊕ Fin (b-β) → Submodule K (H×K)
    | .inl i => (Y.map (LinearMap.inl K H K)).map (f (.inr (.inr (.inl i)))).toLinearMap
    | .inr i => (outside Z 0).map (f (.inr (.inr (.inr (.inl i))))).toLinearMap
  let U (i : Fin m) := (u.trans (f (.inr (.inr (.inr (.inr i)))))).trans d
  have ht : ∀ i, finrank K (T i) = k+2 := by
    rintro (i|i)
    · exact ((f (.inl i)).finrank_map_eq _).trans (OrdinaryBlock.finrank_parentPlane k .insideTangent hX)
    · exact ((f (.inr (.inl i))).finrank_map_eq _).trans (OrdinaryBlock.finrank_parentPlane k .outsideTangent hY)
  have hc : ∀ i, finrank K (C i) = k+1 := by
    rintro (i|i)
    · exact ((f (.inr (.inr (.inl i)))).finrank_map_eq _).trans
        (OrdinaryBlock.finrank_parentPlane k .insideCone hY)
    · exact ((f (.inr (.inr (.inr (.inl i))))).finrank_map_eq _).trans
        (OrdinaryBlock.finrank_parentPlane k .outsideCone hZ)
  apply witness_of_families (fun i => (T i).map d.toLinearMap) (fun i => (C i).map d.toLinearMap) U
  · simp; omega
  · simp; omega
  · exact fun i => (d.finrank_map_eq _).trans (ht i)
  · exact fun i => (d.finrank_map_eq _).trans (hc i)
  · let S := ⨆ i, moved (internalSlots (fun _ => wedgePiece (X.map (LinearMap.inl K H K)) (k+1))
        (fun _ => wedgePiece (outside Y 0) (k+1))
        (fun _ => wedgePiece (Y.map (LinearMap.inl K H K)) (k+1))
        (fun _ => wedgePiece (outside Z 0) (k+1))
        (fun _ => (L.prod R).map (join (k+1))) i) (f i)
    have hs' : S = ⨆ i,
        ((moved (internalSlots (fun _ => wedgePiece X (k+1)) (fun _ => wedgePiece Y (k+1))
          (fun _ => wedgePiece Y (k+1)) (fun _ => ⊥) (fun _ => L) i) (g i)).prod
        (moved (internalSlots (fun _ => powerPiece X (k+1)) (fun _ => wedgePiece Y k)
          (fun _ => powerPiece Y (k+1)) (fun _ => wedgePiece Z k) (fun _ => R) i)
          (g i))).map (join (H := H) (k+1)) := by
      apply iSup_congr
      rintro (i|i|i|i|i)
      · exact (congrArg (fun Q => moved Q (f (.inl i))) (ordinary_inside_template (k+1) X)).trans
          (join_product_transport (g (.inl i)) (k+1) _ _)
      · exact (congrArg (fun Q => moved Q (f (.inr (.inl i)))) (ordinary_outside_template k Y)).trans
          (join_product_transport (g (.inr (.inl i))) (k+1) _ _)
      · exact (congrArg (fun Q => moved Q (f (.inr (.inr (.inl i)))))
          (ordinary_inside_template (k+1) Y)).trans (join_product_transport _ (k+1) _ _)
      · exact (congrArg (fun Q => moved Q (f (.inr (.inr (.inr (.inl i))))))
          (ordinary_outside_cone_template k Z (by omega))).trans (join_product_transport _ (k+1) _ _)
      · exact join_product_transport _ (k+1) L R
    have hs : r ≤ finrank K S := (congrArg (fun A : Submodule K (⋀[K]^(k+2) (H×K)) =>
      r ≤ finrank K A) hs').mpr hr
    have hmap : moved S d = (((⨆ i, wedgePiece ((T i).map d.toLinearMap) (k+1)) ⊔
        ⨆ i, wedgePiece ((C i).map d.toLinearMap) (k+1)) ⊔
        orbitSum (fun _ => Q) U) := by
      have hunit (i : Fin m) : moved (moved ((L.prod R).map (join (k+1)))
          (f (.inr (.inr (.inr (.inr i)))))) d =
          moved Q (U i) := by
        rw [← hu]
        simp only [moved,U,exterior_submodule_map_trans]
      unfold moved at hunit ⊢
      dsimp only [S]
      rw [Submodule.map_iSup]
      simp only [iSup_sum, internalSlots,T,C,orbitSum, RankCertificate.map_wedgePiece_equiv]
      -- Apply the unit comparison before expanding the ordinary pieces.
      rw [← (iSup_congr (α := Submodule K (⋀[K]^(k+2) V)) hunit)]
      ac_rfl
    rwa [← hmap, moved_finrank]


theorem internal_parent {k h a b m α β r : ℕ} {tag : GroupTag}
    (M : UnitSplitModel K H k h tag) (X Y Z : Submodule K H)
    (hX : finrank K X = k+2) (hY : finrank K Y = k+1) (hZ : finrank K Z = k)
    (ha : α ≤ a) (hb : β ≤ b)
    (d : (H × K) ≃ₗ[K] ExteriorSquare.Coord K (k+2+h))
    (g : InternalSlots a b m α β → H ≃ₗ[K] H)
    (hr : r ≤ finrank K ↥(⨆ i,
      (((moved (internalSlots (fun _ => wedgePiece X (k+1)) (fun _ => wedgePiece Y (k+1))
          (fun _ => wedgePiece Y (k+1)) (fun _ => ⊥) (fun _ => M.left) i) (g i)).prod
        (moved (internalSlots (fun _ => powerPiece X (k+1)) (fun _ => wedgePiece Y k)
          (fun _ => powerPiece Y (k+1)) (fun _ => wedgePiece Z k) (fun _ => M.right) i)
          (g i))).map (join (H := H) (k+1))))) :
    Witness (k+1) a b m r (templateAt K (k+2) h tag) :=
  internal_parent_of_slots M.left M.right X Y Z hX hY hZ ha hb d _ M.parent g hr

end
end BDD.GeneralDegree.UnitTransfer

namespace BDD.GeneralDegree

open UnitTransfer
@[expose] public section

set_option maxHeartbeats 1600000 in
private theorem sound_unit_state_of_height {K : Type*} [Field K] [CharZero K]
    {q h a b m α β : ℕ} {tag : GroupTag} {dual : Bool} {e el : ℤ}
    {child : MixedState} {right : RightSystem}
    (hq : 6 ≤ q) (hh : 3 ≤ h) (ht : tag = .cone ∨ 4 ≤ h)
    (checked : (InternalStep.mk α β el).check (unitState q h a b m tag dual e) = some (child,right))
    (witness : UnitAchieves K child) :
    UnitAchieves K (unitState q h a b m tag dual e) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have F := removalFacts_of_height hq hh ht checked
  rw [F.child_eq] at witness
  let PL := unitNominal q (h-1) α (a-α+β) (continuingUnits m tag) .cone
  let PR := right.nominal
  let L := capacity q (h-1)
  let R := capacity (q-1) h
  let P := unitNominal q h a b m tag
  have hp : (P : ℤ) = capacity q h + e := ((unitValid_iff rfl).mp F.parent_valid).2.2
  have hpl : (PL : ℤ) = L+el := F.child_balance
  have hpr : (PR : ℤ) = R+(e-el) := by
    have hg := right.rect_budget F.rect
    change (right.nominal : ℤ) = capacity (q-1) h + (e-el)
    have hamb : right.ambient = capacity (q-1) h := by
      rw [F.right_eq]
      exact replayCapacity_eq _ _
    have ho : right.offset = e-el := by rw [F.right_eq]; rfl
    rwa [hamb,ho] at hg
  have hcap : L+R = capacity q h := UniformMixed.capacity_split (by omega) (by omega)
  have htotal : PL+PR = P := by
    have hc := F.compatible.1
    omega
  have hbgt : Compatible ((PL : ℤ)+PR-L-R) ((PL : ℤ)-L) ((PR : ℤ)-R) := by
    rw [show (PL : ℤ)-L = el by omega, show (PR : ℤ)-R = e-el by omega,
      show (PL : ℤ)+PR-L-R = e by omega]
    exact F.compatible
  obtain ⟨k,rfl⟩ : ∃ k, q = k+2 := ⟨q-2,by omega⟩
  let H := ExteriorSquare.Coord K (k+2+(h-1))
  have hn : finrank K H = k+1+h := (ExteriorSquare.finrank_coord _ _).trans (by omega)
  have hs : Nonempty (UnitSplitModel K H k h tag) := by
    rcases ht with rfl | ht
    · exact unitConeSplitModel k h (by omega) hh hn
    · exact unitSplitModel k h (by omega) ht hn tag
  obtain ⟨M⟩ := hs
  obtain ⟨X,hX⟩ := plane_of_dimension (K := K) (H := H) (k+2) (by omega)
  obtain ⟨Y,hY⟩ := plane_of_dimension (K := K) (H := H) (k+1) (by omega)
  obtain ⟨Z,hZ⟩ := plane_of_dimension (K := K) (H := H) k (by omega)
  have hchild : continuingUnits m tag = 0 ∨ Available (k+2) (h-1) .cone := by
    rcases ht with rfl | ht
    · exact Or.inl rfl
    · exact Or.inr ⟨by omega,by omega⟩
  have hw := (unitMixedRank_iff_witness_of_available (K := K) hchild).mp (unitAchieves_rank witness)
  have hleft : Witness (k+1) α (a-α+β) (continuingUnits m tag) (min L PL) M.left := by
    by_cases hx : tag = .tangent
    · exact hw.transport_related (LinearEquiv.refl K H) (M.leftCone hx).symm
    · exact Witness.replace_empty (ite_eq_right hx) hw
  obtain ⟨gl,hl⟩ := orbitSum_internalLeft M X Y hX hY hleft (b := b)
  obtain ⟨gr,hr⟩ := orbitSum_internalRight (a := a) (b := b) (m := m) (α := α) (β := β)
    hn M X Y Z hX hY hZ (F.right_eq ▸ F.rect)
  obtain ⟨g,hgL,hgR⟩ := ExteriorOrbit.exists_simultaneous (Module.finBasis K H) _ _
    ⟨gl,hl⟩ ⟨gr,hr⟩
  have hR' : min R PR ≤ _ := F.right_eq.symm ▸ hgR
  let d : (H×K) ≃ₗ[K] ExteriorSquare.Coord K (k+2+h) :=
    LinearEquiv.ofFinrankEq (R := K) (H×K) (ExteriorSquare.Coord K (k+2+h)) (by
      rw [Module.finrank_prod, Module.finrank_self, hn, ExteriorSquare.finrank_coord]
      omega)
  have hprojection : localProjection (k+2) h tag dual .unit =
      some (removalProjection (k+2) h tag) := by
    rcases ht with rfl | ht
    · exact localProjection_unit_cone hq hh dual
    · exact localProjection_unit hq ht tag dual
  apply unitAchieves_of_rank (K := K) hprojection F.parent_valid
  have hav : Available (k+2) h tag := by
    cases tag
    · exact ⟨by omega, ht.resolve_left (by decide)⟩
    · exact ⟨by omega, hh⟩
    · exact ⟨by omega, ht.resolve_left (by decide)⟩
  apply (unitMixedRank_iff_witness (K := K) hav).mpr
  apply internal_parent M X Y Z hX hY hZ F.insideTangents_le F.insideCones_le d g
  change min (capacity (k+2) h) P ≤ _
  rw [finrank_join_prod_iSup, ← htotal, ← hcap, ← target_split hbgt]
  exact Nat.add_le_add hgL hR'

theorem sound_unit_state {K : Type*} [Field K] [CharZero K]
    {q h a b m α β : ℕ} {tag : GroupTag} {dual : Bool} {e el : ℤ}
    {child : MixedState} {right : RightSystem}
    (hq : 6 ≤ q) (hh : 4 ≤ h)
    (checked : (InternalStep.mk α β el).check (unitState q h a b m tag dual e) = some (child,right))
    (witness : UnitAchieves K child) :
    UnitAchieves K (unitState q h a b m tag dual e) :=
  sound_unit_state_of_height hq (by omega) (Or.inr hh) checked witness

theorem InternalStep.sound_unit {K : Type*} [Field K] [CharZero K]
    {s child : MixedState} {step : InternalStep} {right : RightSystem}
    (hq : 6 ≤ s.degree) (hh : 4 ≤ s.height) (hu : UnitOnly s)
    (checked : step.check s = some (child,right)) (witness : UnitAchieves K child) :
    UnitAchieves K s := by
  obtain ⟨q,h,a,b,blocks,tag,dual,e⟩ := s
  obtain ⟨α,β,el⟩ := step
  obtain ⟨m,rfl⟩ := hu
  exact sound_unit_state hq hh checked witness

/-- Unenhanced cone removal includes height three and its block-free height-two child. -/
theorem InternalStep.sound_unit_cone {K : Type*} [Field K] [CharZero K]
    {s child : MixedState} {step : InternalStep} {right : RightSystem}
    (hq : 6 ≤ s.degree) (hh : 3 ≤ s.height) (ht : s.tag = .cone) (hu : UnitOnly s)
    (checked : step.check s = some (child,right)) (witness : UnitAchieves K child) :
    UnitAchieves K s := by
  obtain ⟨q,h,a,b,blocks,tag,dual,e⟩ := s
  obtain ⟨α,β,el⟩ := step
  obtain ⟨m,rfl⟩ := hu
  exact sound_unit_state_of_height hq hh (Or.inl ht) checked witness

end
end BDD.GeneralDegree
