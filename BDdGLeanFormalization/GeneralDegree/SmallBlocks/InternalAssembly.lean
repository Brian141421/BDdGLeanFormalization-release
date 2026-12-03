module

public import BDdGLeanFormalization.GeneralDegree.SmallBlocks.InternalSlots
import Mathlib.Tactic

/-! # Rank assembly for actual joined internal products -/

open Module exteriorPower exteriorPower.Hyperplane
open BDD.GeneralDegree.ExteriorOrbit

namespace BDD.GeneralDegree.SmallBlocks

open UnitTransfer

@[expose] public section

universe w
variable {K H : Type w} [Field K] [AddCommGroup H] [Module K H]

set_option maxHeartbeats 1000000 in
theorem reconstruct_split [FiniteDimensional K H] {G : Type*} {k a b α β target : ℕ}
    (L : G → Submodule K (⋀[K]^(k+2) H)) (R : G → Submodule K (⋀[K]^(k+1) H))
    (X Y Z : Submodule K H) (hX : finrank K X = k+2) (hY : finrank K Y = k+1)
    (hZ : finrank K Z = k) (ha : α ≤ a) (hb : β ≤ b)
    (g : SplitSlots a b α β G → H ≃ₗ[K] H)
    (hr : target ≤ finrank K ↥(orbitSum
      (splitSlots
        (fun _ => wedgePiece (X.map (LinearMap.inl K H K)) (k+1))
        (fun _ => wedgePiece (outside Y 0) (k+1))
        (fun _ => wedgePiece (Y.map (LinearMap.inl K H K)) (k+1))
        (fun _ => wedgePiece (outside Z 0) (k+1))
        (fun i => ((L i).prod (R i)).map (join (k+1))))
      (fun i => (g i).prodCongr (LinearEquiv.refl K K)))) :
    MixedOrbitWitness (k+1) a b target (fun i => ((L i).prod (R i)).map (join (k+1))) := by
  let f (i : SplitSlots a b α β G) := (g i).prodCongr (LinearEquiv.refl K K)
  let T : Fin α ⊕ Fin (a-α) → Submodule K (H×K)
    | .inl i => (X.map (LinearMap.inl K H K)).map (f (.inl i)).toLinearMap
    | .inr i => (outside Y 0).map (f (.inr (.inl i))).toLinearMap
  let C : Fin β ⊕ Fin (b-β) → Submodule K (H×K)
    | .inl i => (Y.map (LinearMap.inl K H K)).map (f (.inr (.inr (.inl i)))).toLinearMap
    | .inr i => (outside Z 0).map (f (.inr (.inr (.inr (.inl i))))).toLinearMap
  refine mixedWitness_of_families T C (fun i => f (.inr (.inr (.inr (.inr i))))) ?_ ?_ ?_ ?_ ?_
  · simp; omega
  · simp; omega
  · rintro (i|i)
    · exact ((f (.inl i)).finrank_map_eq _).trans (OrdinaryBlock.finrank_parentPlane k .insideTangent hX)
    · exact ((f (.inr (.inl i))).finrank_map_eq _).trans (OrdinaryBlock.finrank_parentPlane k .outsideTangent hY)
  · rintro (i|i)
    · exact ((f (.inr (.inr (.inl i)))).finrank_map_eq _).trans
        (OrdinaryBlock.finrank_parentPlane k .insideCone hY)
    · exact ((f (.inr (.inr (.inr (.inl i))))).finrank_map_eq _).trans
        (OrdinaryBlock.finrank_parentPlane k .outsideCone hZ)
  · have he :
        orbitSum
          (splitSlots
            (fun _ => wedgePiece (X.map (LinearMap.inl K H K)) (k+1))
            (fun _ => wedgePiece (outside Y 0) (k+1))
            (fun _ => wedgePiece (Y.map (LinearMap.inl K H K)) (k+1))
            (fun _ => wedgePiece (outside Z 0) (k+1))
            (fun i => ((L i).prod (R i)).map (join (k+1)))) f =
          ((⨆ i, wedgePiece (T i) (k+1)) ⊔ (⨆ i, wedgePiece (C i) (k+1))) ⊔
            orbitSum (fun i => ((L i).prod (R i)).map (join (k+1)))
              (fun i => f (.inr (.inr (.inr (.inr i))))) := by
      rw [orbitSum_splitSlots]
      simp only [iSup_sum, T, C, moved, RankCertificate.map_wedgePiece_equiv, orbitSum]
      ac_rfl
    exact (congrArg (fun U : Submodule K (⋀[K]^(k+2) (H×K)) => target ≤ finrank K U) he).mp hr

set_option maxHeartbeats 1000000 in
theorem assemble_internal [Infinite K] [FiniteDimensional K H]
    {k h a b α β u v : ℕ} {tag : GroupTag} {dual continues : Bool} {e el : ℤ}
    {child : MixedState} {right : RightSystem} {P : Kind → Projection} {ps : List (BlockMultiplicity × Projection)}
    (F : InternalFacts ⟨k+2,h,a,b,blocks u v,tag,dual,e⟩ ⟨α,β,el⟩ u v P continues child right)
    (hp : child.validBudget ps = true) (hn : finrank K H = k+1+h)
    (L : Kind → Submodule K (⋀[K]^(k+2) H)) (R : Kind → Submodule K (⋀[K]^(k+1) H))
    (hR : ∀ j, finrank K (R j) = (P j).right)
    (hw : MixedOrbitWitness (k+1) α (a-α+β)
      (min (capacity (k+2) (h-1)) (nominal child ps)) (fun i : Fin u ⊕ Fin v => L (slotKind i))) :
    MixedOrbitWitness (k+1) a b
      (min (capacity (k+2) h) (nominal ⟨k+2,h,a,b,blocks u v,tag,dual,e⟩ (projectionList u v P)))
      (fun i : Fin u ⊕ Fin v => ((L (slotKind i)).prod (R (slotKind i))).map (join (k+1))) := by
  let pl := nominal child ps
  let pr := (routedRight ⟨k+2,h,a,b,blocks u v,tag,dual,e⟩ ⟨α,β,el⟩ u v P).nominal
  let p := nominal ⟨k+2,h,a,b,blocks u v,tag,dual,e⟩ (projectionList u v P)
  let l := capacity (k+2) (h-1)
  let r := capacity (k+1) h
  have hpl : (pl : ℤ) = l+el := calc
    _ = capacity child.degree child.height+child.offset := (budget_facts hp).2.2
    _ = _ := by rw [F.child_eq]; rfl
  have hpr : (pr : ℤ) = r+(e-el) := by
    let right' := routedRight ⟨k+2,h,a,b,blocks u v,tag,dual,e⟩ ⟨α,β,el⟩ u v P
    have hamb : right'.ambient = r := replayCapacity_eq (k+1) h
    have hrect := F.rect
    rw [F.right_eq] at hrect
    have hh := right'.rect_budget hrect
    rw [hamb] at hh
    exact hh
  have hheight : 3 ≤ h := F.height
  have hcap : l+r = capacity (k+2) h := UniformMixed.capacity_split (by omega) (by omega)
  have hp' : (p : ℤ) = capacity (k+2) h+e := (budget_facts F.parentValid).2.2
  have hc := F.compatible
  change Compatible e el (e-el) at hc
  have heq : pl+pr = p := by have := hc.1; omega
  have hbgt : Compatible ((pl : ℤ)+pr-l-r) ((pl : ℤ)-l) ((pr : ℤ)-r) := by
    rwa [show (pl : ℤ)+pr-l-r = e by omega, show (pl : ℤ)-l = el by omega,
      show (pr : ℤ)-r = e-el by omega]
  obtain ⟨X,hX⟩ := plane_of_dimension (K := K) (H := H) (k+2) (by omega)
  obtain ⟨Y,hY⟩ := plane_of_dimension (K := K) (H := H) (k+1) (by omega)
  obtain ⟨Z,hZ⟩ := plane_of_dimension (K := K) (H := H) k (by omega)
  have hleft := split_left_witness (b := b) X Y hX hY hw
  have hright := split_right_witness hn R hR X Y Z hX hY hZ (F.right_eq ▸ F.rect)
  let A : SplitSlots a b α β (Fin u ⊕ Fin v) → Submodule K (⋀[K]^(k+2) H) :=
    splitSlots (fun _ => wedgePiece X (k+1))
      (fun _ => wedgePiece Y (k+1)) (fun _ => wedgePiece Y (k+1)) (fun _ => ⊥) (fun i => L (slotKind i))
  let B : SplitSlots a b α β (Fin u ⊕ Fin v) → Submodule K (⋀[K]^(k+1) H) :=
    splitSlots (fun _ => powerPiece X (k+1)) (fun _ => wedgePiece Y k)
      (fun _ => powerPiece Y (k+1)) (fun _ => wedgePiece Z k) (fun i => R (slotKind i))
  let Q i := (A i).prod (B i)
  have hl : (fun i => PureCone.leftTrace (Q i)) = A := by
    funext i
    exact Submodule.prod_comap_inl _ _
  have hr : (fun i => PureCone.rightTrace (Q i)) = B := by
    funext i
    exact Submodule.prod_map_snd _ _
  obtain ⟨g,hg⟩ := glue_actual_slots Q (hl.symm ▸ hleft) (hr.symm ▸ hright) hbgt
  rw [heq,hcap] at hg
  have hj := joined_movedProductSum Q g
  have hmap := (Submodule.equivMapOfInjective (join (k+1)) (join_injective (k+1))
    (movedProductSum (k+2) (k+1) Q g)).finrank_eq
  rw [hmap,hj] at hg
  apply reconstruct_split (fun i => L (slotKind i)) (fun i => R (slotKind i)) X Y Z hX hY hZ
    F.tangents F.cones g
  have hpieces : (fun i => (Q i).map (join (k+1))) = splitSlots
      (fun _ => wedgePiece (X.map (LinearMap.inl K H K)) (k+1))
      (fun _ => wedgePiece (outside Y 0) (k+1))
      (fun _ => wedgePiece (Y.map (LinearMap.inl K H K)) (k+1))
      (fun _ => wedgePiece (outside Z 0) (k+1))
      (fun i => ((L (slotKind i)).prod (R (slotKind i))).map (join (k+1))) := by
    funext i
    rcases i with i|i|i|i|i
    · exact (ordinary_inside_template (k+1) X).symm
    · exact (ordinary_outside_template k Y).symm
    · exact (ordinary_inside_template (k+1) Y).symm
    · exact (ordinary_outside_cone_template k Z (by omega)).symm
    · rfl
  rw [hpieces] at hg
  exact hg

end
end BDD.GeneralDegree.SmallBlocks
