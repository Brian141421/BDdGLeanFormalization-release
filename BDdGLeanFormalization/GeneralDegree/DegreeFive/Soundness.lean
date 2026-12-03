module

public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Checks
public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Enhanced
public import BDdGLeanFormalization.GeneralDegree.UnitInternalSoundness
import Mathlib.Tactic

/-! # Checked degree-five split gluing, allowing a specialization followed by a lift -/

open Module exteriorPower exteriorPower.Hyperplane BDD.GeneralDegree.ExteriorOrbit
namespace BDD.GeneralDegree.DegreeFive
open UnitTransfer
@[expose] public section

universe u

set_option maxHeartbeats 1600000 in
theorem sound_projected_five {K H : Type u} [Field K] [CharZero K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H]
    {h a b m α β : ℕ} {tag : GroupTag} {e el : ℤ} {child : MixedState} {right : RightSystem}
    {P : Projection} (hh : 3 ≤ h) (facts : ProjectionFacts 5 h tag false P)
    (hn : finrank K H = 4+h)
    (placement : ExteriorSquare.Coord K (5+(h-1)) ≃ₗ[K] H)
    (LU : Submodule K (⋀[K]^5 H)) (RU : Submodule K (⋀[K]^4 H))
    (leftRelated : P.continues = true → OrbitRelated (p := 5) (H := H) (V := ExteriorSquare.Coord K (5+(h-1))) LU (templateAt K 5 (h-1) .cone))
    (leftZero : P.continues = false → LU = ⊥)
    (continuingHeight : P.continues = true → 3 ≤ h-1)
    (rightRank : finrank K RU = P.right)
    (finish : Witness (H := H×K) 4 a b m (min (capacity 5 h) (unitNominal 5 h a b m tag))
          ((LU.prod RU).map (join (H := H) 4)) →
      UnitMixedRank K 5 h a b m tag (min (capacity 5 h) (unitNominal 5 h a b m tag)))
    (checked : (InternalStep.mk α β el).check (unitState 5 h a b m tag false e) = some (child,right))
    (witness : UnitAchieves K child) : UnitAchieves K (unitState 5 h a b m tag false e) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have F := projectedRemovalFacts facts checked
  rw [F.child_eq] at witness
  let PL := unitNominal 5 (h-1) α (a-α+β) (projectedUnits m P) .cone
  let PR := right.nominal
  let L := capacity 5 (h-1)
  let R := capacity (5-1) h
  let P₀ := unitNominal 5 h a b m tag
  have hp : (P₀ : ℤ) = capacity 5 h + e := ((unitValid_iff facts.nominal).mp F.parent_valid).2.2
  have hpl : (PL : ℤ) = L+el := F.child_balance
  have hpr : (PR : ℤ) = R+(e-el) := by
    have hg := right.rect_budget F.rect
    change (right.nominal : ℤ) = capacity (5-1) h + (e-el)
    have hamb : right.ambient = capacity (5-1) h := by
      rw [F.right_eq]
      exact replayCapacity_eq _ _
    have ho : right.offset = e-el := by rw [F.right_eq]; rfl
    rwa [hamb,ho] at hg
  have hcap : L+R = capacity 5 h := UniformMixed.capacity_split (by omega) (by omega)
  have htotal : PL+PR = P₀ := by
    have hc := F.compatible.1
    omega
  have hbgt : Compatible ((PL : ℤ)+PR-L-R) ((PL : ℤ)-L) ((PR : ℤ)-R) := by
    rw [show (PL : ℤ)-L = el by omega, show (PR : ℤ)-R = e-el by omega,
      show (PL : ℤ)+PR-L-R = e by omega]
    exact F.compatible
  obtain ⟨X,hX⟩ := plane_of_dimension (K := K) (H := H) (5) (by omega)
  obtain ⟨Y,hY⟩ := plane_of_dimension (K := K) (H := H) 4 (by omega)
  obtain ⟨Z,hZ⟩ := plane_of_dimension (K := K) (H := H) 3 (by omega)
  have hchild : projectedUnits m P = 0 ∨ Available 5 (h-1) .cone := by
    cases ht : P.continues
    · exact Or.inl (by simp [projectedUnits,ht])
    · exact Or.inr ⟨by omega,continuingHeight ht⟩
  have hw := (unitMixedRank_iff_witness_of_available (K := K) hchild).mp (unitAchieves_rank witness)
  have hleft : Witness 4 α (a-α+β) (projectedUnits m P) (min L PL) LU := by
    cases ht : P.continues
    · rw [leftZero ht]
      have hzero : projectedUnits m P = 0 := by simp [projectedUnits,ht]
      have hw0 : Witness (H := ExteriorSquare.Coord K (5+(h-1))) 4 α (a-α+β)
          (projectedUnits m P) (min L PL) ⊥ := hw.replace_empty hzero
      exact hw0.transport placement placement.symm (by simp [moved])
    · exact hw.transport_related placement (leftRelated ht).symm
  have active : projectedUnits m P = m ∨ projectedUnits m P = 0 ∧ LU = ⊥ := by
    cases ht : P.continues
    · exact Or.inr ⟨by simp [projectedUnits,ht],leftZero ht⟩
    · exact Or.inl (by simp [projectedUnits,ht])
  obtain ⟨gl,hl⟩ := orbitSum_internalLeft_of_slots LU active X Y hX hY hleft (b := b)
  obtain ⟨gr,hr⟩ := orbitSum_internalRight_of_slots (a := a) (b := b) (m := m) (α := α) (β := β)
    hn RU rightRank X Y Z hX hY hZ (F.right_eq ▸ F.rect)
  obtain ⟨g,hgL,hgR⟩ := ExteriorOrbit.exists_simultaneous (Module.finBasis K H) _ _
    ⟨gl,hl⟩ ⟨gr,hr⟩
  change min R (projectedRight 5 h a b m α β P (e-el)).nominal ≤ _ at hgR
  rw [← F.right_eq] at hgR
  have hR' : min R PR ≤ _ := hgR
  apply unitAchieves_of_rank (K := K) facts.parent F.parent_valid
  apply finish
  apply internal_parent_of_slots LU RU X Y Z hX hY hZ F.insideTangents_le F.insideCones_le
    (LinearEquiv.refl K (H×K)) _ (⟨LinearEquiv.refl K _, by simp⟩) g
  change min (capacity 5 h) P₀ ≤ _
  rw [finrank_join_prod_iSup, ← htotal, ← hcap, ← target_split hbgt]
  exact Nat.add_le_add hgL hR'

end
end BDD.GeneralDegree.DegreeFive

namespace BDD.GeneralDegree
open UnitTransfer DegreeFive
@[expose] public section

set_option maxHeartbeats 900000 in
/-- Actual checked removal of the degree-five enhanced motion coordinate. -/
theorem InternalStep.sound_unit_five_enhanced {K : Type*} [Field K] [CharZero K]
    {s child : MixedState} {step : InternalStep} {right : RightSystem}
    (hq : s.degree = 5) (hh : 4 ≤ s.height) (ht : s.tag = .enhanced)
    (hd : s.dual = false) (hu : UnitOnly s)
    (checked : step.check s = some (child,right))
    (witness : UnitAchieves K child) : UnitAchieves K s := by
  obtain ⟨q,h,a,b,blocks,tag,dual,e⟩ := s
  obtain ⟨α,β,el⟩ := step
  obtain ⟨m,rfl⟩ := hu
  change q = 5 at hq; subst q
  change tag = .enhanced at ht; subst tag
  change dual = false at hd; subst dual
  change 4 ≤ h at hh
  obtain ⟨j,rfl⟩ : ∃ j, h = j+4 := ⟨h-4,by omega⟩
  let H := ExteriorSquare.Coord K (5+(j+4-1))
  have hn : finrank K H = j+8 := (ExteriorSquare.finrank_coord _ _).trans (by omega)
  obtain ⟨LU,RU,hLU,hU,hR⟩ := enhanced_model (K := K) (H := H) j hn
  have h' : j+4-1=j+3 := by omega
  have hLU' : OrbitRelated (p := 5) LU (templateAt K 5 (j+4-1) .cone) := by
    let rel (n : ℕ) := OrbitRelated (p := 5) (H := H)
      (V := ExteriorSquare.Coord K (5+n)) LU (templateAt K 5 n .cone)
    exact (congrArg rel h'.symm).mp hLU
  have hd' : finrank K (H×K) = finrank K (ExteriorSquare.Coord K (5+(j+4))) := by
    rw [Module.finrank_prod,Module.finrank_self,hn,ExteriorSquare.finrank_coord]
    omega
  let d := LinearEquiv.ofFinrankEq (R := K) (H×K) (ExteriorSquare.Coord K (5+(j+4))) hd'
  refine sound_projected_five (by omega) (enhancedFacts (by omega)) (hn.trans (by omega))
    (LinearEquiv.refl K H) LU RU (fun _ => hLU') (fun h => by contradiction)
    (fun _ => by omega) hR ?_ checked witness
  intro w
  exact (unitMixedRank_iff_witness (K := K) (tag := .enhanced) ⟨by omega,by omega⟩).mpr
    (w.transport_related d hU)

end
end BDD.GeneralDegree
