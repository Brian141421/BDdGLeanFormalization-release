module

public import BDdGLeanFormalization.GeneralDegree.Multiway.Core
import Mathlib.Tactic

/-! Signed split gluing from a genuine right orbit witness. -/

open Module exteriorPower exteriorPower.Hyperplane BDD.GeneralDegree.ExteriorOrbit

namespace BDD.GeneralDegree.Multiway

open UnitTransfer SmallBlocks FixedRectangular

@[expose] public section

universe u
variable {K H : Type u} [Field K] [AddCommGroup H] [Module K H] [FiniteDimensional K H]

set_option maxHeartbeats 1300000 in
/-- The internal split produces the actual composite witness from the
placed left subspaces and a rank witness on the actual right subspaces. -/
theorem assemble_internal_of_rightWitness [Infinite K] {k h a b α β n pl pr pn : ℕ} {e el : ℤ}
    (hh : 3 ≤ h) (ha : α ≤ a) (hb : β ≤ b)
    (X Y Z : Submodule K H) (hX : finrank K X = k+2)
    (hY : finrank K Y = k+1) (hZ : finrank K Z = k)
    (hpl : (pl : ℤ) = (capacity (k+2) (h-1) : ℤ)+el)
    (hpn : (pn : ℤ) = (capacity (k+2) h : ℤ)+e)
    (compat : Compatible e el (e-el))
    (m : Fin n → ℕ)
    (L : Fin n → Submodule K (⋀[K]^(k+2) H))
    (R : Fin n → Submodule K (⋀[K]^(k+1) H))
    (hpr : (pr : ℤ) = (capacity (k+1) h : ℤ)+(e-el))
    (hright : ∃ g : SplitSlots a b α β (Σ i, Fin (m i)) → H ≃ₗ[K] H,
      min (capacity (k+1) h) pr ≤
        finrank K ↥(orbitSum (splitSlots (fun _ => powerPiece X (k+1))
          (fun _ => wedgePiece Y k) (fun _ => powerPiece Y (k+1))
          (fun _ => wedgePiece Z k) (fun i => R i.1)) g))
    (hw : MixedOrbitWitness (k+1) α (a-α+β)
      (min (capacity (k+2) (h-1)) pl) (fun i : Σ j, Fin (m j) => L i.1)) :
    MixedOrbitWitness (k+1) a b (min (capacity (k+2) h) pn)
      (fun i : Σ j, Fin (m j) => ((L i.1).prod (R i.1)).map (join (k+1))) := by
  let l := capacity (k+2) (h-1)
  let r := capacity (k+1) h
  have he' : (pr : ℤ) = r+(e-el) := hpr
  have hcap : l+r = capacity (k+2) h := UniformMixed.capacity_split (by omega) (by omega)
  have hpl' : (pl : ℤ) = l+el := hpl
  have heq : pl+pr = pn := by omega
  have hbgt : Compatible ((pl : ℤ)+pr-l-r) ((pl : ℤ)-l) ((pr : ℤ)-r) := by
    rwa [show (pl : ℤ)+pr-l-r = e by omega, show (pl : ℤ)-l = el by omega,
      show (pr : ℤ)-r = e-el by omega]
  have hleft := SmallBlocks.split_left_witness (b := b) X Y hX hY hw
  let G := Σ j, Fin (m j)
  let A : SplitSlots a b α β G → Submodule K (⋀[K]^(k+2) H) :=
    splitSlots (fun _ => wedgePiece X (k+1))
      (fun _ => wedgePiece Y (k+1)) (fun _ => wedgePiece Y (k+1)) (fun _ => ⊥) (fun i => L i.1)
  let B : SplitSlots a b α β G → Submodule K (⋀[K]^(k+1) H) :=
    splitSlots (fun _ => powerPiece X (k+1)) (fun _ => wedgePiece Y k)
      (fun _ => powerPiece Y (k+1)) (fun _ => wedgePiece Z k) (fun i => R i.1)
  let Q i := (A i).prod (B i)
  have hl : (fun i => PureCone.leftTrace (Q i)) = A :=
    funext fun _ => Submodule.prod_comap_inl _ _
  have hr : (fun i => PureCone.rightTrace (Q i)) = B :=
    funext fun _ => Submodule.prod_map_snd _ _
  obtain ⟨g,hg⟩ := glue_actual_slots Q (hl.symm ▸ hleft) (hr.symm ▸ hright) hbgt
  rw [heq,hcap] at hg
  have hj := joined_movedProductSum Q g
  have hmap := (Submodule.equivMapOfInjective (join (k+1)) (join_injective (k+1))
    (movedProductSum (k+2) (k+1) Q g)).finrank_eq
  rw [hmap,hj] at hg
  apply reconstruct_split (fun i => L i.1) (fun i => R i.1) X Y Z hX hY hZ ha hb g
  have hpieces : (fun i => (Q i).map (join (k+1))) = splitSlots
      (fun _ => wedgePiece (X.map (LinearMap.inl K H K)) (k+1))
      (fun _ => wedgePiece (outside Y 0) (k+1))
      (fun _ => wedgePiece (Y.map (LinearMap.inl K H K)) (k+1))
      (fun _ => wedgePiece (outside Z 0) (k+1))
      (fun i : G => ((L i.1).prod (R i.1)).map (join (k+1))) := by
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
end BDD.GeneralDegree.Multiway
