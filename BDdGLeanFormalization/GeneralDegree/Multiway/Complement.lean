module

public import BDdGLeanFormalization.GeneralDegree.Multiway.PairFamilies
import Mathlib.Tactic

/-! Simultaneous complementary directions in a single coordinate factor. -/

open Module exteriorPower exteriorPower.Hyperplane

namespace BDD.GeneralDegree.Multiway

open UnitTransfer

@[expose] public section

universe u
variable {K H : Type u} [Field K] [AddCommGroup H] [Module K H]

def splitLast (n : ℕ) : ((Fin n → K) × K) ≃ₗ[K] (Fin (n+1) → K) where
  toFun z := Fin.snoc (α := fun _ => K) z.1 z.2
  invFun x := (Fin.init x,x (Fin.last n))
  left_inv z := by
    apply Prod.ext
    · exact Fin.init_snoc (α := fun _ => K) z.2 z.1
    · exact Fin.snoc_last (α := fun _ => K) z.2 z.1
  right_inv := Fin.snoc_init_self
  map_add' x y := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change Fin.snoc (α := fun _ => K) (x.1+y.1) (x.2+y.2) (Fin.last n) =
        Fin.snoc (α := fun _ => K) x.1 x.2 (Fin.last n) + Fin.snoc (α := fun _ => K) y.1 y.2 (Fin.last n)
      simp only [Fin.snoc_last]
    · change Fin.snoc (α := fun _ => K) (x.1+y.1) (x.2+y.2) j.castSucc =
        Fin.snoc (α := fun _ => K) x.1 x.2 j.castSucc + Fin.snoc (α := fun _ => K) y.1 y.2 j.castSucc
      simp only [Fin.snoc_castSucc, Pi.add_apply]
  map_smul' a x := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change Fin.snoc (α := fun _ => K) (a • x.1) (a • x.2) (Fin.last n) = a • Fin.snoc (α := fun _ => K) x.1 x.2 (Fin.last n)
      simp only [Fin.snoc_last]
    · change Fin.snoc (α := fun _ => K) (a • x.1) (a • x.2) j.castSucc = a • Fin.snoc (α := fun _ => K) x.1 x.2 j.castSucc
      simp only [Fin.snoc_castSucc, Pi.smul_apply]

def splitComplement : (n : ℕ) → Coordinates K H n ≃ₗ[K] (H × (Fin n → K))
  | 0 => {
      toFun := fun x => (x,0)
      invFun := Prod.fst
      left_inv := fun _ => rfl
      right_inv := fun _ => Prod.ext rfl (Subsingleton.elim _ _)
      map_add' := fun _ _ => Prod.ext rfl (zero_add _).symm
      map_smul' := fun _ _ => Prod.ext rfl (smul_zero _).symm }
  | n+1 => ((splitComplement n).prodCongr (LinearEquiv.refl K K)).trans
      ((LinearEquiv.prodAssoc K H (Fin n → K) K).trans
        ((LinearEquiv.refl K H).prodCongr (splitLast n)))

namespace RankedTuple

variable [FiniteDimensional K H] {s k c : ℕ} (S : RankedTuple K H s k c)

noncomputable def complements : (n : ℕ) → RankedTuple K (Coordinates K H n) s k (c+n)
  | 0 => S
  | n+1 => (complements n).addComplement

/-- Adjoin all complementary directions as a single coordinate factor. -/
noncomputable def withComplement (n : ℕ) : RankedTuple K (H × (Fin n → K)) s k (c+n) :=
  (complements S n).map (splitComplement n)

set_option backward.isDefEq.respectTransparency false in
theorem withComplement_planes (n : ℕ) (i : Fin s) :
    (S.withComplement n).planes i = (S.planes i).map (LinearMap.inl K H _) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change
      (((complements S n).planes i).map (LinearMap.inl K _ K)).map
        (splitComplement (n+1)).toLinearMap = _
    change ((complements S n).planes i).map (splitComplement n).toLinearMap = _ at ih
    have he : (splitComplement (n+1)).toLinearMap.comp (LinearMap.inl K _ K) =
        ((LinearMap.id : H →ₗ[K] H).prodMap
          (((splitLast n).toLinearMap).comp (LinearMap.inl K _ K))).comp
            (splitComplement n).toLinearMap := by
      apply LinearMap.ext
      intro x
      rfl
    rw [← Submodule.map_comp,he,Submodule.map_comp,ih,← Submodule.map_comp]
    congr 1
    apply LinearMap.ext
    intro x
    simp

end RankedTuple

end
end BDD.GeneralDegree.Multiway
