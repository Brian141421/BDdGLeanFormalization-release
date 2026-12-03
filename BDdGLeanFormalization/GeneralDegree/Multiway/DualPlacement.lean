module

public import BDdGLeanFormalization.GeneralDegree.Multiway.SplitModels
import Mathlib.Tactic

/-! Duality identifies the ordered tuples after exchanging their factors. -/

open Module exteriorPower exteriorPower.Hyperplane Set

namespace BDD.GeneralDegree.Multiway

open UnitTransfer FixedRectangular SmallBlocks

@[expose] public section

universe u
variable {K H V : Type u} [Field K] [AddCommGroup H] [Module K H] [FiniteDimensional K H]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Insert the outer line into the common coordinate block. -/
def insertNested (a : ℕ) : (b : ℕ) →
    (Coordinates K (Coordinates K H a) b × K) ≃ₗ[K]
      Coordinates K (Coordinates K H (a+1)) b
  | 0 => LinearEquiv.refl K _
  | b+1 => exchangeLines.trans ((insertNested a b).prodCongr (LinearEquiv.refl K K))

set_option backward.isDefEq.respectTransparency false in
theorem RankedTuple.insertCommon_planes {s k c : ℕ} (S : RankedTuple K H s k c)
    (a b : ℕ) (i : Fin s) :
    (outside (((S.common a).complements b).planes i) 0).map
        (insertNested (K := K) (H := H) a b).toLinearMap =
      ((S.common (a+1)).complements b).planes i := by
  induction b with
  | zero => exact Submodule.map_id _
  | succ b ih =>
    let e := insertNested (K := K) (H := H) a b
    change (outside ((((S.common a).complements b).planes i).map (LinearMap.inl K _ K)) 0).map
      (((e.prodCongr (LinearEquiv.refl K K)).toLinearMap).comp exchangeLines.toLinearMap) =
      (((S.common (a+1)).complements b).planes i).map (LinearMap.inl K _ K)
    rw [Submodule.map_comp, exchange_common_complement, ← Submodule.map_comp]
    change (outside (((S.common a).complements b).planes i) 0).map
      ((LinearMap.inl K _ K).comp e.toLinearMap) = _
    rw [Submodule.map_comp]
    exact congrArg (fun W => W.map (LinearMap.inl K _ K)) ih

/-- Pair the base coordinates as prescribed, and pair each primal common
line with its dual complement and vice versa. -/
def nestedPairing (e : V ≃ₗ[K] Dual K H) (a : ℕ) :
    (b : ℕ) → Coordinates K (Coordinates K V b) a ≃ₗ[K] Dual K (Coordinates K (Coordinates K H a) b)
  | 0 => dualCommonCoordinates e a
  | b+1 => (insertNested b a).symm.trans (dualExtend (nestedPairing e a b))
where
  dualCommonCoordinates (e : V ≃ₗ[K] Dual K H) :
      (a : ℕ) → Coordinates K V a ≃ₗ[K] Dual K (Coordinates K H a)
    | 0 => e
    | a+1 => dualExtend (dualCommonCoordinates e a)

set_option backward.isDefEq.respectTransparency false in
theorem nestedPairing_planes {s k c k' c' : ℕ} (S : RankedTuple K H s k c)
    (T : RankedTuple K V s k' c') (e : V ≃ₗ[K] Dual K H)
    (he : ∀ i, (T.planes i).map e.toLinearMap = (S.planes i).dualAnnihilator)
    (a b : ℕ) (i : Fin s) :
    (((T.common b).complements a).planes i).map (nestedPairing e a b).toLinearMap =
      (((S.common a).complements b).planes i).dualAnnihilator := by
  induction b with
  | zero =>
    induction a with
    | zero => exact he i
    | succ a ih =>
      exact dualExtend_common (nestedPairing.dualCommonCoordinates e a) _ _ ih
  | succ b ih =>
    let f := insertNested (K := K) (H := V) b a
    change (((T.common (b+1)).complements a).planes i).map
      ((dualExtend (nestedPairing e a b)).toLinearMap.comp f.symm.toLinearMap) =
      ((((S.common a).complements b).planes i).map (LinearMap.inl K _ K)).dualAnnihilator
    have hf : (((T.common (b+1)).complements a).planes i).map f.symm.toLinearMap =
        outside (((T.common b).complements a).planes i) 0 :=
      (Submodule.map_symm_eq_iff f).mpr (T.insertCommon_planes b a i)
    rw [Submodule.map_comp,hf]
    exact dualExtend_complement (nestedPairing e a b) _ _ ih

/-- One ambient equivalence realizes all ordered annihilators in the
actual product-coordinate models. -/
def productPairing (e : V ≃ₗ[K] Dual K H) (a b : ℕ) :
    (Coordinates K V b × (Fin a → K)) ≃ₗ[K] Dual K (Coordinates K H a × (Fin b → K)) :=
  (splitComplement a).symm.trans
    ((nestedPairing e a b).trans ((splitComplement b).symm.dualMap))

theorem productPairing_planes {s k c k' c' : ℕ} (S : RankedTuple K H s k c)
    (T : RankedTuple K V s k' c') (e : V ≃ₗ[K] Dual K H)
    (he : ∀ i, (T.planes i).map e.toLinearMap = (S.planes i).dualAnnihilator) (a b : ℕ) (i : Fin s) :
    (((T.common b).withComplement a).planes i).map (productPairing e a b).toLinearMap =
      (((S.common a).withComplement b).planes i).dualAnnihilator := by
  change ((((T.common b).complements a).planes i).map (splitComplement a).toLinearMap).map
      ((splitComplement b).symm.dualMap.toLinearMap.comp
        ((nestedPairing e a b).toLinearMap.comp (splitComplement a).symm.toLinearMap)) =
    ((((S.common a).complements b).planes i).map (splitComplement b).toLinearMap).dualAnnihilator
  rw [Submodule.map_comp, Submodule.map_comp]
  rw [show ((((T.common b).complements a).planes i).map (splitComplement a).toLinearMap).map
      (splitComplement a).symm.toLinearMap = ((T.common b).complements a).planes i from
    (Submodule.map_symm_eq_iff (splitComplement a)).mpr rfl]
  rw [nestedPairing_planes S T e he,annihilator_map_between]


theorem forward_reverse_pairing {s : ℕ} (hs : 2 ≤ s) (i : Fin s) :
    ((reverseTuple K hs).planes i).map (dualCoordinates K s).symm.toLinearMap =
      ((forwardTuple K (by omega : 1 ≤ s)).planes i).dualAnnihilator := by
  rw [reverseTuple_planes]
  apply (Submodule.map_symm_eq_iff (dualCoordinates K s)).mpr
  exact reverse_eq_annihilator K i

theorem reverse_forward_pairing {s : ℕ} (hs : 2 ≤ s) (i : Fin s) :
    ((forwardTuple K (by omega : 1 ≤ s)).planes i).map (dualCoordinates K s).symm.toLinearMap =
      ((reverseTuple K hs).planes i).dualAnnihilator := by
  rw [reverseTuple_planes]
  apply (Submodule.map_symm_eq_iff (dualCoordinates K s)).mpr
  have h := coordinateAnnihilator_map K ((pairAxes i : Set (Ax s))ᶜ)
  rw [compl_compl] at h
  exact h

end
end BDD.GeneralDegree.Multiway
