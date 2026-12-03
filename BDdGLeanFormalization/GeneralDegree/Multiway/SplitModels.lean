module

public import BDdGLeanFormalization.GeneralDegree.Multiway.CommonPlacement
public import BDdGLeanFormalization.GeneralDegree.Multiway.Templates
public import BDdGLeanFormalization.GeneralDegree.FixedRectangular.SplitModels
import Mathlib.Tactic

/-! Actual regular split products for the ranked multiway tuples. -/

open Module exteriorPower exteriorPower.Hyperplane ExteriorSquare

namespace BDD.GeneralDegree.Multiway

open FixedRectangular UnitTransfer SmallBlocks

@[expose] public section

universe u
variable {K H W : Type u} [Field K] [AddCommGroup H] [Module K H] [FiniteDimensional K H]
  [AddCommGroup W] [Module K W]

namespace RankedTuple

variable {s k c : ℕ} (S : RankedTuple K H s k c)

theorem tangent_normal_form {q h a b p : ℕ} (hd : k+1 ≤ q) (hc : c ≤ h)
    (ha : a = q-(k+1)) (hb : b = h-c) (hp : p = k+a) (he : p+1 = q)
    (hn : finrank K (Coordinates K H a × (Fin b → K)) = q+h) :
    S.tangentTemplate hd hc =
      placeDegree (⨆ i, wedgePiece (((S.common a).withComplement b).planes i) p) he hn := by
  subst a b p
  rfl

theorem cone_normal_form {q h a b p : ℕ} (hd : k+2 ≤ q) (hc : c ≤ h+1)
    (ha : a = q-(k+2)) (hb : b = h+1-c) (hp : p = k+a+1) (he : p+1 = q)
    (hn : finrank K (Coordinates K H a × (Fin b → K)) = q+h) :
    S.coneTemplate hd hc =
      placeDegree (⨆ i, wedgePiece (((S.common a).withComplement b).planes i) p) he hn := by
  subst a b p
  rfl

/-- The right component is the tangent sum of the specified shorter ordered
tuple, and the left component is its actual retained cone. -/
noncomputable def tangentSplit (a b h : ℕ) (hpos : 1 ≤ h) (eh : c+b=h) :
    SplitModel K (Coordinates K H a × (Fin b → K))
      (Coord K (k+a+2+h)) (Coord K (k+a+2+(h-1)))
      (S.tangentTemplate (q := k+a+2) (h := h) (by omega) (by omega))
      (S.coneTemplate (q := k+a+2) (h := h-1) (by omega) (by omega))
      (s*((k+a+1)*h+1)-loss s) true := by
  let E := (S.common a).withComplement b
  refine ⟨⨆ i, wedgePiece (E.planes i) (k+a+1), ⨆ i, wedgePiece (E.planes i) (k+a), ?_, ?_, ?_⟩
  · let F := (S.common (a+1)).withComplement b
    have hn : finrank K (Coordinates K H (a+1) × (Fin b → K)) = k+a+2+h := by
      rw [F.ambient]
      omega
    rw [S.tangent_normal_form _ _ (show a+1 = k+a+2-(k+1) by omega)
      (show b = h-c by omega) rfl rfl hn]
    refine OrbitRelated.trans ⟨insertCommonFactor,(S.common a).tangent_common_placement b⟩ ?_
    exact placePiece_related _ hn
  · apply Nat.eq_sub_of_add_eq
    rw [E.tangent,eh]
  · intro _
    have hn : finrank K (Coordinates K H a × (Fin b → K)) = k+a+2+(h-1) := by
      rw [E.ambient]
      omega
    rw [S.cone_normal_form _ _ (show a = k+a+2-(k+2) by omega)
      (show b = h-1+1-c by omega) rfl rfl hn]
    exact placePiece_related _ hn

/-- The right component is the cone sum of the specified shorter ordered
tuple, and the left component vanishes. -/
noncomputable def coneSplit (a b h : ℕ) (eh : c+b=h+1) :
    SplitModel K (Coordinates K H a × (Fin b → K)) (Coord K (k+a+3+h)) W
      (S.coneTemplate (q := k+a+3) (h := h) (by omega) (by omega))
      ⊥ (s*(h+1)) false := by
  let E := (S.common a).withComplement b
  refine ⟨⊥,⨆ i, wedgePiece (E.planes i) (k+a+1), ?_, ?_, by simp⟩
  · let F := (S.common (a+1)).withComplement b
    have hn : finrank K (Coordinates K H (a+1) × (Fin b → K)) = k+a+3+h := by
      rw [F.ambient]
      omega
    rw [S.cone_normal_form _ _ (show a+1 = k+a+3-(k+2) by omega)
      (show b = h+1-c by omega) rfl rfl hn]
    refine OrbitRelated.trans ⟨insertCommonFactor,(S.common a).cone_common_placement b⟩ ?_
    exact placePiece_related _ hn
  · exact E.cone.trans (congrArg (s*·) eh)

end RankedTuple


namespace PairFamily

variable {s k c : ℕ} {S : RankedTuple K H s k c} (P : PairFamily S)

theorem enhanced_normal_form {q h a : ℕ} (hd : k+2 ≤ q) (hc : c ≤ h+1)
    (v : Fin s → Fin (h+1-c) → K) (ha : a = q-(k+2)) (he : k+a+2 = q)
    (hn : finrank K (Coordinates K H a × (Fin (h+1-c) → K)) = q+h) :
    P.enhancedTemplate hd hc v =
      placeDegree ((P.common a).enhancement v) he hn := by
  subst a
  rfl

/-- The entire actual enhancement is on the right after removal of a
common line. The motion parameters are identical before and after the split. -/
noncomputable def enhancedSplit (a h : ℕ) (hc : c ≤ h+1)
    (v : Fin s → Fin (h+1-c) → K) (hv : Function.Injective v) :
    SplitModel K (Coordinates K H a × (Fin (h+1-c) → K)) (Coord K (k+a+3+h)) W
      (P.enhancedTemplate (q := k+a+3) (h := h) (by omega) hc v)
      ⊥ (s*(h+1)+loss s) false := by
  let Q := P.common a
  refine ⟨⊥,Q.enhancement v,?_,?_,by simp⟩
  · let E := (S.common (a+1)).withComplement (h+1-c)
    have hn : finrank K (Coordinates K H (a+1) × (Fin (h+1-c) → K)) = k+a+3+h := by
      rw [E.ambient]
      omega
    rw [P.enhanced_normal_form _ _ v (show a+1 = k+a+3-(k+2) by omega) rfl hn]
    refine OrbitRelated.trans ⟨insertCommonFactor,Q.enhanced_common_placement v⟩ ?_
    exact placePiece_related _ hn
  · rw [Q.enhancement_rank v hv, show c+(h+1-c)=h+1 by omega]

end PairFamily


section Placed

variable {U : Type u} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  {s t c k h : ℕ} (S : RankedTuple K H s t c)
    (hn : finrank K U = k+1+h)

include hn in
theorem tangent_model (hh : 1 ≤ h) (hd : t+2 ≤ k+2) (hc : c ≤ h) :
    Nonempty (SplitModel K U _ _
      (S.tangentTemplate (q := k+2) (h := h) (by omega) hc)
      (S.coneTemplate (q := k+2) (h := h-1) hd (by omega))
      (s*tangentSize (k+1) h-loss s) true) := by
  obtain ⟨a,rfl⟩ : ∃ a, k = t+a := ⟨k-t,by omega⟩
  let E := (S.common a).withComplement (h-c)
  let e : (Coordinates K H a × (Fin (h-c) → K)) ≃ₗ[K] U :=
    LinearEquiv.ofFinrankEq _ _ (by rw [E.ambient,hn]; omega)
  exact ⟨(S.tangentSplit a (h-c) h hh (by omega)).place e⟩

include hn in
theorem cone_model {child : Submodule K (⋀[K]^(k+2) W)}
    (hd : t+3 ≤ k+2) (hc : c ≤ h+1) :
    Nonempty (SplitModel K U _ _ (S.coneTemplate (q := k+2) (h := h) (by omega) hc)
      child (s*(h+1)) false) := by
  obtain ⟨a,rfl⟩ : ∃ a, k = t+a+1 := ⟨k-t-1,by omega⟩
  let E := (S.common a).withComplement (h+1-c)
  let e : (Coordinates K H a × (Fin (h+1-c) → K)) ≃ₗ[K] U :=
    LinearEquiv.ofFinrankEq _ _ (by rw [E.ambient,hn]; omega)
  let M := (S.coneSplit (W := W) a (h+1-c) h (by omega)).place e
  exact ⟨⟨M.left,M.right,M.parentOrbit,M.right_dim,by simp⟩⟩

include hn in
theorem enhanced_model (P : PairFamily S) {child : Submodule K (⋀[K]^(k+2) W)}
    (hd : t+3 ≤ k+2) (hc : c ≤ h+1)
    (v : Fin s → Fin (h+1-c) → K) (hv : Function.Injective v) :
    Nonempty (SplitModel K U _ _ (P.enhancedTemplate (q := k+2) (h := h) (by omega) hc v)
      child (s*(h+1)+loss s) false) := by
  obtain ⟨a,rfl⟩ : ∃ a, k = t+a+1 := ⟨k-t-1,by omega⟩
  let E := (S.common a).withComplement (h+1-c)
  let e : (Coordinates K H a × (Fin (h+1-c) → K)) ≃ₗ[K] U :=
    LinearEquiv.ofFinrankEq _ _ (by rw [E.ambient,hn]; omega)
  let M := (P.enhancedSplit (W := W) a h hc v hv).place e
  exact ⟨⟨M.left,M.right,M.parentOrbit,M.right_dim,by simp⟩⟩

end Placed

end
end BDD.GeneralDegree.Multiway
