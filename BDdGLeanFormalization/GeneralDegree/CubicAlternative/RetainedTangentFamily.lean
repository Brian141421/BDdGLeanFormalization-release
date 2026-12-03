module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.RetainedTangentCommon
import Mathlib.Tactic

open Module exteriorPower exteriorPower.Hyperplane ExteriorSquare

namespace BDD.GeneralDegree.CubicAlternative

open Multiway SmallBlocks ExteriorOrbit FixedRectangular UnitTransfer ThreePlane

@[expose] public section

universe u

set_option maxHeartbeats 850000 in
/-- Pack a family of retained tangent groups in one layer and complete it
by the ordinary tangent and radial slots. -/
theorem retained_tangent_family_squares {K H : Type u} [Field K] [Infinite K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H] {J : Type} [Fintype J]
    (s : J → ℕ) {m a c : ℕ} (hm : 5 ≤ m) (hd : finrank K H = m+6)
    (room : (∑ j, 2*s j)+2 ≤ m)
    (hb : 3*(a+∑ j, s j)+c ≤ (m+6).choose 2)
    (f : ∀ j, ((Ax (s j) → K) × K) →ₗ[K] H) (hf : ∀ j, Function.Injective (f j)) :
    ∃ (T : Fin a → Plane K H) (C : Fin c → Submodule K H) (g : J → H ≃ₗ[K] H),
      (∀ i, finrank K (C i) = 2) ∧
      3*(a+∑ j, s j)+c ≤ finrank K ↥(((⨆ i, powerPiece (T i).val 2) ⊔
        (⨆ i, powerPiece (C i) 2)) ⊔
        orbitSum (fun j => retainedSquare (multiGraph K (s j)).planes (f j)) g) := by
  classical
  let A : J → SquareKind := fun j => .multi (s j)
  let B : Empty → SquareKind := Empty.elim
  let z₀ := m-(∑ j, 2*s j)
  let z₁ := m+3
  let V := Space K (PackedIndex B z₁)
  have dn : finrank K V = m+6 := by
    change finrank K (((PackedIndex B z₁) → K) × Triple K) = _
    rw [finrank_prod,finrank_pi,tripleDim,packedIndex_card]
    simp [z₁]
  let d : H ≃ₗ[K] V := LinearEquiv.ofFinrankEq _ _ (hd.trans dn.symm)
  have hA : Fintype.card (PlaneCount A) = ∑ j, s j := by
    rw [Fintype.card_sigma]
    exact Finset.sum_congr rfl fun _ _ => Fintype.card_fin _
  have hB : Fintype.card (PlaneCount B) = 0 := by simp [PlaneCount]
  let e₁ : ∀ i : Empty, (B i).seed K →ₗ[K] V := fun i => i.elim
  obtain ⟨T,σ,W,hW,hR⟩ := packed_square_prefix_radials (K := K) (b := a)
    A B hm (show 2 ≤ z₀ by dsimp [z₀]; omega) (show 2 ≤ z₁ by dsimp [z₁]; omega)
    (by change (∑ j, 2*s j)+z₀ = m; dsimp [z₀]; omega) (by simp [z₁])
    (by rw [hA,hB,add_zero]; omega) (fun j => d.toLinearMap.comp (f j)) e₁
    (fun j => d.injective.comp (hf j)) (fun i => i.elim) c
  rw [hA,hB,add_zero,min_eq_right hb] at hR
  let T' (i : Fin a) := mapPlane d.symm.toLinearMap d.symm.injective (T i)
  let W' (i : Fin c) := (W i).map d.symm.toLinearMap
  let g (j : J) := (d.trans (σ (.inl j))).trans d.symm
  let U (j : J) := retainedSquare (multiGraph K (s j)).planes (f j)
  refine ⟨T',W',g,fun i => (d.symm.finrank_map_eq _).trans (hW i),?_⟩
  let P₀ := ⨆ i, powerPiece (T i).val 2
  let P₁ := orbitSum (Sum.elim
    (fun i => ⨆ j, powerPiece ((((A i).graph K).planes j).map (d.toLinearMap.comp (f i))) 2)
    (fun i : Empty => ⨆ j, powerPiece ((((B i).graph K).planes j).map (e₁ i)) 2)) σ
  let P₂ := ⨆ i, powerPiece (W i) 2
  have rank : 3*(a+∑ j, s j)+c ≤ finrank K ↥((P₀ ⊔ P₁) ⊔ P₂) := hR
  have h₀ : P₀.map (exteriorPower.map 2 d.symm.toLinearMap) = ⨆ i, powerPiece (T' i).val 2 := by
    rw [Submodule.map_iSup]
    exact iSup_congr fun _ => powerPiece_map_linear _ _ _
  have h₂ : P₂.map (exteriorPower.map 2 d.symm.toLinearMap) = ⨆ i, powerPiece (W' i) 2 := by
    rw [Submodule.map_iSup]
    exact iSup_congr fun _ => powerPiece_map_linear _ _ _
  have h₁ : P₁.map (exteriorPower.map 2 d.symm.toLinearMap) = orbitSum U g := by
    have form : P₁ = ⨆ i : J, moved ((U i).map (exteriorPower.map 2 d.toLinearMap)) (σ (.inl i)) := by
      change (⨆ i, moved ((Sum.elim
        (fun j => ⨆ k, powerPiece ((((A j).graph K).planes k).map (d.toLinearMap.comp (f j))) 2)
        (fun j : Empty => ⨆ k, powerPiece ((((B j).graph K).planes k).map (e₁ j)) 2)) i) (σ i)) = _
      rw [iSup_sum]
      simp only [Sum.elim_inl,Sum.elim_inr]
      have hex : (⨆ i : Empty, moved
          (⨆ j, powerPiece ((((B i).graph K).planes j).map (e₁ i)) 2) (σ (.inr i))) = ⊥ := iSup_of_empty _
      rw [hex,sup_bot_eq]
      apply iSup_congr
      intro i
      rw [show (U i).map (exteriorPower.map 2 d.toLinearMap) =
        ⨆ j, powerPiece ((((A i).graph K).planes j).map (d.toLinearMap.comp (f i))) 2 from
        retainedSquare_map _ _ _]
    rw [form,Submodule.map_iSup,orbitSum]
    apply iSup_congr
    intro i
    rw [← exterior_submodule_map_trans,← exterior_submodule_map_trans]
  have hi := (extEquiv 2 d.symm).finrank_map_eq ((P₀ ⊔ P₁) ⊔ P₂)
  change finrank K ↥(((P₀ ⊔ P₁) ⊔ P₂).map (exteriorPower.map 2 d.symm.toLinearMap)) = _ at hi
  rw [Submodule.map_sup,Submodule.map_sup,h₀,h₁,h₂] at hi
  rw [sup_right_comm]
  rwa [hi]

/-- A fixed ambient representative of the cubic common-line orbit. -/
noncomputable def tangentCubicSpace (K : Type u) [Field K] {s n : ℕ} (hs : 1 ≤ s)
    (room : 2*s+1 ≤ n) : Submodule K (⋀[K]^3 (Fin n → K)) :=
  let m := n-(2*s+1)
  let e : (TangentSupport K s × (Fin m → K)) ≃ₗ[K] (Fin n → K) :=
    LinearEquiv.ofFinrankEq _ _ (by
      rw [Module.finrank_prod,tangentSupport_dim,finrank_coord,finrank_coord]
      dsimp [m]
      omega)
  (cubicGroup (H := Fin m → K) (markedTangentPlanes K hs)).map (exteriorPower.map 3 e.toLinearMap)

theorem tangentCubicSpace_related {K : Type u} [Field K] {s n m : ℕ} (hs : 1 ≤ s)
    (room : 2*s+1 ≤ n) (eq : 2*s+1+m = n) :
    OrbitRelated (cubicGroup (H := Fin m → K) (markedTangentPlanes K hs))
      (tangentCubicSpace K hs room) := by
  obtain rfl : m = n-(2*s+1) := by omega
  unfold tangentCubicSpace
  exact ⟨_,rfl⟩

private theorem placed_tangent_cubic_orbit {K H : Type u} [Field K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H] {s n m : ℕ}
    (hs : 1 ≤ s) (hn : finrank K H = n) (room : 2*s+1 ≤ n) (eq : 2*s+1+m = n)
    (f : ((Ax s → K) × K) →ₗ[K] H) (hf : Function.Injective f) :
    OrbitRelated (retainedCubic (multiGraph K s).planes f) (tangentCubicSpace K hs room) := by
  let V := TangentSupport K s × (Fin m → K)
  have dn : finrank K V = n := by
    change finrank K (TangentSupport K s × (Fin m → K)) = _
    rw [Module.finrank_prod,tangentSupport_dim,finrank_coord,eq]
  let d : V ≃ₗ[K] H := LinearEquiv.ofFinrankEq _ _ (dn.trans hn.symm)
  have rel : OrbitRelated (cubicGroup (H := Fin m → K) (markedTangentPlanes K hs))
      (retainedCubic (multiGraph K s).planes f) :=
    embedded_wedge_orbits d (LinearMap.inl K (TangentSupport K s) (Fin m → K)) f
      LinearMap.inl_injective hf (markedTangentPlanes K hs) 2
  exact rel.symm.trans (tangentCubicSpace_related hs room eq)

set_option maxHeartbeats 1300000 in
/-- Retain any number of tangent groups after removing a common line
from a selected tangent group. All retained groups are packed in the
first layer in the quotient and lifted together. -/
theorem retained_tangent_family_common {K : Type u} [Field K] [CharZero K]
    {J : Type} [Fintype J] {s m a c b x l : ℕ} (t : J → ℕ)
    (hs : 1 ≤ s) (ht : ∀ j, 1 ≤ t j)
    (hm : 2*s ≤ m) (large : 5 ≤ m-2*s-6)
    (room : (∑ j, 2*t j)+2 ≤ m-2*s-6)
    (keep : ∀ j, 2*t j+1 ≤ m)
    (square : 3*(a+x+∑ j, t j)+c ≤ (m-2*s).choose 2)
    (cap : l+x ≤ m.choose 3)
    (left : CubicOrbitRank (fun j => tangentCubicSpace K (ht j) (keep j)) a (s+c) b l) :
    CubicOrbitRank
      (Sum.elim (fun _ : Unit => tangentCubicSpace K hs (by omega : 2*s+1 ≤ m+1))
        (fun j => tangentCubicSpace K (ht j) (by have := keep j; omega : 2*t j+1 ≤ m+1)))
      a c (b+x) (l+x+(m.choose 2-(m-2*s).choose 2+(3*(a+x+∑ j, t j)+c))) := by
  classical
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  let H := Fin m → K
  let X := coordinatePairPlanes K hm
  let U : Submodule K H := ⨆ i, X i
  let V := H ⧸ U
  have dH : finrank K H = m := finrank_coord K _
  have ⟨dimX,spanX⟩ := coordinatePairPlanes_dims K hm
  have dV : finrank K V = m-2*s := by
    have d := U.finrank_quotient_add_finrank
    rw [dH] at d
    change finrank K V + finrank K U = m at d
    change finrank K U = 2*s at spanX
    omega
  obtain ⟨f,hf⟩ := U.mkQ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 U.mkQ_surjective)
  have f_inj : Function.Injective f := (show Function.RightInverse f U.mkQ from
    fun x => LinearMap.congr_fun hf x).injective
  let B (j : J) := (Ax (t j) → K) × K
  let W (j : J) := Fin (m-2*s-(2*t j+1)) → K
  have each (j : J) : 2*t j+1 ≤ m-2*s := by
    have le : 2*t j ≤ ∑ j, 2*t j :=
      Finset.single_le_sum (fun i _ => Nat.zero_le (2*t i)) (Finset.mem_univ j)
    omega
  let d (j : J) : (B j × W j) ≃ₗ[K] V := LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_prod,show finrank K (B j) = 2*t j+1 from tangentSupport_dim K (t j),
      finrank_coord,dV]
    have := each j
    omega)
  let g (j : J) : B j →ₗ[K] V := (d j).toLinearMap.comp (LinearMap.inl K (B j) (W j))
  have gi (j : J) : Function.Injective (g j) := (d j).injective.comp LinearMap.inl_injective
  let e (j : J) := f.comp (g j)
  let Y (j : J) := (multiGraph K (t j)).planes
  let L (j : J) : Submodule K (⋀[K]^3 H) := retainedCubic (Y j) (e j)
  let R (j : J) : Submodule K (⋀[K]^2 H) := retainedSquare (Y j) (e j)
  let S (j : J) : Submodule K (⋀[K]^2 V) := retainedSquare (Y j) (g j)
  have lift_left : CubicOrbitRank L a (s+c) b l :=
    CubicOrbitRank.of_related (fun j => placed_tangent_cubic_orbit (ht j) dH (keep j)
      (by have := keep j; omega : 2*t j+1+(m-(2*t j+1)) = m) (e j) (f_inj.comp (gi j))) left
  have projected := retained_tangent_family_squares t (a := a+x) (c := c) large
    (by rw [dV]; omega) room (by convert square using 2; omega) g gi
  have right := retained_common_right X R S f hf
    (fun j => ⟨LinearEquiv.refl K H,by
      change (R j).map (exteriorPower.map 2 LinearMap.id) = (S j).map (exteriorPower.map 2 f)
      rw [exteriorPower.map_id,Submodule.map_id]
      exact (retainedSquare_map (Y j) (g j) f).symm⟩) projected
  have commons := coordinate_common_square_rank (K := K) hm
  rw [commons] at right
  have out := retained_common_line_peel (by rw [dH]; omega) X dimX spanX.ge L R
    (by rwa [dH]) lift_left right
  let E : (H × K) ≃ₗ[K] (Fin (m+1) → K) := appendCoordinate K m
  have hspan : finrank K (H × K) = m+1 := by rw [Module.finrank_prod,dH,Module.finrank_self]
  apply out.transport_retemplate E
  intro j
  rcases j with j | j
  · have eq : 2*s+1+(m-2*s) = m+1 := by omega
    exact (tangentCubicSpace_related hs (by omega) eq).symm.trans
      (transverse_common_orbit hs hm (by omega : 2*s+(m-2*s) = m)).symm
  · change OrbitRelated (p := 3) (H := Fin (m+1) → K) (V := H × K) _ (((L j).prod (R j)).map (join (H := H) 2))
    rw [retained_inside_product]
    exact (placed_tangent_cubic_orbit (ht j) hspan (by have := keep j; omega)
      (by have := keep j; omega : 2*t j+1+(m+1-(2*t j+1)) = m+1)
      (retainInl (e j)) (LinearMap.inl_injective.comp (f_inj.comp (gi j)))).symm

end
end BDD.GeneralDegree.CubicAlternative
