module

public import BDdGLeanFormalization.GeneralDegree.Multiway.TiltExact
import Mathlib.Tactic

/-! Containment of an actual enhancement in the sum of proxy tangents. -/

open Module exteriorPower exteriorPower.Hyperplane Function

namespace BDD.GeneralDegree.Multiway

@[expose] public section

universe u
variable {K H : Type u} [Field K] [AddCommGroup H] [Module K H]

private theorem wedgePiece_mono_of_le {U W : Submodule K H} (h : U ≤ W) (k : ℕ) :
    wedgePiece U k ≤ wedgePiece W k := by
  apply Submodule.comap_mono
  rw [supportFiltration,supportFiltration]
  gcongr
  unfold embeddedPower
  gcongr

/-- A tangent vector wedged with a direction in the enlarged plane is in
its one-degree-higher tangent piece. -/
theorem wedge_mem_augmented_tangent {k : ℕ} {U W : Submodule K H} (h : U ≤ W)
    {u : H} (hu : u ∈ W) {x : ⋀[K]^(k+1) H} (hx : x ∈ wedgePiece U k) :
    wedgeRight (k+1) u x ∈ wedgePiece W (k+1) := by
  have hx' : (x : ExteriorAlgebra K H) ∈ supportFiltration W k 1 :=
    wedgePiece_mono_of_le h k hx
  rw [wedgePiece,gradedPart,Submodule.mem_comap]
  change ((wedgeRight (k+1) u x) : ExteriorAlgebra K H) ∈ supportFiltration W (k+1) 1
  rw [coe_wedgeRight,supportFiltration,embeddedPower,pow_succ]
  rw [supportFiltration] at hx'
  have hc : LinearMap.range (ExteriorAlgebra.ι K (M := H)) *
      W.map (ExteriorAlgebra.ι K) =
      W.map (ExteriorAlgebra.ι K) * LinearMap.range (ExteriorAlgebra.ι K (M := H)) := by
    apply le_antisymm
    · rw [Submodule.mul_le]
      rintro _ ⟨a,rfl⟩ _ ⟨b,hb,rfl⟩
      rw [eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap a b)]
      exact Submodule.neg_mem _ (Submodule.mul_mem_mul ⟨b,hb,rfl⟩ ⟨a,rfl⟩)
    · rw [Submodule.mul_le]
      rintro _ ⟨a,ha,rfl⟩ _ ⟨b,rfl⟩
      rw [eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap a b)]
      exact Submodule.neg_mem _ (Submodule.mul_mem_mul ⟨b,rfl⟩ ⟨a,ha,rfl⟩)
  have he : (⋀[K]^1 H) = LinearMap.range (ExteriorAlgebra.ι K (M := H)) := by
    change (LinearMap.range (ExteriorAlgebra.ι K (M := H))) ^ 1 = _
    rw [pow_one]
  rw [he] at hx' ⊢
  have hf := Submodule.mul_mem_mul hx'
    (Submodule.mem_map_of_mem (f := ExteriorAlgebra.ι K) hu)
  rw [mul_assoc,hc,← mul_assoc] at hf
  exact hf

variable [FiniteDimensional K H]

namespace PairFamily

variable {s k c n : ℕ} {S : RankedTuple K H s k c} (P : PairFamily S)
    (v : Fin s → Fin n → K)

noncomputable def proxy (i : Fin s) : Submodule K (H × (Fin n → K)) :=
  (S.withComplement n).planes i ⊔ K ∙ (0,v i)

/-- Both the cone parts and each term of a pair difference belong to
the tangents of the actual enlarged planes. It applies in particular
to the forward cubic proxy with its independent motion axes. -/
theorem enhancement_le_proxy :
    P.enhancement v ≤ ⨆ i, wedgePiece (proxy (S := S) v i) (k+1) := by
  apply sup_le
  · exact iSup_mono fun i => wedgePiece_mono_of_le le_sup_left _
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    apply Submodule.sub_mem
    · apply Submodule.mem_iSup_of_mem (P.i a)
      apply wedge_mem_augmented_tangent (U := (S.withComplement n).planes (P.i a)) le_sup_left
      · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
      · rw [RankedTuple.withComplement_planes]
        exact wedgePiece_map_le _ _ _ (Submodule.mem_map_of_mem (P.left_mem a))
    · apply Submodule.mem_iSup_of_mem (P.j a)
      apply wedge_mem_augmented_tangent (U := (S.withComplement n).planes (P.j a)) le_sup_left
      · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
      · rw [RankedTuple.withComplement_planes]
        exact wedgePiece_map_le _ _ _ (Submodule.mem_map_of_mem (P.right_mem a))


/-- The forward cubic proxy uses the actual coordinate pair and its own
motion line. -/
theorem forward_proxy_eq {s n : ℕ} (hs : 1 ≤ s) (hn : s ≤ n) (i : Fin s) :
    proxy (S := forwardTuple K hs) (forwardDirections hn) i =
      (forwardPlanes K i).prod (K ∙ forwardDirections hn i) := by
  rw [proxy,RankedTuple.withComplement_planes,LinearMap.prod_eq_sup_map,
    Submodule.map_span,Set.image_singleton]
  rfl

theorem forward_proxy_dim {s n : ℕ} (hs : 1 ≤ s) (hn : s ≤ n) (i : Fin s) :
    finrank K (proxy (S := forwardTuple K hs) (forwardDirections hn) i) = 3 := by
  rw [forward_proxy_eq,(Submodule.prodEquiv _ _).finrank_eq,Module.finrank_prod,forward_dim,
    finrank_span_singleton (by
      intro hz
      have h := congrFun hz (Fin.castLE hn i)
      simp [forwardDirections] at h)]

set_option backward.isDefEq.respectTransparency false in
/-- The spans of the forward proxy planes have total dimension three
times the number of marked planes. -/
theorem forward_proxy_sum_rank {s n : ℕ} (hs : 1 ≤ s) (hn : s ≤ n) :
    finrank K ↥(⨆ i, proxy (S := forwardTuple K hs) (forwardDirections hn) i) = 3*s := by
  rw [iSup_congr (forward_proxy_eq (K := K) hs hn)]
  rw [iSup_prod_eq,(Submodule.prodEquiv _ _).finrank_eq,Module.finrank_prod]
  have hf : finrank K ↥(⨆ i : Fin s, forwardPlanes K i) = s*2 := by
    simp only [forwardPlanes]
    have hd : Pairwise (Disjoint on (fun i : Fin s => (pairAxes i : Set (Ax s)))) :=
      fun _ _ h => Finset.disjoint_coe.mpr (pairAxes_disjoint h)
    rw [finrank_coordinate_family _ _ _ hd]
    simp [finrank_coordinateSpan_finset]
  have hm : finrank K ↥(⨆ i : Fin s, K ∙ forwardDirections (K := K) hn i) = s := by
    let e : Fin s ↪ Fin n := ⟨Fin.castLE hn,Fin.castLE_injective hn⟩
    have he (i : Fin s) : forwardDirections (K := K) hn i = Pi.basisFun K (Fin n) (e i) := by
      rw [Pi.basisFun_apply]
      rfl
    rw [iSup_congr (fun i => congrArg (fun v : Fin n → K => K ∙ v) (he i))]
    have he' : (⨆ i : Fin s, K ∙ (Pi.basisFun K (Fin n)) (e i)) =
        Submodule.span K (Set.range (fun i : Fin s => Pi.basisFun K (Fin n) (e i))) := by
      rw [← Submodule.span_iUnion,Set.iUnion_singleton_eq_range]
    have hli : LinearIndependent K (fun i : Fin s => Pi.basisFun K (Fin n) (e i)) :=
      (Pi.basisFun K (Fin n)).linearIndependent.comp e e.injective
    rw [he',finrank_span_eq_card hli]
    exact Fintype.card_fin _
  rw [hf,hm]
  omega

end PairFamily
end
end BDD.GeneralDegree.Multiway
