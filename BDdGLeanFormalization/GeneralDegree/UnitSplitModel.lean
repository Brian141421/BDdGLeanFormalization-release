module

public import BDdGLeanFormalization.GeneralDegree.UnitOrbitTransport
public import BDdGLeanFormalization.GeneralDegree.UnitMixedRank
import Mathlib.Tactic

/-! # Actual exterior product models for the three internal unit tags -/

open Module exteriorPower exteriorPower.Hyperplane
namespace BDD.GeneralDegree.UnitTransfer

@[expose] public section

universe u
variable {K H : Type u} [Field K] [CharZero K] [AddCommGroup H] [Module K H]
  [FiniteDimensional K H]

omit [CharZero K] in
theorem orbitRelated_place {q h : ℕ} (hd : finrank K H = q+h)
    (Q : Submodule K (⋀[K]^q H)) : OrbitRelated Q (place hd Q) :=
  ⟨_,rfl⟩

variable (K)

theorem tangent_template_raw (l j : ℕ) :
    OrbitRelated (⨆ i, wedgePiece ((extendedConfiguration K l j).planes i) (l+3))
      (templateAt K (l+4) (j+4) .tangent) := by
  rw [templateAt, dite_eq_left (show Available (l+4) (j+4) .tangent from ⟨by omega,by omega⟩)]
  exact orbitRelated_place (extendedConfiguration K l j).ambient _

theorem cone_template_raw (l j : ℕ) :
    OrbitRelated (⨆ i, wedgePiece ((extendedConfiguration K l j).planes i) (l+4))
      (templateAt K (l+5) (j+3) .cone) := by
  rw [templateAt, dite_eq_left (show Available (l+5) (j+3) .cone from ⟨by omega,by omega⟩)]
  exact orbitRelated_place ((extendedConfiguration K l j).ambient.trans (by omega)) _

theorem enhanced_template_raw (l j : ℕ) :
    OrbitRelated (extendedConfiguration K l j).enhanced
      (templateAt K (l+5) (j+4) .enhanced) := by
  rw [templateAt, dite_eq_left (show Available (l+5) (j+4) .enhanced from ⟨by omega,by omega⟩)]
  exact orbitRelated_place (by
    rw [Module.finrank_prod, Module.finrank_self, (extendedConfiguration K l j).ambient]
    omega) _

theorem orderCommonLine_enhanced (l j : ℕ) :
    OrbitRelated (extendedConfiguration K l j).addCommonLine.enhanced
      (extendedConfiguration K (l+1) j).enhanced := by
  refine ⟨(orderCommonLine (K := K) l j).prodCongr (LinearEquiv.refl K K), ?_⟩
  unfold Configuration.enhanced
  rw [Submodule.map_sup, Submodule.map_iSup, Submodule.map_span, Set.image_singleton]
  congr 1
  · apply iSup_congr
    intro i
    rw [RankCertificate.map_wedgePiece_equiv, ← Submodule.map_comp]
    change wedgePiece ((((extendedConfiguration K l j).addCommonLine).planes i).map
      ((LinearMap.inl K _ K).comp (orderCommonLine (K := K) l j).toLinearMap)) _ = _
    rw [Submodule.map_comp, orderCommonLine_planes]
  · rw [join_mapProd, map_zero, orderCommonLine_relation]

variable {K}

set_option maxHeartbeats 2200000

omit [CharZero K] [FiniteDimensional K H] in
theorem join_product_transport {V : Type u} [AddCommGroup V] [Module K V]
    (e : H ≃ₗ[K] V) (k : ℕ) (L : Submodule K (⋀[K]^(k+1) H)) (R : Submodule K (⋀[K]^k H)) :
    ((L.prod R).map (join k)).map
      (exteriorPower.map (k+1) (e.prodCongr (LinearEquiv.refl K K)).toLinearMap) =
    ((L.map (exteriorPower.map (k+1) e.toLinearMap)).prod
      (R.map (exteriorPower.map k e.toLinearMap))).map (join k) := by
  rw [join_map_subspace]
  congr 1
  ext ⟨x,y⟩
  rw [Submodule.mem_map_equiv]
  change ((extEquiv (k+1) e).symm x, (extEquiv k e).symm y) ∈ L.prod R ↔ _
  rw [Submodule.mem_prod, Submodule.mem_prod]
  change _ ↔ x ∈ L.map (extEquiv (k+1) e).toLinearMap ∧ y ∈ R.map (extEquiv k e).toLinearMap
  rw [Submodule.mem_map_equiv, Submodule.mem_map_equiv]

/-- The actual left and right exterior pieces of one unit slot. -/
structure UnitSplitModel (K H : Type u) [Field K] [CharZero K] [AddCommGroup H] [Module K H]
    (k h : ℕ) (tag : GroupTag) where
  left : Submodule K (⋀[K]^(k+2) H)
  right : Submodule K (⋀[K]^(k+1) H)
  parent : OrbitRelated (H := H × K) (p := k+2) ((left.prod right).map (join (H := H) (k+1))) (templateAt K (k+2) h tag)
  leftCone : tag = .tangent → OrbitRelated (H := H) (p := k+2) left (templateAt K (k+2) (h-1) .cone)
  leftZero : tag ≠ .tangent → left = ⊥
  rightRank : finrank K right = (removalProjection (k+2) h tag).right

private noncomputable def UnitSplitModel.transport {V : Type u} [AddCommGroup V] [Module K V]
    {k h : ℕ} {tag : GroupTag} (S : UnitSplitModel K H k h tag) (e : H ≃ₗ[K] V) :
    UnitSplitModel K V k h tag where
  left := S.left.map (exteriorPower.map (k+2) e.toLinearMap)
  right := S.right.map (exteriorPower.map (k+1) e.toLinearMap)
  parent := (OrbitRelated.symm ⟨_,join_product_transport e (k+1) S.left S.right⟩).trans S.parent
  leftCone ht := (OrbitRelated.symm ⟨e,rfl⟩).trans (S.leftCone ht)
  leftZero ht := by rw [S.leftZero ht, Submodule.map_bot]
  rightRank := (OrbitRelated.finrank_eq ⟨e,rfl⟩).symm.trans S.rightRank

/-- Cone units can be removed one height earlier than the other tags. -/
theorem unitConeSplitModel (k h : ℕ) (hk : 4 ≤ k) (hh : 3 ≤ h)
    (hd : finrank K H = k+1+h) : Nonempty (UnitSplitModel K H k h .cone) := by
  obtain ⟨l,rfl⟩ : ∃ l, k = l+4 := ⟨k-4,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ j, h = j+3 := ⟨h-3,by omega⟩
  let V := Coordinates K (Fin 8 → K) (l+j)
  let S := extendedConfiguration K l j
  let R : Submodule K (⋀[K]^(l+5) V) := ⨆ i, wedgePiece (S.planes i) (l+4)
  have hp : OrbitRelated (H := V × K) (V := ExteriorSquare.Coord K (l+6+(j+3))) (p := l+6) (((⊥ : Submodule K (⋀[K]^(l+6) V)).prod R).map (join (H := V) (l+5)))
    (templateAt K (l+6) (j+3) .cone) := by
    unfold R
    rw [← cone_common_line (l+4) S.planes (fun i => (S.degree i).le)]
    refine (OrbitRelated.trans ⟨orderCommonLine (K := K) l j, ?_⟩
      (cone_template_raw K (l+1) j))
    simp only [Submodule.map_iSup, RankCertificate.map_wedgePiece_equiv]
    exact iSup_congr fun i => congrArg (fun W => wedgePiece W (l+5))
      (orderCommonLine_planes (K := K) l j i)
  have M : UnitSplitModel K V (l+4) (j+3) .cone :=
    ⟨⊥,R,hp,fun h => (GroupTag.noConfusion h),fun _ => rfl,S.cone⟩
  exact ⟨M.transport (LinearEquiv.ofFinrankEq _ H (S.ambient.trans (by omega)))⟩

theorem unitSplitModel (k h : ℕ) (hk : 4 ≤ k) (hh : 4 ≤ h)
    (hd : finrank K H = k+1+h) (tag : GroupTag) :
    Nonempty (UnitSplitModel K H k h tag) := by
  obtain ⟨l,rfl⟩ : ∃ l, k = l+4 := ⟨k-4,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ j, h = j+4 := ⟨h-4,by omega⟩
  cases tag
  · let V := Coordinates K (Fin 8 → K) (l+1+j)
    let S := extendedConfiguration K (l+1) j
    let L : Submodule K (⋀[K]^(l+6) V) := ⨆ i, wedgePiece (S.planes i) (l+5)
    let R : Submodule K (⋀[K]^(l+5) V) := ⨆ i, wedgePiece (S.planes i) (l+4)
    have hp : OrbitRelated (H := V × K) (V := ExteriorSquare.Coord K (l+6+(j+4))) (p := l+6) ((L.prod R).map (join (H := V) (l+5)))
        (templateAt K (l+6) (j+4) .tangent) := by
      unfold L R
      rw [← tangent_common_line (l+4) S.planes]
      refine (OrbitRelated.trans ⟨orderCommonLine (K := K) (l+1) j, ?_⟩
        (tangent_template_raw K (l+2) j))
      simp only [Submodule.map_iSup, RankCertificate.map_wedgePiece_equiv]
      exact iSup_congr fun i => congrArg (fun W => wedgePiece W (l+5))
        (orderCommonLine_planes (K := K) (l+1) j i)
    have hr : finrank K R = (removalProjection (l+6) (j+4) .tangent).right := by
      change finrank K ↥(⨆ i, wedgePiece (S.planes i) (l+4)) = _
      rw [S.tangent]
      simp only [removalProjection,tangentSize]
      rw [Nat.mul_assoc]
      change 3*((l+5)*(j+4))+2 = 3*((l+5)*(j+4)+1)-1
      omega
    have M : UnitSplitModel K V (l+4) (j+4) .tangent :=
      ⟨L,R,hp,fun _ => cone_template_raw K (l+1) j,fun h => (h rfl).elim,hr⟩
    exact ⟨M.transport (LinearEquiv.ofFinrankEq _ H (S.ambient.trans (by omega)))⟩
  · exact unitConeSplitModel _ _ (by omega) (by omega) hd
  · let V := Coordinates K (Fin 8 → K) (l+j) × K
    let S := extendedConfiguration K l j
    let J : Submodule K (⋀[K]^(l+6) (V×K)) :=
      ((⊥ : Submodule K (⋀[K]^(l+6) V)).prod S.enhanced).map (join (H := V) (l+5))
    have he : OrbitRelated (H := V×K) (V := V×K) (p := l+6) S.addCommonLine.enhanced J :=
      ⟨exchangeLines (K := K) (H := Coordinates K (Fin 8 → K) (l+j)), S.enhanced_addCommonLine⟩
    have hc := orderCommonLine_enhanced K l j
    have hv := enhanced_template_raw K (l+1) j
    have hp : OrbitRelated (H := V×K) (V := ExteriorSquare.Coord K (l+6+(j+4))) (p := l+6)
        J (templateAt K (l+6) (j+4) .enhanced) :=
      he.symm.trans (hc.trans hv)
    have M : UnitSplitModel K V (l+4) (j+4) .enhanced :=
      ⟨⊥,S.enhanced,hp,fun h => (GroupTag.noConfusion h),fun _ => rfl,S.enhanced_finrank⟩
    exact ⟨M.transport (LinearEquiv.ofFinrankEq _ H (by
      rw [Module.finrank_prod, Module.finrank_self, S.ambient, hd]
      omega))⟩

end
end BDD.GeneralDegree.UnitTransfer
