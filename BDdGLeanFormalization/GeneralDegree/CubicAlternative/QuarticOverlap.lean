module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.QuarticRightReplay
import Mathlib.Tactic

open Module exteriorPower exteriorPower.Hyperplane ExteriorSquare

namespace BDD.GeneralDegree.CubicAlternative

open ExteriorOrbit UnitTransfer SmallBlocks

@[expose] public section

universe u

private theorem anchored_orbit_split {K H : Type u} [Field K]
    [AddCommGroup H] [Module K H] {I : Type*} {p : ℕ}
    (A : Submodule K (⋀[K]^p H)) (Q : I → Submodule K (⋀[K]^p H))
    (g : Unit ⊕ I → H ≃ₗ[K] H) :
    orbitSum (Sum.elim (fun _ : Unit => A) Q) g =
      moved A (g (.inl ())) ⊔ orbitSum Q (fun i => g (.inr i)) := by
  rw [orbitSum,iSup_sum]
  change ((⨆ i : Unit, moved A (g (.inl i))) ⊔ orbitSum Q (fun i => g (.inr i))) = _
  rw [iSup_unique]

private theorem anchored_orbit_bound {K H : Type u} [Field K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H] {I : Type*} {p r : ℕ}
    (A : Submodule K (⋀[K]^p H)) (Q : I → Submodule K (⋀[K]^p H))
    (g : Unit ⊕ I → H ≃ₗ[K] H)
    (rank : r ≤ finrank K (orbitSum (Sum.elim (fun _ : Unit => A) Q) g)) :
    r ≤ finrank K ↥(A ⊔ orbitSum Q (fun i => (g (.inr i)).trans (g (.inl ())).symm)) := by
  let e := (g (.inl ())).symm
  let B := orbitSum (Sum.elim (fun _ : Unit => A) Q) g
  have preserve : finrank K (B.map (exteriorPower.map p e.toLinearMap)) = finrank K B :=
    (extEquiv p e).finrank_map_eq B
  change finrank K ((orbitSum (Sum.elim (fun _ : Unit => A) Q) g).map
    (exteriorPower.map p e.toLinearMap)) = finrank K B at preserve
  rw [anchored_orbit_split,Submodule.map_sup] at preserve
  have hA : (moved A (g (.inl ()))).map (exteriorPower.map p e.toLinearMap) = A :=
    (Submodule.map_symm_eq_iff (extEquiv p (g (.inl ())))).mpr rfl
  have hQ : (orbitSum Q (fun i => g (.inr i))).map (exteriorPower.map p e.toLinearMap) =
      orbitSum Q (fun i => (g (.inr i)).trans e) := by
    rw [orbitSum,Submodule.map_iSup,orbitSum]
    exact iSup_congr fun _ => exterior_submodule_map_trans _ _ _
  rw [hA,hQ] at preserve
  rw [preserve]
  exact rank

/-- Two exterior rank conditions with fixed backgrounds can use the
same placements. The extra slot is moved once and normalized
simultaneously in both degrees. -/
theorem exists_simultaneous_with_background {K H : Type u} [Field K] [Infinite K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H] {I : Type*} [Fintype I] {p q l r : ℕ}
    (A : Submodule K (⋀[K]^p H)) (B : Submodule K (⋀[K]^q H))
    (Q : I → Submodule K (⋀[K]^p H)) (R : I → Submodule K (⋀[K]^q H))
    (hl : ∃ g, l ≤ finrank K ↥(A ⊔ orbitSum Q g))
    (hr : ∃ g, r ≤ finrank K ↥(B ⊔ orbitSum R g)) :
    ∃ g, l ≤ finrank K ↥(A ⊔ orbitSum Q g) ∧ r ≤ finrank K ↥(B ⊔ orbitSum R g) := by
  have augment {d n : ℕ} (C : Submodule K (⋀[K]^d H))
      (W : I → Submodule K (⋀[K]^d H)) (h : ∃ g, n ≤ finrank K ↥(C ⊔ orbitSum W g)) :
      ∃ g, n ≤ finrank K (orbitSum (Sum.elim (fun _ : Unit => C) W) g) := by
    obtain ⟨g,hg⟩ := h
    let G : Unit ⊕ I → H ≃ₗ[K] H := Sum.elim (fun _ => LinearEquiv.refl K H) g
    refine ⟨G,?_⟩
    rw [anchored_orbit_split]
    have hC : moved C (G (.inl ())) = C := by
      change C.map (exteriorPower.map d LinearMap.id) = C
      rw [exteriorPower.map_id,Submodule.map_id]
    rwa [hC]
  obtain ⟨g,gl,gr⟩ := exists_simultaneous (finBasis K H) _ _ (augment A Q hl) (augment B R hr)
  exact ⟨_,anchored_orbit_bound A Q g gl,anchored_orbit_bound B R g gr⟩

set_option maxHeartbeats 850000 in
/-- The same four-plane slots realize the quartic tangent rank and
the cubic rank modulo a fixed background. -/
theorem quartic_cubic_proxy_simultaneous {K H : Type u} [Field K] [Infinite K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H] {I : Type*} [Fintype I] {l r : ℕ}
    (dim : 4 ≤ finrank K H) (B : Submodule K (⋀[K]^3 H))
    (quartic : ∃ T : I → Submodule K H, (∀ i, finrank K (T i) = 4) ∧
      l ≤ finrank K ↥(⨆ i, wedgePiece (T i) 3))
    (cubic : ∃ T : I → Submodule K H, (∀ i, finrank K (T i) = 4) ∧
      r ≤ finrank K ↥(B ⊔ ⨆ i, powerPiece (T i) 3)) :
    ∃ T : I → Submodule K H, (∀ i, finrank K (T i) = 4) ∧
      l ≤ finrank K ↥(⨆ i, wedgePiece (T i) 3) ∧
      r ≤ finrank K ↥(B ⊔ ⨆ i, powerPiece (T i) 3) := by
  obtain ⟨V,hV⟩ := plane_of_dimension (K := K) (H := H) 4 dim
  let Q : I → Submodule K (⋀[K]^4 H) := fun _ => wedgePiece V 3
  let R : I → Submodule K (⋀[K]^3 H) := fun _ => powerPiece V 3
  have qEq (g : I → H ≃ₗ[K] H) :
      orbitSum Q g = ⨆ i, wedgePiece (V.map (g i).toLinearMap) 3 := by
    exact iSup_congr fun i => RankCertificate.map_wedgePiece_equiv (g i) V 3
  have rEq (g : I → H ≃ₗ[K] H) :
      orbitSum R g = ⨆ i, powerPiece (V.map (g i).toLinearMap) 3 := by
    exact iSup_congr fun i => powerPiece_map_linear (g i).toLinearMap V 3
  have hL : ∃ g, l ≤ finrank K ↥((⊥ : Submodule K (⋀[K]^4 H)) ⊔ orbitSum Q g) := by
    obtain ⟨T,dimT,rank⟩ := quartic
    choose g hg using fun i => exists_equiv_map_plane V (T i) (hV.trans (dimT i).symm)
    exact ⟨g,by rwa [bot_sup_eq,qEq,iSup_congr (fun i => congrArg (fun U => wedgePiece U 3) (hg i))]⟩
  have hR : ∃ g, r ≤ finrank K ↥(B ⊔ orbitSum R g) := by
    obtain ⟨T,dimT,rank⟩ := cubic
    choose g hg using fun i => exists_equiv_map_plane V (T i) (hV.trans (dimT i).symm)
    exact ⟨g,by rwa [rEq,iSup_congr (fun i => congrArg (fun U => powerPiece U 3) (hg i))]⟩
  obtain ⟨g,gL,gR⟩ := exists_simultaneous_with_background ⊥ B Q R hL hR
  rw [bot_sup_eq,qEq] at gL
  rw [rEq] at gR
  exact ⟨fun i => V.map (g i).toLinearMap,fun i => ((g i).finrank_map_eq _).trans hV,gL,gR⟩

/-- The common-line block contributes precisely to the cubic trace of
the inside quartic proxy tangents. -/
theorem quartic_common_line_rank {K H : Type u} [Field K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H] {I : Type*}
    (T : I → Submodule K H) (B : Submodule K (⋀[K]^3 H)) :
    finrank K ↥((⨆ i, wedgePiece ((T i).map (LinearMap.inl K H K)) 3) ⊔
      (((⊥ : Submodule K (⋀[K]^4 H)).prod B).map (join (H := H) 3))) =
    finrank K ↥(⨆ i, wedgePiece (T i) 3) + finrank K ↥((⨆ i, powerPiece (T i) 3) ⊔ B) := by
  let L : Submodule K (⋀[K]^4 H) := ⨆ i, wedgePiece (T i) 3
  let R : Submodule K (⋀[K]^3 H) := ⨆ i, powerPiece (T i) 3
  have he : (⨆ i, wedgePiece ((T i).map (LinearMap.inl K H K)) 3) = (L.prod R).map (join 3) := by
    rw [iSup_congr (fun i => ordinary_inside_template 3 (T i)),← Submodule.map_iSup,iSup_prod_eq]
  rw [he,← Submodule.map_sup,Submodule.prod_sup_prod,sup_bot_eq]
  rw [← (Submodule.equivMapOfInjective _ (join_injective 3) _).finrank_eq,
    PureCone.finrank_trace,PureCone.leftTrace,PureCone.rightTrace,
    Submodule.prod_comap_inl,Submodule.prod_map_snd]

private theorem inside_power_as_product {K H : Type u} [Field K]
    [AddCommGroup H] [Module K H] (k : ℕ) (T : Submodule K H) :
    powerPiece (T.map (LinearMap.inl K H K)) (k+1) =
      ((powerPiece T (k+1)).prod (⊥ : Submodule K (⋀[K]^k H))).map (join k) := by
  let f := LinearMap.inl K H K
  let F := LinearMap.inl K (⋀[K]^(k+1) H) (⋀[K]^k H)
  have he : (join (H := H) k).comp F = exteriorPower.map (k+1) f := by simp [join,F,f]
  change powerPiece (T.map f) (k+1) = ((powerPiece T (k+1)).prod ⊥).map (join k)
  rw [← Submodule.map_inl,← Submodule.map_comp,he,powerPiece_map_linear]

private theorem join_product_rank {K H : Type u} [Field K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H] (k : ℕ)
    (L : Submodule K (⋀[K]^(k+1) H)) (R : Submodule K (⋀[K]^k H)) :
    finrank K ↥((L.prod R).map (join k)) = finrank K L + finrank K R := by
  rw [← (Submodule.equivMapOfInjective _ (join_injective k) _).finrank_eq,
    PureCone.finrank_trace,PureCone.leftTrace,PureCone.rightTrace,
    Submodule.prod_comap_inl,Submodule.prod_map_snd]

set_option maxHeartbeats 1300000 in
/-- The two common coordinates produce four disjoint grades. The same
cubic overlap occurs once for each common coordinate. -/
theorem quartic_two_common_lines_rank {K H : Type u} [Field K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H] {I J : Type*}
    (X : I → Submodule K H) (hx : ∀ i, finrank K (X i) ≤ 2)
    (T : J → Submodule K H) :
    let f := LinearMap.inl K H K
    let g := LinearMap.inl K (H × K) K
    let A := ⨆ j, wedgePiece (T j) 3
    let B := ⨆ j, powerPiece (T j) 3
    let C := ⨆ i, wedgePiece (X i) 2
    let D := ⨆ i, wedgePiece (X i) 1
    finrank K ↥((⨆ i, wedgePiece (outside (outside (X i) 0) 0) 3) ⊔
      ⨆ j, wedgePiece (((T j).map f).map g) 3) =
      finrank K A + 2*finrank K ↥(C ⊔ B) + finrank K D := by
  let f := LinearMap.inl K H K
  let g := LinearMap.inl K (H × K) K
  let A : Submodule K (⋀[K]^4 H) := ⨆ j, wedgePiece (T j) 3
  let B : Submodule K (⋀[K]^3 H) := ⨆ j, powerPiece (T j) 3
  let C : Submodule K (⋀[K]^3 H) := ⨆ i, wedgePiece (X i) 2
  let D : Submodule K (⋀[K]^2 H) := ⨆ i, wedgePiece (X i) 1
  let LM := (⨆ i, wedgePiece (outside (X i) 0) 3)
  let RM := (⨆ i, wedgePiece (outside (X i) 0) 2)
  let LT := (⨆ j, wedgePiece ((T j).map f) 3)
  let RT := (⨆ j, powerPiece ((T j).map f) 3)
  have em : (⨆ i, wedgePiece (outside (outside (X i) 0) 0) 3) =
      (LM.prod RM).map (join (H := H × K) 3) := by
    rw [iSup_congr (fun i => ordinary_outside_template 2 (outside (X i) 0)),
      ← Submodule.map_iSup,iSup_prod_eq]
  have et : (⨆ j, wedgePiece (((T j).map f).map g) 3) =
      (LT.prod RT).map (join (H := H × K) 3) := by
    rw [iSup_congr (fun j => ordinary_inside_template 3 ((T j).map f)),
      ← Submodule.map_iSup,iSup_prod_eq]
  have hLM : LM = ((⊥ : Submodule K (⋀[K]^4 H)).prod C).map (join 3) := by
    change (⨆ i, wedgePiece (outside (X i) 0) 3) = _
    rw [iSup_congr (fun i => ordinary_outside_cone_template 2 (X i) (by have := hx i; omega)),
      ← Submodule.map_iSup,iSup_prod_eq]
    simp only [iSup_bot]
    rfl
  have hRM : RM = (C.prod D).map (join 2) := by
    change (⨆ i, wedgePiece (outside (X i) 0) 2) = _
    rw [iSup_congr (fun i => ordinary_outside_template 1 (X i)),
      ← Submodule.map_iSup,iSup_prod_eq]
  have hLT : LT = (A.prod B).map (join 3) := by
    change (⨆ j, wedgePiece ((T j).map f) 3) = _
    rw [iSup_congr (fun j => ordinary_inside_template 3 (T j)),
      ← Submodule.map_iSup,iSup_prod_eq]
  have hRT : RT = (B.prod (⊥ : Submodule K (⋀[K]^2 H))).map (join 2) := by
    change (⨆ j, powerPiece ((T j).map f) 3) = _
    rw [iSup_congr (fun j => inside_power_as_product 2 (T j)),
      ← Submodule.map_iSup,iSup_prod_eq,iSup_bot]
  change _ = finrank K A + 2*finrank K ↥(C ⊔ B) + finrank K D
  rw [em,et,← Submodule.map_sup,Submodule.prod_sup_prod,join_product_rank,
    hLM,hRM,hLT,hRT,← Submodule.map_sup,← Submodule.map_sup,Submodule.prod_sup_prod,
    Submodule.prod_sup_prod,bot_sup_eq,sup_bot_eq,join_product_rank,join_product_rank]
  change (finrank K A + finrank K ↥(C ⊔ B)) + (finrank K ↥(C ⊔ B) + finrank K D) =
    finrank K A + 2*finrank K ↥(C ⊔ B) + finrank K D
  omega

end
end BDD.GeneralDegree.CubicAlternative
