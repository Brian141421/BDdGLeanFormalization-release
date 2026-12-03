module

public import BDdGLeanFormalization.GeneralDegree.FixedRectangular.RootModel
public import BDdGLeanFormalization.GeneralDegree.SmallBlocks.QuarticRootSlots
public import BDdGLeanFormalization.GeneralDegree.OrdinaryRoot
import Mathlib.Tactic

/-! # Shared slots for arbitrary fixed-block root degree -/

open Module exteriorPower exteriorPower.Hyperplane ExteriorSquare BDD.GeneralDegree.ExteriorOrbit
namespace BDD.GeneralDegree.FixedRectangular

open UnitTransfer SmallBlocks

@[expose] public section

universe w
variable {K H : Type w} [Field K] [AddCommGroup H] [Module K H] [FiniteDimensional K H]

theorem root_left_witness {k a b target : ℕ} {G : Type*} (X Y : Submodule K H)
    (hX : finrank K X = (k+3)) (hY : finrank K Y = (k+2))
    (U : G → Submodule K (⋀[K]^(k+3) H)) (w : MixedOrbitWitness (k+2) a b target U) :
    ∃ g : QuarticSlots a b G → H ≃ₗ[K] H,
      target ≤ finrank K ↥(orbitSum (quarticSlots (fun _ => wedgePiece X (k+2))
        (fun _ => wedgePiece Y (k+2)) U) g) := by
  obtain ⟨T,C,g,ht,hc,hr⟩ := w
  choose t ht' using fun i => exists_equiv_map_plane X (T i) (hX.trans (ht i).symm)
  choose c hc' using fun i => exists_equiv_map_plane Y (C i) (hY.trans (hc i).symm)
  refine ⟨quarticSlots t c g,?_⟩
  rw [orbitSum_quarticSlots]
  have hT (i) : moved (wedgePiece X (k+2)) (t i) = wedgePiece (T i) (k+2) := by
    simp only [moved, RankCertificate.map_wedgePiece_equiv, ht']
  have hC (i) : moved (wedgePiece Y (k+2)) (c i) = wedgePiece (C i) (k+2) := by
    simp only [moved, RankCertificate.map_wedgePiece_equiv, hc']
  change target ≤ finrank K ↥(((⨆ i, moved (wedgePiece X (k+2)) (t i)) ⊔
    ⨆ i, moved (wedgePiece Y (k+2)) (c i)) ⊔ orbitSum U g)
  rwa [iSup_congr hT, iSup_congr hC]

set_option maxHeartbeats 1200000 in
theorem root_right_witness {k p a b target : ℕ} {G : Type*} {m : G → ℕ}
    (vol : (⋀[K]^(finrank K H) H) ≃ₗ[K] K) (hd : (k+2)+(p+1) = finrank K H)
    (X Y : Submodule K H) (hX : finrank K X = (k+3)) (hY : finrank K Y = (k+2))
    (W : (i : G) → Fin (m i) → Submodule K H) (hW : ∀ i j, finrank K (W i j) = (k+2))
    (w : MixedOrbitWitness p b a target
      (fun i => (⨆ j, wedgePiece (W i j) (k+1)).map (complementDuality vol hd).toLinearMap)) :
    ∃ g : QuarticSlots a b G → H ≃ₗ[K] H,
      target ≤ finrank K ↥(orbitSum (quarticSlots (fun _ => powerPiece X (k+2))
        (fun _ => wedgePiece Y (k+1)) (fun i => ⨆ j, wedgePiece (W i j) (k+1))) g) := by
  let D := complementDuality vol hd
  let V := fun i => ⨆ j, wedgePiece (W i j) (k+1)
  obtain ⟨T,C,g,ht,hc,hr⟩ := w
  have hXA : finrank K X.dualAnnihilator = p := by
    have h := Subspace.finrank_add_finrank_dualAnnihilator_eq X
    omega
  have hYA : finrank K Y.dualAnnihilator = p+1 := by
    have h := Subspace.finrank_add_finrank_dualAnnihilator_eq Y
    omega
  choose x hx using fun i => exists_equiv_map_plane X.dualAnnihilator (C i) (hXA.trans (hc i).symm)
  choose y hy using fun i => exists_equiv_map_plane Y.dualAnnihilator (T i) (hYA.trans (ht i).symm)
  choose Xg hXg using fun i => contragredient_surjective (x i)
  choose Yg hYg using fun i => contragredient_surjective (y i)
  choose Ug hUg using fun i => contragredient_surjective (g i)
  let g' : QuarticSlots a b G → H ≃ₗ[K] H := quarticSlots Xg Yg Ug
  have h1 (i) : (moved (powerPiece X (k+2)) (Xg i)).map D.toLinearMap = wedgePiece (C i) p := by
    rw [moved, ExteriorSquare.powerPiece_map_linear]
    unfold D
    rw [map_cofactor_complementDuality vol hd _ (((Xg i).finrank_map_eq X).trans hX),
      annihilator_map_equiv, show (Xg i).symm.dualMap = x i from hXg i, hx i]
  have h2 (i) : (moved (wedgePiece Y (k+1)) (Yg i)).map D.toLinearMap = wedgePiece (T i) p := by
    rw [moved, RankCertificate.map_wedgePiece_equiv]
    unfold D
    rw [map_tangent_complementDuality vol hd _ (((Yg i).finrank_map_eq Y).trans hY),
      annihilator_map_equiv, show (Yg i).symm.dualMap = y i from hYg i, hy i]
  have h3 (i) : (moved (V i) (Ug i)).map D.toLinearMap = moved ((V i).map D.toLinearMap) (g i) := by
    unfold V D
    simp only [moved,Submodule.map_iSup, RankCertificate.map_wedgePiece_equiv]
    apply iSup_congr
    intro j
    rw [map_tangent_complementDuality vol hd _ (((Ug i).finrank_map_eq _).trans (hW i j)),
      map_tangent_complementDuality vol hd _ (hW i j), annihilator_map_equiv,
      show (Ug i).symm.dualMap = g i from hUg i, RankCertificate.map_wedgePiece_equiv]
  refine ⟨g', ?_⟩
  rw [orbitSum_quarticSlots, ← D.finrank_map_eq]
  change target ≤ finrank K ↥((((⨆ i, moved (powerPiece X (k+2)) (Xg i)) ⊔
    ⨆ i, moved (wedgePiece Y (k+1)) (Yg i)) ⊔ ⨆ i, moved (V i) (Ug i)).map D.toLinearMap)
  have he : (((⨆ i, moved (powerPiece X (k+2)) (Xg i)) ⊔ ⨆ i, moved (wedgePiece Y (k+1)) (Yg i)) ⊔
      ⨆ i, moved (V i) (Ug i)).map D.toLinearMap =
      (((⨆ i, wedgePiece (T i) p) ⊔ ⨆ i, wedgePiece (C i) p) ⊔
        orbitSum (fun i => (V i).map D.toLinearMap) g) := by
    simp only [Submodule.map_sup,Submodule.map_iSup,h1,h2,h3,orbitSum]
    rw [sup_comm (⨆ i, wedgePiece (C i) p)]
  rwa [he]

set_option maxHeartbeats 1300000 in
theorem reconstruct_fixed_root {k a b target : ℕ} {G : Type*} [Fintype G] {m : G → ℕ}
    (X Y : Submodule K H) (hX : finrank K X = (k+3)) (hY : finrank K Y = (k+2))
    (B : (i : G) → RootBlock K H k (m i))
    (g : QuarticSlots a b G → H ≃ₗ[K] H)
    (hr : target ≤ finrank K ↥(movedProductSum (k+3) (k+2)
      (quarticSlots (fun _ => (wedgePiece X (k+2)).prod (powerPiece X (k+2)))
        (fun _ => (wedgePiece Y (k+2)).prod (wedgePiece Y (k+1))) (fun i => (B i).piece)) g)) :
    OrdinaryMixedRank K (H×K) (k+3) (a+b+∑ i, m i) 0 target := by
  let I := QuarticSlots a b G
  let P : I → Submodule K ((⋀[K]^(k+3) H) × (⋀[K]^(k+2) H)) :=
    quarticSlots (fun _ => (wedgePiece X (k+2)).prod (powerPiece X (k+2)))
      (fun _ => (wedgePiece Y (k+2)).prod (wedgePiece Y (k+1))) (fun i => (B i).piece)
  let f (i : I) := (g i).prodCongr (LinearEquiv.refl K K)
  let T : Fin a ⊕ Fin b ⊕ (Σ i : G, Fin (m i)) → Submodule K (H×K)
    | .inl i => (X.map (LinearMap.inl K H K)).map (f (.inl i)).toLinearMap
    | .inr (.inl i) => (outside Y 0).map (f (.inr (.inl i))).toLinearMap
    | .inr (.inr ⟨i,j⟩) => ((B i).rootPlanes j).map (f (.inr (.inr i))).toLinearMap
  have hT (i) : finrank K (T i) = (k+3) := by
    rcases i with i|i|⟨i,j⟩
    · exact ((f (.inl i)).finrank_map_eq _).trans (OrdinaryBlock.finrank_parentPlane (k+1) .insideTangent hX)
    · exact ((f (.inr (.inl i))).finrank_map_eq _).trans (OrdinaryBlock.finrank_parentPlane (k+1) .outsideTangent hY)
    · exact ((f (.inr (.inr i))).finrank_map_eq _).trans ((B i).root_dim j)
  have hpIT (i : Fin a) :
      moved (H := H×K) (V := H×K) (p := (k+3)) ((P (.inl i)).map (join (H := H) (k+2))) (f (.inl i)) = wedgePiece (T (.inl i)) (k+2) := by
    change moved (H := H×K) (V := H×K) (p := (k+3)) (joinedProduct (p := (k+2)) (wedgePiece X (k+2)) (powerPiece X (k+2))) (f (.inl i)) = _
    rw [show joinedProduct (p := (k+2)) (wedgePiece X (k+2)) (powerPiece X (k+2)) = _ from (ordinary_inside_template (k+2) X).symm]
    exact RankCertificate.map_wedgePiece_equiv _ _ _
  have hpOT (i : Fin b) :
      moved (H := H×K) (V := H×K) (p := (k+3)) ((P (.inr (.inl i))).map (join (H := H) (k+2))) (f (.inr (.inl i))) =
        wedgePiece (T (.inr (.inl i))) (k+2) := by
    change moved (H := H×K) (V := H×K) (p := (k+3)) (joinedProduct (p := (k+2)) (wedgePiece Y (k+2)) (wedgePiece Y (k+1))) (f (.inr (.inl i))) = _
    rw [show joinedProduct (p := (k+2)) (wedgePiece Y (k+2)) (wedgePiece Y (k+1)) = _ from (ordinary_outside_template (k+1) Y).symm]
    exact RankCertificate.map_wedgePiece_equiv _ _ _
  have hpMarked (i : G) :
      moved (H := H×K) (V := H×K) (p := (k+3)) ((P (.inr (.inr i))).map (join (H := H) (k+2))) (f (.inr (.inr i))) =
        ⨆ j, wedgePiece (T (.inr (.inr ⟨i,j⟩))) (k+2) := by
    change moved (H := H×K) (V := H×K) (p := (k+3)) (((B i).piece).map (join (H := H) (k+2))) (f (.inr (.inr i))) = _
    rw [(B i).joined]
    simp only [moved,Submodule.map_iSup,RankCertificate.map_wedgePiece_equiv,T]
  have hgeom : (movedProductSum (k+3) (k+2) P g).map (join (H := H) (k+2)) = ⨆ i, wedgePiece (T i) (k+2) := by
    rw [joined_movedProductSum]
    change (⨆ i : Fin a ⊕ Fin b ⊕ G,
      moved (H := H×K) (V := H×K) (p := (k+3)) ((P i).map (join (H := H) (k+2))) (f i)) = _
    simp only [iSup_sum, iSup_sigma]
    exact congrArg₂ (· ⊔ ·) (iSup_congr hpIT)
      (congrArg₂ (· ⊔ ·) (iSup_congr hpOT) (iSup_congr hpMarked))
  apply ordinaryMixedRank_of_families (k := (k+2)) T (fun j : Fin 0 => j.elim0)
  · simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma, Nat.add_assoc]
  · exact Fintype.card_fin 0
  · exact hT
  · exact fun i => i.elim0
  · have he : (⨆ j : Fin 0, wedgePiece (j.elim0 : Submodule K (H×K)) (k+2)) = ⊥ := iSup_of_empty _
    rw [he, sup_bot_eq, ← hgeom,
      ← (Submodule.equivMapOfInjective _ (join_injective _) _).finrank_eq]
    exact hr

end
end BDD.GeneralDegree.FixedRectangular
