module

public import BDdGLeanFormalization.GeneralDegree.SmallBlocks.QuarticRootModel
public import BDdGLeanFormalization.GeneralDegree.OrdinaryRoot
import Mathlib.Tactic

/-! # Shared slots for the normalized quartic root -/

open Module exteriorPower exteriorPower.Hyperplane ExteriorSquare BDD.GeneralDegree.ExteriorOrbit
namespace BDD.GeneralDegree.SmallBlocks

open UnitTransfer

@[expose] public section

universe w
variable {K H : Type w} [Field K] [AddCommGroup H] [Module K H] [FiniteDimensional K H]

abbrev QuarticSlots (a b : ℕ) (G : Type*) := Fin a ⊕ Fin b ⊕ G

def quarticSlots {G V : Type*} {a b : ℕ}
    (it : Fin a → V) (ot : Fin b → V) (marked : G → V) : QuarticSlots a b G → V :=
  Sum.elim it (Sum.elim ot marked)

omit [FiniteDimensional K H] in
theorem orbitSum_quarticSlots {p a b : ℕ} {G : Type*}
    (X Y : Submodule K (⋀[K]^p H)) (U : G → Submodule K (⋀[K]^p H))
    (g : QuarticSlots a b G → H ≃ₗ[K] H) :
    orbitSum (quarticSlots (fun _ => X) (fun _ => Y) U) g =
      ((⨆ i, moved X (g (.inl i))) ⊔ ⨆ i, moved Y (g (.inr (.inl i)))) ⊔
        ⨆ i, moved (U i) (g (.inr (.inr i))) := by
  simp only [orbitSum, iSup_sum, quarticSlots, Sum.elim_inl, Sum.elim_inr, sup_assoc]

theorem quartic_left_witness {a b target : ℕ} {G : Type*} (X Y : Submodule K H)
    (hX : finrank K X = 4) (hY : finrank K Y = 3)
    (U : G → Submodule K (⋀[K]^4 H)) (w : MixedOrbitWitness 3 a b target U) :
    ∃ g : QuarticSlots a b G → H ≃ₗ[K] H,
      target ≤ finrank K ↥(orbitSum (quarticSlots (fun _ => wedgePiece X 3)
        (fun _ => wedgePiece Y 3) U) g) := by
  obtain ⟨T,C,g,ht,hc,hr⟩ := w
  choose t ht' using fun i => exists_equiv_map_plane X (T i) (hX.trans (ht i).symm)
  choose c hc' using fun i => exists_equiv_map_plane Y (C i) (hY.trans (hc i).symm)
  refine ⟨quarticSlots t c g,?_⟩
  rw [orbitSum_quarticSlots]
  have hT (i) : moved (wedgePiece X 3) (t i) = wedgePiece (T i) 3 := by
    simp only [moved, RankCertificate.map_wedgePiece_equiv, ht']
  have hC (i) : moved (wedgePiece Y 3) (c i) = wedgePiece (C i) 3 := by
    simp only [moved, RankCertificate.map_wedgePiece_equiv, hc']
  change target ≤ finrank K ↥(((⨆ i, moved (wedgePiece X 3) (t i)) ⊔
    ⨆ i, moved (wedgePiece Y 3) (c i)) ⊔ orbitSum U g)
  rwa [iSup_congr hT, iSup_congr hC]

set_option maxHeartbeats 1200000 in
theorem quartic_right_witness {p a b target : ℕ} {G : Type*} {m : G → ℕ}
    (vol : (⋀[K]^(finrank K H) H) ≃ₗ[K] K) (hd : 3+(p+1) = finrank K H)
    (X Y : Submodule K H) (hX : finrank K X = 4) (hY : finrank K Y = 3)
    (W : (i : G) → Fin (m i) → Submodule K H) (hW : ∀ i j, finrank K (W i j) = 3)
    (w : MixedOrbitWitness p b a target
      (fun i => (⨆ j, wedgePiece (W i j) 2).map (complementDuality vol hd).toLinearMap)) :
    ∃ g : QuarticSlots a b G → H ≃ₗ[K] H,
      target ≤ finrank K ↥(orbitSum (quarticSlots (fun _ => powerPiece X 3)
        (fun _ => wedgePiece Y 2) (fun i => ⨆ j, wedgePiece (W i j) 2)) g) := by
  let D := complementDuality vol hd
  let V := fun i => ⨆ j, wedgePiece (W i j) 2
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
  have h1 (i) : (moved (powerPiece X 3) (Xg i)).map D.toLinearMap = wedgePiece (C i) p := by
    rw [moved, ExteriorSquare.powerPiece_map_linear]
    unfold D
    rw [map_cofactor_complementDuality vol hd _ (((Xg i).finrank_map_eq X).trans hX),
      annihilator_map_equiv, show (Xg i).symm.dualMap = x i from hXg i, hx i]
  have h2 (i) : (moved (wedgePiece Y 2) (Yg i)).map D.toLinearMap = wedgePiece (T i) p := by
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
  change target ≤ finrank K ↥((((⨆ i, moved (powerPiece X 3) (Xg i)) ⊔
    ⨆ i, moved (wedgePiece Y 2) (Yg i)) ⊔ ⨆ i, moved (V i) (Ug i)).map D.toLinearMap)
  have he : (((⨆ i, moved (powerPiece X 3) (Xg i)) ⊔ ⨆ i, moved (wedgePiece Y 2) (Yg i)) ⊔
      ⨆ i, moved (V i) (Ug i)).map D.toLinearMap =
      (((⨆ i, wedgePiece (T i) p) ⊔ ⨆ i, wedgePiece (C i) p) ⊔
        orbitSum (fun i => (V i).map D.toLinearMap) g) := by
    simp only [Submodule.map_sup,Submodule.map_iSup,h1,h2,h3,orbitSum]
    rw [sup_comm (⨆ i, wedgePiece (C i) p)]
  rwa [he]

set_option maxHeartbeats 1300000 in
theorem reconstruct_quartic_root {a b target : ℕ} {G : Type*} [Fintype G] {m : G → ℕ}
    (X Y : Submodule K H) (hX : finrank K X = 4) (hY : finrank K Y = 3)
    (B : (i : G) → QuarticRootBlock K H (m i))
    (g : QuarticSlots a b G → H ≃ₗ[K] H)
    (hr : target ≤ finrank K ↥(movedProductSum 4 3
      (quarticSlots (fun _ => (wedgePiece X 3).prod (powerPiece X 3))
        (fun _ => (wedgePiece Y 3).prod (wedgePiece Y 2)) (fun i => (B i).piece)) g)) :
    OrdinaryMixedRank K (H×K) 4 (a+b+∑ i, m i) 0 target := by
  let I := QuarticSlots a b G
  let P : I → Submodule K ((⋀[K]^4 H) × (⋀[K]^3 H)) :=
    quarticSlots (fun _ => (wedgePiece X 3).prod (powerPiece X 3))
      (fun _ => (wedgePiece Y 3).prod (wedgePiece Y 2)) (fun i => (B i).piece)
  let f (i : I) := (g i).prodCongr (LinearEquiv.refl K K)
  let T : Fin a ⊕ Fin b ⊕ (Σ i : G, Fin (m i)) → Submodule K (H×K)
    | .inl i => (X.map (LinearMap.inl K H K)).map (f (.inl i)).toLinearMap
    | .inr (.inl i) => (outside Y 0).map (f (.inr (.inl i))).toLinearMap
    | .inr (.inr ⟨i,j⟩) => ((B i).rootPlanes j).map (f (.inr (.inr i))).toLinearMap
  have hT (i) : finrank K (T i) = 4 := by
    rcases i with i|i|⟨i,j⟩
    · exact ((f (.inl i)).finrank_map_eq _).trans (OrdinaryBlock.finrank_parentPlane 2 .insideTangent hX)
    · exact ((f (.inr (.inl i))).finrank_map_eq _).trans (OrdinaryBlock.finrank_parentPlane 2 .outsideTangent hY)
    · exact ((f (.inr (.inr i))).finrank_map_eq _).trans ((B i).root_dim j)
  have hpIT (i : Fin a) :
      moved (H := H×K) (V := H×K) (p := 4) ((P (.inl i)).map (join (H := H) 3)) (f (.inl i)) = wedgePiece (T (.inl i)) 3 := by
    change moved (H := H×K) (V := H×K) (p := 4) (joinedProduct (p := 3) (wedgePiece X 3) (powerPiece X 3)) (f (.inl i)) = _
    rw [show joinedProduct (p := 3) (wedgePiece X 3) (powerPiece X 3) = _ from (ordinary_inside_template 3 X).symm]
    exact RankCertificate.map_wedgePiece_equiv _ _ _
  have hpOT (i : Fin b) :
      moved (H := H×K) (V := H×K) (p := 4) ((P (.inr (.inl i))).map (join (H := H) 3)) (f (.inr (.inl i))) =
        wedgePiece (T (.inr (.inl i))) 3 := by
    change moved (H := H×K) (V := H×K) (p := 4) (joinedProduct (p := 3) (wedgePiece Y 3) (wedgePiece Y 2)) (f (.inr (.inl i))) = _
    rw [show joinedProduct (p := 3) (wedgePiece Y 3) (wedgePiece Y 2) = _ from (ordinary_outside_template 2 Y).symm]
    exact RankCertificate.map_wedgePiece_equiv _ _ _
  have hpMarked (i : G) :
      moved (H := H×K) (V := H×K) (p := 4) ((P (.inr (.inr i))).map (join (H := H) 3)) (f (.inr (.inr i))) =
        ⨆ j, wedgePiece (T (.inr (.inr ⟨i,j⟩))) 3 := by
    change moved (H := H×K) (V := H×K) (p := 4) (((B i).piece).map (join (H := H) 3)) (f (.inr (.inr i))) = _
    rw [(B i).joined]
    simp only [moved,Submodule.map_iSup,RankCertificate.map_wedgePiece_equiv,T]
  have hgeom : (movedProductSum 4 3 P g).map (join (H := H) 3) = ⨆ i, wedgePiece (T i) 3 := by
    rw [joined_movedProductSum]
    change (⨆ i : Fin a ⊕ Fin b ⊕ G,
      moved (H := H×K) (V := H×K) (p := 4) ((P i).map (join (H := H) 3)) (f i)) = _
    simp only [iSup_sum, iSup_sigma]
    exact congrArg₂ (· ⊔ ·) (iSup_congr hpIT)
      (congrArg₂ (· ⊔ ·) (iSup_congr hpOT) (iSup_congr hpMarked))
  apply ordinaryMixedRank_of_families (k := 3) T (fun j : Fin 0 => j.elim0)
  · simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma, Nat.add_assoc]
  · exact Fintype.card_fin 0
  · exact hT
  · exact fun i => i.elim0
  · have he : (⨆ j : Fin 0, wedgePiece (j.elim0 : Submodule K (H×K)) 3) = ⊥ := iSup_of_empty _
    rw [he, sup_bot_eq, ← hgeom,
      ← (Submodule.equivMapOfInjective _ (join_injective _) _).finrank_eq]
    exact hr

end
end BDD.GeneralDegree.SmallBlocks
