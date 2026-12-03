module

public import BDdGLeanFormalization.GeneralDegree.UnitWitness
public import BDdGLeanFormalization.GeneralDegree.UnitExtendedDual
public import BDdGLeanFormalization.GeneralDegree.OrdinaryRoot
import Mathlib.Tactic

/-! # Root witnesses on genuine tilted exterior subspaces -/

open Module exteriorPower exteriorPower.Hyperplane BDD.GeneralDegree.ExteriorOrbit

namespace BDD.GeneralDegree.UnitTransfer

@[expose] public section

universe u
variable {K H : Type u} [Field K] [CharZero K] [AddCommGroup H] [Module K H]
  [FiniteDimensional K H]

abbrev RootSlots (a b m : ℕ) := Fin a ⊕ Fin b ⊕ Fin m

def rootSlots {V : Type*} {a b m : ℕ} (it : Fin a → V) (ot : Fin b → V)
    (u : Fin m → V) : RootSlots a b m → V
  | .inl i => it i
  | .inr (.inl i) => ot i
  | .inr (.inr i) => u i

omit [CharZero K] [FiniteDimensional K H] in
theorem orbitSum_rootSlots {p a b m : ℕ} (X Y U : Submodule K (⋀[K]^p H))
    (g : RootSlots a b m → H ≃ₗ[K] H) :
    orbitSum (rootSlots (fun _ => X) (fun _ => Y) (fun _ => U)) g =
      ((⨆ i, moved X (g (.inl i))) ⊔ ⨆ i, moved Y (g (.inr (.inl i)))) ⊔
        ⨆ i, moved U (g (.inr (.inr i))) := by
  simp only [orbitSum, iSup_sum, rootSlots, sup_assoc]

omit [CharZero K] in
theorem rootLeftOrbit {k a b m r : ℕ} (X Y : Submodule K H)
    (hX : finrank K X = k+2) (hY : finrank K Y = k+1)
    (U : Submodule K (⋀[K]^(k+2) H)) (w : Witness (k+1) a b m r U) :
    ∃ g : RootSlots a b m → H ≃ₗ[K] H,
      r ≤ finrank K ↥(orbitSum (rootSlots (fun _ => wedgePiece X (k+1))
        (fun _ => wedgePiece Y (k+1)) (fun _ => U)) g) := by
  obtain ⟨T,C,g,ht,hc,hr⟩ := w
  choose t ht' using fun i => exists_equiv_map_plane X (T i) (hX.trans (ht i).symm)
  choose c hc' using fun i => exists_equiv_map_plane Y (C i) (hY.trans (hc i).symm)
  refine ⟨rootSlots t c g,?_⟩
  rw [orbitSum_rootSlots]
  have hT (i) : moved (wedgePiece X (k+1)) (t i) = wedgePiece (T i) (k+1) := by
    simp only [moved, RankCertificate.map_wedgePiece_equiv, ht']
  have hC (i) : moved (wedgePiece Y (k+1)) (c i) = wedgePiece (C i) (k+1) := by
    simp only [moved, RankCertificate.map_wedgePiece_equiv, hc']
  change r ≤ finrank K ↥(((⨆ i, moved (wedgePiece X (k+1)) (t i)) ⊔
    ⨆ i, moved (wedgePiece Y (k+1)) (c i)) ⊔ orbitSum (fun _ => U) g)
  rw [iSup_congr hT, iSup_congr hC]
  exact hr

omit [CharZero K] in
theorem rootRightOrbit {k l a b m r : ℕ}
    (vol : (⋀[K]^(finrank K H) H) ≃ₗ[K] K) (hd : (k+1)+(l+1) = finrank K H)
    (X Y : Submodule K H) (hX : finrank K X = k+2) (hY : finrank K Y = k+1)
    (W : Fin 3 → Submodule K H) (hW : ∀ i, finrank K (W i) = k+1)
    (w : Witness l b a m r
      ((⨆ i, wedgePiece (W i) k).map (complementDuality vol hd).toLinearMap)) :
    ∃ g : RootSlots a b m → H ≃ₗ[K] H,
      r ≤ finrank K ↥(orbitSum (rootSlots (fun _ => powerPiece X (k+1))
        (fun _ => wedgePiece Y k) (fun _ => ⨆ i, wedgePiece (W i) k)) g) := by
  let D := complementDuality vol hd
  let V : Submodule K (⋀[K]^(k+1) H) := ⨆ i, wedgePiece (W i) k
  obtain ⟨T,C,g,ht,hc,hr⟩ := w
  have hXA : finrank K X.dualAnnihilator = l := by
    have h := Subspace.finrank_add_finrank_dualAnnihilator_eq X
    omega
  have hYA : finrank K Y.dualAnnihilator = l+1 := by
    have h := Subspace.finrank_add_finrank_dualAnnihilator_eq Y
    omega
  choose x hx using fun i => exists_equiv_map_plane X.dualAnnihilator (C i) (hXA.trans (hc i).symm)
  choose y hy using fun i => exists_equiv_map_plane Y.dualAnnihilator (T i) (hYA.trans (ht i).symm)
  choose Xg hXg using fun i => contragredient_surjective (x i)
  choose Yg hYg using fun i => contragredient_surjective (y i)
  choose Ug hUg using fun i => contragredient_surjective (g i)
  let G : RootSlots a b m → H ≃ₗ[K] H := rootSlots Xg Yg Ug
  have h1 (i) : (moved (powerPiece X (k+1)) (Xg i)).map D.toLinearMap =
      wedgePiece (C i) l := by
    rw [moved, ExteriorSquare.powerPiece_map_linear]
    unfold D
    rw [map_cofactor_complementDuality vol hd _ (((Xg i).finrank_map_eq X).trans hX),
      annihilator_map_equiv, show (Xg i).symm.dualMap = x i from hXg i, hx i]
  have h2 (i) : (moved (wedgePiece Y k) (Yg i)).map D.toLinearMap = wedgePiece (T i) l := by
    rw [moved, RankCertificate.map_wedgePiece_equiv]
    unfold D
    rw [map_tangent_complementDuality vol hd _ (((Yg i).finrank_map_eq Y).trans hY),
      annihilator_map_equiv, show (Yg i).symm.dualMap = y i from hYg i, hy i]
  have h3 (i) : (moved V (Ug i)).map D.toLinearMap = moved (V.map D.toLinearMap) (g i) := by
    unfold V D
    simp only [moved,Submodule.map_iSup, RankCertificate.map_wedgePiece_equiv]
    apply iSup_congr
    intro t
    rw [map_tangent_complementDuality vol hd _ (((Ug i).finrank_map_eq _).trans (hW t)),
      map_tangent_complementDuality vol hd _ (hW t), annihilator_map_equiv,
      show (Ug i).symm.dualMap = g i from hUg i, RankCertificate.map_wedgePiece_equiv]
  refine ⟨G, ?_⟩
  rw [orbitSum_rootSlots, ← D.finrank_map_eq]
  change r ≤ finrank K ↥((((⨆ i, moved (powerPiece X (k+1)) (Xg i)) ⊔
    ⨆ i, moved (wedgePiece Y k) (Yg i)) ⊔ ⨆ i, moved V (Ug i)).map D.toLinearMap)
  have he : (((⨆ i, moved (powerPiece X (k+1)) (Xg i)) ⊔
      ⨆ i, moved (wedgePiece Y k) (Yg i)) ⊔ ⨆ i, moved V (Ug i)).map D.toLinearMap =
      (((⨆ i, wedgePiece (T i) l) ⊔ ⨆ i, wedgePiece (C i) l) ⊔
        orbitSum (fun _ => V.map D.toLinearMap) g) := by
    simp only [Submodule.map_sup,Submodule.map_iSup,h1,h2,h3, orbitSum]
    rw [sup_comm (⨆ i, wedgePiece (C i) l)]
  rwa [he]

omit [CharZero K] in
/-- Move the actual trace and image of a tilted or ordinary block together. -/
theorem leftTrace_prodMap {A B : Type u} [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] (S : Submodule K (A×B))
    (e : A ≃ₗ[K] A) (f : B ≃ₗ[K] B) :
    PureCone.leftTrace (S.map (e.prodCongr f).toLinearMap) =
      (PureCone.leftTrace S).map e.toLinearMap := by
  ext x
  simp only [PureCone.leftTrace, Submodule.mem_comap, Submodule.mem_map_equiv,
    LinearMap.inl_apply, LinearEquiv.prodCongr_symm, LinearEquiv.prodCongr_apply, map_zero]

omit [CharZero K] in
theorem rightTrace_prodMap {A B : Type u} [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] (S : Submodule K (A×B))
    (e : A ≃ₗ[K] A) (f : B ≃ₗ[K] B) :
    PureCone.rightTrace (S.map (e.prodCongr f).toLinearMap) =
      (PureCone.rightTrace S).map f.toLinearMap := by
  unfold PureCone.rightTrace
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  rfl

omit [CharZero K] [FiniteDimensional K H] in
theorem moved_join_iSup {k : ℕ} {I : Type*}
    (P : I → Submodule K ((⋀[K]^(k+1) H) × (⋀[K]^k H)))
    (g : I → H ≃ₗ[K] H) :
    (⨆ i, (P i).map ((extEquiv (k+1) (g i)).prodCongr (extEquiv k (g i))).toLinearMap).map (join k) =
      ⨆ i, moved ((P i).map (join k)) ((g i).prodCongr (LinearEquiv.refl K K)) := by
  rw [Submodule.map_iSup]
  exact iSup_congr fun i => (join_map_subspace (g i) k (P i)).symm

end
end BDD.GeneralDegree.UnitTransfer
