module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.OrdinaryCubic
public import BDdGLeanFormalization.GeneralDegree.Multiway.SplitAssembly
import Mathlib.Tactic

open Module exteriorPower ExteriorSquare

namespace BDD.GeneralDegree.CubicAlternative

open SmallBlocks UnitTransfer ExteriorOrbit Multiway

@[expose] public section

universe u
variable {K H : Type u} {G : Type*} [Field K] [AddCommGroup H] [Module K H] [FiniteDimensional K H]

/-- Transport an actual cubic background witness to the internal right
slots at height three. Marked slots can move independently before dualizing. -/
theorem dual_cubic_right_moved_family {k a b α β r : ℕ}
    (hn : finrank K H = k+4)
    (X Y Z : Submodule K H) (hX : finrank K X = k+2) (hY : finrank K Y = k+1)
    (hZ : finrank K Z = k)
    (R : G → Submodule K (⋀[K]^(k+1) H))
    (vol : (⋀[K]^(finrank K H) H) ≃ₗ[K] K) (hd : (k+1)+3 = finrank K H)
    (h : ∃ g : G → H ≃ₗ[K] H, CubicMixedRank
      ((orbitSum R g).map (complementDuality vol hd).toLinearMap) (a-α) α (b-β) r) :
    ∃ g : SplitSlots a b α β G → H ≃ₗ[K] H,
      min ((finrank K H).choose 3) (r+β) ≤ finrank K ↥(orbitSum
        (splitSlots (fun _ => powerPiece X (k+1)) (fun _ => wedgePiece Y k)
          (fun _ => powerPiece Y (k+1)) (fun _ => wedgePiece Z k) R) g) := by
  obtain ⟨marked, h⟩ := h
  let D := complementDuality vol hd
  obtain ⟨T,C,B,hT,hC,hB,hr⟩ := (cubicMixedRank_iff_planes_with_background _).mp h
  let Q := (orbitSum R marked).map D.toLinearMap
  let P := Q ⊔ (((⨆ i, wedgePiece (T i) 2) ⊔ (⨆ i, wedgePiece (C i) 2)) ⊔
    ⨆ i, powerPiece (B i) 3)
  have hP : r ≤ finrank K P := hr
  have hdual := Subspace.dual_finrank_eq (K := K) (V := H)
  obtain ⟨W,hW,hw⟩ := radial_padding (by omega : 3 ≤ finrank K (Dual K H)) P β
  rw [exteriorPower.finrank_eq,hdual] at hw
  have hdim (S : Submodule K (Dual K H)) : finrank K S.dualCoannihilator = k+4-finrank K S := by
    have he := Subspace.finrank_add_finrank_dualCoannihilator_eq S
    omega
  choose gx hgx using fun i => exists_equiv_map_plane X (C i).dualCoannihilator
    (by rw [hX,hdim,hC]; omega)
  choose gt hgt using fun i => exists_equiv_map_plane Y (T i).dualCoannihilator
    (by rw [hY,hdim,hT]; omega)
  choose gr hgr using fun i => exists_equiv_map_plane Y (W i).dualCoannihilator
    (by rw [hY,hdim,hW]; omega)
  choose gb hgb using fun i => exists_equiv_map_plane Z (B i).dualCoannihilator
    (by rw [hZ,hdim,hB]; omega)
  let g : SplitSlots a b α β G → H ≃ₗ[K] H := splitSlots gx gt gr gb marked
  refine ⟨g,?_⟩
  let S := orbitSum (splitSlots (a := a) (b := b) (α := α) (β := β)
    (fun _ => powerPiece X (k+1)) (fun _ => wedgePiece Y k) (fun _ => powerPiece Y (k+1))
    (fun _ => wedgePiece Z k) R) g
  have eC (i) : (moved (powerPiece X (k+1)) (gx i)).map D.toLinearMap = wedgePiece (C i) 2 := by
    unfold moved
    rw [powerPiece_map_linear,hgx]
    change (powerPiece (C i).dualCoannihilator (k+1)).map (complementDuality vol hd).toLinearMap = _
    rw [map_cofactor_complementDuality vol hd _ (by rw [hdim,hC]; omega),
      Subspace.dualCoannihilator_dualAnnihilator_eq]
  have eT (i) : (moved (wedgePiece Y k) (gt i)).map D.toLinearMap = wedgePiece (T i) 2 := by
    unfold moved
    rw [RankCertificate.map_wedgePiece_equiv,hgt]
    change (wedgePiece (T i).dualCoannihilator k).map (complementDuality vol hd).toLinearMap = _
    rw [map_tangent_complementDuality vol hd _ (by rw [hdim,hT]; omega),
      Subspace.dualCoannihilator_dualAnnihilator_eq]
  have eW (i) : (moved (powerPiece Y (k+1)) (gr i)).map D.toLinearMap = powerPiece (W i) 3 := by
    unfold moved
    rw [powerPiece_map_linear,hgr]
    change (powerPiece (W i).dualCoannihilator (k+1)).map (complementDuality vol hd).toLinearMap = _
    rw [map_radial_complementDuality vol hd _ (by rw [hdim,hW]; omega),
      Subspace.dualCoannihilator_dualAnnihilator_eq]
  have eB (i) : (moved (wedgePiece Z k) (gb i)).map D.toLinearMap = powerPiece (B i) 3 := by
    unfold moved
    rw [RankCertificate.map_wedgePiece_equiv,hgb]
    change (wedgePiece (B i).dualCoannihilator k).map (complementDuality vol hd).toLinearMap = _
    rw [map_cone_complementDuality vol hd _ (by rw [hdim,hB]; omega),
      Subspace.dualCoannihilator_dualAnnihilator_eq]
  have he : S.map D.toLinearMap = P ⊔ ⨆ i, powerPiece (W i) 3 := by
    dsimp only [S]
    rw [orbitSum_splitSlots]
    simp only [g,splitSlots,Submodule.map_sup,Submodule.map_iSup,eC,eT,eW,eB]
    dsimp only [P,Q,orbitSum]
    rw [Submodule.map_iSup]
    ac_rfl
  change _ ≤ finrank K S
  rw [← D.finrank_map_eq S,he,hw]
  exact min_le_min le_rfl (Nat.add_le_add_right hP β)


/-- Dualize a family of actual tangent tuples, with a single pre-dual
automorphism per marked slot even when a slot contains several planes. -/
theorem dual_cubic_right_tangent_family {k a b α β r : ℕ} {I : G → Type*}
    (hn : finrank K H = k+4)
    (X Y Z : Submodule K H) (hX : finrank K X = k+2) (hY : finrank K Y = k+1)
    (hZ : finrank K Z = k)
    (W : ∀ j, I j → Submodule K H) (hW : ∀ j i, finrank K (W j i) = k+1)
    (vol : (⋀[K]^(finrank K H) H) ≃ₗ[K] K) (hd : (k+1)+3 = finrank K H)
    (h : ∃ g : G → Dual K H ≃ₗ[K] Dual K H, CubicMixedRank
      (orbitSum (fun j => ⨆ i, wedgePiece (W j i).dualAnnihilator 2) g)
      (a-α) α (b-β) r) :
    ∃ g : SplitSlots a b α β G → H ≃ₗ[K] H,
      min ((finrank K H).choose 3) (r+β) ≤ finrank K ↥(orbitSum
        (splitSlots (fun _ => powerPiece X (k+1)) (fun _ => wedgePiece Y k)
          (fun _ => powerPiece Y (k+1)) (fun _ => wedgePiece Z k)
          (fun j => ⨆ i, wedgePiece (W j i) k)) g) := by
  obtain ⟨g,hg⟩ := h
  choose f hf using fun j => tangent_tuple_dual_orbit vol hd (W j) (hW j) (g j)
  apply dual_cubic_right_moved_family hn X Y Z hX hY hZ _ vol hd
  refine ⟨f,?_⟩
  have he : (orbitSum (fun j => ⨆ i, wedgePiece (W j i) k) f).map
      (complementDuality vol hd).toLinearMap =
      orbitSum (fun j => ⨆ i, wedgePiece (W j i).dualAnnihilator 2) g := by
    simp only [orbitSum,Submodule.map_iSup]
    apply iSup_congr
    intro j
    simpa only [moved,Submodule.map_iSup,RankCertificate.map_wedgePiece_equiv] using hf j
  rwa [he]


theorem dual_cubic_right_family {k a b α β r : ℕ}
    (hn : finrank K H = k+4)
    (X Y Z : Submodule K H) (hX : finrank K X = k+2) (hY : finrank K Y = k+1)
    (hZ : finrank K Z = k)
    (R : G → Submodule K (⋀[K]^(k+1) H))
    (vol : (⋀[K]^(finrank K H) H) ≃ₗ[K] K) (hd : (k+1)+3 = finrank K H)
    (h : CubicMixedRank ((⨆ i, R i).map (complementDuality vol hd).toLinearMap) (a-α) α (b-β) r) :
    ∃ g : SplitSlots a b α β G → H ≃ₗ[K] H,
      min ((finrank K H).choose 3) (r+β) ≤ finrank K ↥(orbitSum
        (splitSlots (fun _ => powerPiece X (k+1)) (fun _ => wedgePiece Y k)
          (fun _ => powerPiece Y (k+1)) (fun _ => wedgePiece Z k) R) g) := by
  apply dual_cubic_right_moved_family hn X Y Z hX hY hZ R vol hd
  refine ⟨fun _ => LinearEquiv.refl K H,?_⟩
  simpa [orbitSum] using h


theorem dual_cubic_right_witness [Nonempty G] {k a b α β r : ℕ}
    (hn : finrank K H = k+4)
    (X Y Z : Submodule K H) (hX : finrank K X = k+2) (hY : finrank K Y = k+1)
    (hZ : finrank K Z = k)
    (R : Submodule K (⋀[K]^(k+1) H))
    (vol : (⋀[K]^(finrank K H) H) ≃ₗ[K] K) (hd : (k+1)+3 = finrank K H)
    (h : CubicMixedRank (R.map (complementDuality vol hd).toLinearMap) (a-α) α (b-β) r) :
    ∃ g : SplitSlots a b α β G → H ≃ₗ[K] H,
      min ((finrank K H).choose 3) (r+β) ≤ finrank K ↥(orbitSum
        (splitSlots (fun _ => powerPiece X (k+1)) (fun _ => wedgePiece Y k)
          (fun _ => powerPiece Y (k+1)) (fun _ => wedgePiece Z k) (fun _ => R)) g) := by
  apply dual_cubic_right_family hn X Y Z hX hY hZ (fun _ : G => R) vol hd
  simpa only [iSup_const] using h

/-- At degree four, the actual right split is already cubic. Cofactors,
tangents, radial lines, and cones occupy their original signed split slots. -/
theorem direct_cubic_right_orbit_family {a b α β r : ℕ}
    (hn : 3 ≤ finrank K H)
    (X Y Z : Submodule K H) (hX : finrank K X = 4) (hY : finrank K Y = 3)
    (hZ : finrank K Z = 2) (R : G → Submodule K (⋀[K]^3 H))
    (h : ∃ g : G → H ≃ₗ[K] H, CubicMixedRank (orbitSum R g) (a-α) (b-β) α r) :
    ∃ g : SplitSlots a b α β G → H ≃ₗ[K] H,
      min ((finrank K H).choose 3) (r+β) ≤ finrank K ↥(orbitSum
        (splitSlots (fun _ => powerPiece X 3) (fun _ => wedgePiece Y 2)
          (fun _ => powerPiece Y 3) (fun _ => wedgePiece Z 2) R) g) := by
  obtain ⟨marked,h⟩ := h
  obtain ⟨T,C,B,hT,hC,hB,hr⟩ := (cubicMixedRank_iff_planes_with_background _).mp h
  let P := (orbitSum R marked) ⊔ (((⨆ i, wedgePiece (T i) 2) ⊔ (⨆ i, wedgePiece (C i) 2)) ⊔
    ⨆ i, powerPiece (B i) 3)
  have hP : r ≤ finrank K P := hr
  obtain ⟨W,hW,hw⟩ := radial_padding hn P β
  rw [exteriorPower.finrank_eq] at hw
  choose gx hgx using fun i => exists_equiv_map_plane X (B i) (hX.trans (hB i).symm)
  choose gt hgt using fun i => exists_equiv_map_plane Y (T i) (hY.trans (hT i).symm)
  choose gr hgr using fun i => exists_equiv_map_plane Y (W i) (hY.trans (hW i).symm)
  choose gc hgc using fun i => exists_equiv_map_plane Z (C i) (hZ.trans (hC i).symm)
  let g : SplitSlots a b α β G → H ≃ₗ[K] H := splitSlots gx gt gr gc marked
  refine ⟨g,?_⟩
  rw [orbitSum_splitSlots]
  have eB (i) : moved (powerPiece X 3) (gx i) = powerPiece (B i) 3 := by
    rw [moved,powerPiece_map_linear,hgx]
  have eT (i) : moved (wedgePiece Y 2) (gt i) = wedgePiece (T i) 2 := by
    rw [moved,RankCertificate.map_wedgePiece_equiv,hgt]
  have eW (i) : moved (powerPiece Y 3) (gr i) = powerPiece (W i) 3 := by
    rw [moved,powerPiece_map_linear,hgr]
  have eC (i) : moved (wedgePiece Z 2) (gc i) = wedgePiece (C i) 2 := by
    rw [moved,RankCertificate.map_wedgePiece_equiv,hgc]
  change _ ≤ finrank K ↥((⨆ i, moved (powerPiece X 3) (gx i)) ⊔
    (⨆ i, moved (wedgePiece Y 2) (gt i)) ⊔ (⨆ i, moved (powerPiece Y 3) (gr i)) ⊔
    (⨆ i, moved (wedgePiece Z 2) (gc i)) ⊔ (orbitSum R marked))
  rw [iSup_congr eB,iSup_congr eT,iSup_congr eW,iSup_congr eC]
  have he : (⨆ i, powerPiece (B i) 3) ⊔ (⨆ i, wedgePiece (T i) 2) ⊔
      (⨆ i, powerPiece (W i) 3) ⊔ (⨆ i, wedgePiece (C i) 2) ⊔ orbitSum R marked =
      P ⊔ ⨆ i, powerPiece (W i) 3 := by
    dsimp only [P]
    ac_rfl
  rw [he,hw]
  exact min_le_min le_rfl (Nat.add_le_add_right hP β)


theorem direct_cubic_right_family {a b α β r : ℕ}
    (hn : 3 ≤ finrank K H)
    (X Y Z : Submodule K H) (hX : finrank K X = 4) (hY : finrank K Y = 3)
    (hZ : finrank K Z = 2) (R : G → Submodule K (⋀[K]^3 H))
    (h : CubicMixedRank (⨆ i, R i) (a-α) (b-β) α r) :
    ∃ g : SplitSlots a b α β G → H ≃ₗ[K] H,
      min ((finrank K H).choose 3) (r+β) ≤ finrank K ↥(orbitSum
        (splitSlots (fun _ => powerPiece X 3) (fun _ => wedgePiece Y 2)
          (fun _ => powerPiece Y 3) (fun _ => wedgePiece Z 2) R) g) := by
  apply direct_cubic_right_orbit_family hn X Y Z hX hY hZ R
  refine ⟨fun _ => LinearEquiv.refl K H,?_⟩
  simpa [orbitSum] using h


theorem direct_cubic_right_witness [Nonempty G] {a b α β r : ℕ}
    (hn : 3 ≤ finrank K H)
    (X Y Z : Submodule K H) (hX : finrank K X = 4) (hY : finrank K Y = 3)
    (hZ : finrank K Z = 2) (R : Submodule K (⋀[K]^3 H))
    (h : CubicMixedRank R (a-α) (b-β) α r) :
    ∃ g : SplitSlots a b α β G → H ≃ₗ[K] H,
      min ((finrank K H).choose 3) (r+β) ≤ finrank K ↥(orbitSum
        (splitSlots (fun _ => powerPiece X 3) (fun _ => wedgePiece Y 2)
          (fun _ => powerPiece Y 3) (fun _ => wedgePiece Z 2) (fun _ => R)) g) := by
  apply direct_cubic_right_family hn X Y Z hX hY hZ (fun _ : G => R)
  simpa only [iSup_const] using h

end
end BDD.GeneralDegree.CubicAlternative
