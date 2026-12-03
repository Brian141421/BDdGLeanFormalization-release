module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.OrdinaryCubic
public import BDdGLeanFormalization.GeneralDegree.SmallBlocks.SharedSlots
import Mathlib.Tactic

open Module exteriorPower exteriorPower.Hyperplane ExteriorSquare

namespace BDD.GeneralDegree.CubicAlternative

open ExteriorOrbit SmallBlocks UnitTransfer Multiway

@[expose] public section

universe u
variable {K H : Type u} [Field K] [Infinite K] [AddCommGroup H] [Module K H] [FiniteDimensional K H]

/-- Simultaneous specialization on the actual product for each whole slot. -/
theorem peel_shared_products {I : Type*} [Fintype I]
    (L : I → Submodule K (⋀[K]^3 H)) (R : I → Submodule K (⋀[K]^2 H))
    {l r : ℕ}
    (hl : ∃ g, l ≤ finrank K ↥(orbitSum L g)) (hr : ∃ g, r ≤ finrank K ↥(orbitSum R g)) :
    ∃ g : I → H ≃ₗ[K] H, l+r ≤ finrank K ↥(orbitSum
      (fun i => ((L i).prod (R i)).map (join 2))
      (fun i => (g i).prodCongr (LinearEquiv.refl K K))) := by
  obtain ⟨g,hgL,hgR⟩ := exists_simultaneous (finBasis K H) L R hl hr
  refine ⟨g,?_⟩
  let P (i : I) := (L i).prod (R i)
  have hprod : movedProductSum 3 2 P g = (orbitSum L g).prod (orbitSum R g) := by
    have hi (i : I) : (P i).map ((extEquiv 3 (g i)).prodCongr (extEquiv 2 (g i))).toLinearMap =
        (moved (L i) (g i)).prod (moved (R i) (g i)) :=
      by
        rw [LinearEquiv.coe_prodCongr]
        exact LinearMap.prodMap_map_prod _ _ (L i) (R i)
    rw [movedProductSum,iSup_congr hi]
    exact iSup_prod_eq _ _
  rw [← joined_movedProductSum P g,← (Submodule.equivMapOfInjective _ (join_injective 2)
    (movedProductSum 3 2 P g)).finrank_eq,hprod,PureCone.finrank_trace,PureCone.leftTrace,PureCone.rightTrace,
    Submodule.prod_comap_inl,Submodule.prod_map_snd]
  exact Nat.add_le_add hgL hgR

/-- Each marked label moves one whole exterior subspace. -/
def CubicOrbitRank {G : Type*} (Q : G → Submodule K (⋀[K]^3 H)) (a c b l : ℕ) : Prop :=
  ∃ g : G → H ≃ₗ[K] H, CubicMixedRank (orbitSum Q g) a c b l

abbrev RetainedSlots (a c b x : ℕ) := (Fin a ⊕ (Fin c ⊕ (Fin b ⊕ Fin x))) ⊕ Unit

private abbrev FamilySlots (a c b x : ℕ) (G : Type*) :=
  (Fin a ⊕ (Fin c ⊕ (Fin b ⊕ Fin x))) ⊕ G

private theorem retained_sup {α G : Type*} [CompleteLattice α] {a c b x : ℕ}
    (F : FamilySlots a c b x G → α) :
    (⨆ i, F i) = ((⨆ i, F (.inl (.inl i))) ⊔
      ((⨆ i, F (.inl (.inr (.inl i)))) ⊔
        ((⨆ i, F (.inl (.inr (.inr (.inl i))))) ⊔
          (⨆ i, F (.inl (.inr (.inr (.inr i)))))))) ⊔ (⨆ j, F (.inr j)) := by
  rw [iSup_sum,iSup_sum,iSup_sum,iSup_sum]

def retainedTag {a c b x : ℕ} : Fin a ⊕ (Fin c ⊕ (Fin b ⊕ Fin x)) → PeelBlock
  | .inl _ => .tangent
  | .inr (.inl _) => .cone
  | .inr (.inr (.inl _)) => .insideCofactor
  | .inr (.inr (.inr _)) => .outsideCofactor

set_option maxHeartbeats 2500000 in
/-- Retain any finite family of actual marked product slots while peeling
the ordinary tangent, cone and cofactor slots. Each labelled product is
specialized by one automorphism acting in both exterior degrees. -/
theorem retained_cubic_orbit_peel {G : Type*} [Fintype G] {a c b x l r : ℕ}
    (hn : 3 ≤ finrank K H)
    (Q : G → Submodule K (⋀[K]^3 H)) (R : G → Submodule K (⋀[K]^2 H))
    (hL : l+x ≤ (finrank K H).choose 3)
    (left : CubicOrbitRank Q a c b l)
    (right : ∃ (S : Fin (a+x) → Plane K H) (D : Fin c → Submodule K H) (e : G → H ≃ₗ[K] H),
      (∀ i, finrank K (D i) = 2) ∧
      r ≤ finrank K ↥(((⨆ i, powerPiece (S i).val 2) ⊔ (⨆ i, powerPiece (D i) 2)) ⊔ orbitSum R e)) :
    CubicOrbitRank (fun j => ((Q j).prod (R j)).map (join 2)) a c (b+x) (l+x+r) := by
  obtain ⟨d,left⟩ := left
  obtain ⟨T,C,B,hT,hC,hB,hr⟩ := (cubicMixedRank_iff_planes_with_background _).mp left
  let P := orbitSum Q d ⊔ (((⨆ i, wedgePiece (T i) 2) ⊔ (⨆ i, wedgePiece (C i) 2)) ⊔
    ⨆ i, powerPiece (B i) 3)
  obtain ⟨W,hW,hw⟩ := radial_padding hn P x
  rw [exteriorPower.finrank_eq] at hw
  have hl' : l+x ≤ finrank K ↥(P ⊔ ⨆ i, powerPiece (W i) 3) :=
    hw.symm ▸ le_min hL (Nat.add_le_add_right hr x)
  let U := Sum.elim T (Sum.elim C (Sum.elim B W))
  let L : FamilySlots a c b x G → Submodule K (⋀[K]^3 H) :=
    Sum.elim (fun i => (retainedTag i).left 2 (U i)) Q
  let M : FamilySlots a c b x G → Submodule K (⋀[K]^2 H) :=
    Sum.elim (fun i => (retainedTag i).right 2 (U i)) R
  have hl : ∃ g, l+x ≤ finrank K ↥(orbitSum L g) := by
    let g : FamilySlots a c b x G → H ≃ₗ[K] H := Sum.elim (fun _ => LinearEquiv.refl K H) d
    refine ⟨g,?_⟩
    have he : orbitSum L g = P ⊔ ⨆ i, powerPiece (W i) 3 := by
      rw [orbitSum,retained_sup]
      change (⨆ i : Fin a, moved (wedgePiece (T i) 2) (LinearEquiv.refl K H)) ⊔
        ((⨆ i : Fin c, moved (wedgePiece (C i) 2) (LinearEquiv.refl K H)) ⊔
          ((⨆ i : Fin b, moved (powerPiece (B i) 3) (LinearEquiv.refl K H)) ⊔
            (⨆ i : Fin x, moved (powerPiece (W i) 3) (LinearEquiv.refl K H)))) ⊔ orbitSum Q d = _
      simp only [moved,LinearEquiv.refl_toLinearMap,exteriorPower.map_id,Submodule.map_id]
      dsimp only [P]
      ac_rfl
    rwa [he]
  obtain ⟨S,D,e,hD,hR⟩ := right
  choose t ht using fun i : Fin a => exists_equiv_map_plane (T i) (S (i.castAdd x)).val
    ((hT i).trans (S (i.castAdd x)).property.symm)
  choose c' hc' using fun i => exists_equiv_map_plane (C i) (D i) ((hC i).trans (hD i).symm)
  choose w' hw' using fun i : Fin x => exists_equiv_map_plane (W i) (S (i.natAdd a)).val
    ((hW i).trans (S (i.natAdd a)).property.symm)
  have hm : ∃ g, r ≤ finrank K ↥(orbitSum M g) := by
    let g : FamilySlots a c b x G → H ≃ₗ[K] H :=
      Sum.elim (Sum.elim t (Sum.elim c' (Sum.elim (fun _ => LinearEquiv.refl K H) w'))) e
    refine ⟨g,?_⟩
    have he : orbitSum M g = ((⨆ i, powerPiece (S i).val 2) ⊔ (⨆ i, powerPiece (D i) 2)) ⊔ orbitSum R e := by
      rw [orbitSum,retained_sup]
      change (⨆ i : Fin a, moved (powerPiece (T i) 2) (t i)) ⊔
        ((⨆ i : Fin c, moved (powerPiece (C i) 2) (c' i)) ⊔
        ((⨆ _ : Fin b, moved (⊥ : Submodule K (⋀[K]^2 H)) (LinearEquiv.refl K H)) ⊔
        (⨆ i : Fin x, moved (powerPiece (W i) 2) (w' i)))) ⊔ orbitSum R e = _
      simp only [moved,powerPiece_map_linear,ht,hc',hw',Submodule.map_bot,iSup_bot,bot_sup_eq]
      rw [PureCone.iSup_partition (fun i => powerPiece (S i).val 2)]
      congr 1
      ac_rfl
    rwa [he]
  obtain ⟨g,hg⟩ := peel_shared_products L M hl hm
  let E (i : FamilySlots a c b x G) := (g i).prodCongr (LinearEquiv.refl K K)
  let F := LinearMap.inl K H K
  let T' (i : Fin a) := ((T i).map F).map (E (.inl (.inl i))).toLinearMap
  let C' (i : Fin c) := ((C i).map F).map (E (.inl (.inr (.inl i)))).toLinearMap
  let B₀ (i : Fin b) := ((B i).map F).map (E (.inl (.inr (.inr (.inl i))))).toLinearMap
  let B₁ (i : Fin x) := (outside (W i) 0).map (E (.inl (.inr (.inr (.inr i))))).toLinearMap
  let B' : Fin (b+x) → Submodule K (H×K) := Fin.addCases B₀ B₁
  let Q' := orbitSum (fun j => ((Q j).prod (R j)).map (join 2)) (fun j => E (.inr j))
  have hmap (A : Submodule K H) : finrank K (A.map F) = finrank K A :=
    (Submodule.equivMapOfInjective _ LinearMap.inl_injective A).finrank_eq.symm
  have hdB (i : Fin (b+x)) : finrank K (B' i) = 4 := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [show B' (j.castAdd x) = B₀ j from Fin.addCases_left ..]
      exact ((E _).finrank_map_eq _).trans ((hmap _).trans (hB j))
    · rw [show B' (j.natAdd b) = B₁ j from Fin.addCases_right ..]
      change finrank K ((outside (W j) 0).map (E _).toLinearMap) = _
      rw [LinearEquiv.finrank_map_eq,finrank_outside,hW]
  have hbig : CubicMixedRank Q' a c (b+x) (l+x+r) := by
    apply (cubicMixedRank_iff_planes_with_background _).mpr
    refine ⟨T',C',B',fun i => ((E _).finrank_map_eq _).trans ((hmap _).trans (hT i)),
      fun i => ((E _).finrank_map_eq _).trans ((hmap _).trans (hC i)),hdB,?_⟩
    have hslot (i : FamilySlots a c b x G) :
        ((L i).prod (M i)).map (join 2) =
        Sum.elim (fun j => (retainedTag j).parent 2 (U j))
          (fun j => ((Q j).prod (R j)).map (join 2)) i := by
      cases i with
      | inl j => exact (PeelBlock.parent_eq 2 (by decide) (retainedTag j) (U j)).symm
      | inr j => rfl
    have he : orbitSum (fun i => ((L i).prod (M i)).map (join 2)) E =
        Q' ⊔ (((⨆ i, wedgePiece (T' i) 2) ⊔ (⨆ i, wedgePiece (C' i) 2)) ⊔
          ⨆ i, powerPiece (B' i) 3) := by
      unfold orbitSum
      simp_rw [hslot]
      rw [retained_sup]
      have ht' (i : Fin a) :
          moved (wedgePiece ((T i).map F) 2) (E (.inl (.inl i))) =
            wedgePiece (T' i) 2 := RankCertificate.map_wedgePiece_equiv _ _ _
      have hc'' (i : Fin c) :
          moved (wedgePiece ((C i).map F) 2) (E (.inl (.inr (.inl i)))) =
            wedgePiece (C' i) 2 := RankCertificate.map_wedgePiece_equiv _ _ _
      have hb₀ (i : Fin b) :
          moved (powerPiece ((B i).map F) 3) (E (.inl (.inr (.inr (.inl i))))) =
            powerPiece (B₀ i) 3 := powerPiece_map_linear _ _ _
      have hb₁ (i : Fin x) :
          moved (powerPiece (outside (W i) 0) 3) (E (.inl (.inr (.inr (.inr i))))) =
            powerPiece (B₁ i) 3 := powerPiece_map_linear _ _ _
      change ((⨆ i : Fin a, moved (wedgePiece ((T i).map F) 2) (E (.inl (.inl i)))) ⊔
        ((⨆ i : Fin c, moved (wedgePiece ((C i).map F) 2) (E (.inl (.inr (.inl i))))) ⊔
          ((⨆ i : Fin b, moved (powerPiece ((B i).map F) 3) (E (.inl (.inr (.inr (.inl i)))))) ⊔
            (⨆ i : Fin x, moved (powerPiece (outside (W i) 0) 3)
              (E (.inl (.inr (.inr (.inr i))))))))) ⊔ Q' = _
      rw [iSup_congr ht',iSup_congr hc'',iSup_congr hb₀,iSup_congr hb₁,
        PureCone.iSup_partition (fun i : Fin (b+x) => powerPiece (B' i) 3)]
      simp only [B',Fin.addCases_left,Fin.addCases_right]
      change (⨆ i, wedgePiece (T' i) 2) ⊔ ((⨆ i, wedgePiece (C' i) 2) ⊔
        ((⨆ i, powerPiece (B₀ i) 3) ⊔ ⨆ i, powerPiece (B₁ i) 3)) ⊔ Q' = _
      ac_rfl
    exact hg.trans_eq (congrArg (fun S : Submodule K (⋀[K]^3 (H×K)) => finrank K ↥S) he)
  exact ⟨fun j => E (.inr j), hbig⟩

omit [Infinite K] [FiniteDimensional K H] in
/-- A singleton orbit witness is equivalent to its fixed-background rank. -/
theorem cubicOrbitRank_unit_iff (Q : Submodule K (⋀[K]^3 H)) {a c b r : ℕ} :
    CubicOrbitRank (fun _ : Unit => Q) a c b r ↔ CubicMixedRank Q a c b r := by
  constructor
  · intro h
    obtain ⟨g,hg⟩ := h
    have hm : orbitSum (fun _ : Unit => Q) g = moved Q (g ()) := by
      rw [orbitSum,iSup_unique]
    rw [hm] at hg
    have hback := hg.map_equiv (g ()).symm
    have hQ : (moved Q (g ())).map (exteriorPower.map 3 (g ()).symm.toLinearMap) = Q :=
      (Submodule.map_symm_eq_iff (extEquiv 3 (g ()))).mpr rfl
    rwa [hQ] at hback
  · intro h
    refine ⟨fun _ => LinearEquiv.refl K H,?_⟩
    simpa [orbitSum,moved] using h

set_option maxHeartbeats 600000 in
/-- Single-slot specialization of the family peel. Moving the result by
the inverse of its marked automorphism restores the fixed background. -/
theorem retained_cubic_peel {a c b x l r : ℕ} (hn : 3 ≤ finrank K H)
    (Q : Submodule K (⋀[K]^3 H)) (R : Submodule K (⋀[K]^2 H))
    (hL : l+x ≤ (finrank K H).choose 3)
    (left : CubicMixedRank Q a c b l)
    (right : ∃ (S : Fin (a+x) → Plane K H) (D : Fin c → Submodule K H) (e : H ≃ₗ[K] H),
      (∀ i, finrank K (D i) = 2) ∧
      r ≤ finrank K ↥(((⨆ i, powerPiece (S i).val 2) ⊔ (⨆ i, powerPiece (D i) 2)) ⊔ moved R e)) :
    CubicMixedRank ((Q.prod R).map (join 2)) a c (b+x) (l+x+r) := by
  apply (cubicOrbitRank_unit_iff _).mp
  apply retained_cubic_orbit_peel (G := Unit) (r := r) hn (fun _ => Q) (fun _ => R) hL
    ((cubicOrbitRank_unit_iff Q).mpr left)
  obtain ⟨S,D,e,hD,hR⟩ := right
  refine ⟨S,D,fun _ => e,hD,?_⟩
  have he : orbitSum (fun _ : Unit => R) (fun _ => e) = moved R e := by
    change (⨆ _ : Unit, moved R e) = _
    rw [iSup_const]
  rwa [he]

end
end BDD.GeneralDegree.CubicAlternative
