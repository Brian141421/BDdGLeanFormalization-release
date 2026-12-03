module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.SingleCommonReplay
import Mathlib.Tactic

open Module Set exteriorPower exteriorPower.Hyperplane ExteriorSquare

namespace BDD.GeneralDegree.CubicAlternative

open Multiway SmallBlocks ExteriorOrbit UnitTransfer FixedRectangular

@[expose] public section

universe u

variable {K H : Type u} [Field K] [Infinite K] [AddCommGroup H] [Module K H]
  [FiniteDimensional K H]

omit [Infinite K] [FiniteDimensional K H] in
private theorem ordinary_orbit_sum_one {I : Type*} (P : I → Submodule K H)
    (g : I → H ≃ₗ[K] H) :
    (orbitSum (fun i => (P i).map (oneEquiv K H).symm.toLinearMap) g).map
      (oneEquiv K H).toLinearMap = ⨆ i, (P i).map (g i).toLinearMap := by
  rw [orbitSum,Submodule.map_iSup]
  apply iSup_congr
  intro i
  let E := oneEquiv K H
  change (((P i).map E.symm.toLinearMap).map (exteriorPower.map 1 (g i).toLinearMap)).map
    E.toLinearMap = _
  rw [← Submodule.map_comp,show E.toLinearMap.comp (exteriorPower.map 1 (g i).toLinearMap) =
    (g i).toLinearMap.comp E.toLinearMap from oneEquiv_naturality _,← Submodule.map_comp,
    LinearMap.comp_assoc,LinearEquiv.comp_symm,LinearMap.comp_id]

private abbrev CommonLeftSlots (a s c b : ℕ) (J : Type*) :=
  Fin a ⊕ Fin s ⊕ Fin c ⊕ Fin b ⊕ J

set_option maxHeartbeats 850000 in
/-- Regroup the selected cone slots into a whole common-line block.
The cubic and support-span ranks are realized by the same placements. -/
theorem retained_common_left {J : Type*} [Fintype J] {s a c b r : ℕ}
    (X : Fin s → Submodule K H) (hX : ∀ i, finrank K (X i) = 2)
    (spanX : 2*s ≤ finrank K ↥(⨆ i, X i))
    (Q : J → Submodule K (⋀[K]^3 H))
    (child : CubicOrbitRank Q a (s+c) b r) :
    CubicOrbitRank (Sum.elim (fun _ : Unit => ⨆ i, wedgePiece (X i) 2) Q)
      a c b r := by
  classical
  obtain ⟨g,rank⟩ := child
  obtain ⟨T,D,B,hT,hD,hB,rank⟩ := (cubicMixedRank_iff_planes_with_background _).mp rank
  let I := CommonLeftSlots a s c b J
  let P (i : I) : Submodule K (⋀[K]^3 H) :=
    i.elim (fun i => wedgePiece (T i) 2)
      (Sum.elim (fun i => wedgePiece (D (i.castAdd c)) 2)
        (Sum.elim (fun i => wedgePiece (D (i.natAdd s)) 2)
          (Sum.elim (fun i => powerPiece (B i) 3) Q)))
  let R (i : I) : Submodule K H :=
    match i with
    | .inr (.inl j) => D (j.castAdd c)
    | _ => ⊥
  let W (i : I) := (R i).map (oneEquiv K H).symm.toLinearMap
  have Psum (f : I → H ≃ₗ[K] H) :
      orbitSum P f =
        (⨆ j : Fin a, moved (wedgePiece (T j) 2) (f (.inl j))) ⊔
        ((⨆ j : Fin s, moved (wedgePiece (D (j.castAdd c)) 2) (f (.inr (.inl j)))) ⊔
        ((⨆ j : Fin c, moved (wedgePiece (D (j.natAdd s)) 2) (f (.inr (.inr (.inl j))))) ⊔
        ((⨆ j : Fin b, moved (powerPiece (B j) 3) (f (.inr (.inr (.inr (.inl j)))))) ⊔
        (⨆ j : J, moved (Q j) (f (.inr (.inr (.inr (.inr j))))))))) := by
    rw [orbitSum,iSup_sum,iSup_sum,iSup_sum,iSup_sum]
    rfl
  have Wsum (f : I → H ≃ₗ[K] H) :
      (orbitSum W f).map (oneEquiv K H).toLinearMap =
        ⨆ j : Fin s, (D (j.castAdd c)).map (f (.inr (.inl j))).toLinearMap := by
    rw [ordinary_orbit_sum_one R f,iSup_sum,iSup_sum,iSup_sum,iSup_sum]
    simp [R]
  have hl : ∃ f : I → H ≃ₗ[K] H, r ≤ finrank K (orbitSum P f) := by
    let e := LinearEquiv.refl K H
    let f : I → H ≃ₗ[K] H := Sum.elim (fun _ => e)
      (Sum.elim (fun _ => e) (Sum.elim (fun _ => e) (Sum.elim (fun _ => e) g)))
    refine ⟨f,?_⟩
    rw [Psum]
    change r ≤ finrank K ↥((⨆ i, (wedgePiece (T i) 2).map (exteriorPower.map 3 LinearMap.id)) ⊔
      ((⨆ j : Fin s, (wedgePiece (D (j.castAdd c)) 2).map (exteriorPower.map 3 LinearMap.id)) ⊔
      ((⨆ j : Fin c, (wedgePiece (D (j.natAdd s)) 2).map (exteriorPower.map 3 LinearMap.id)) ⊔
      ((⨆ i, (powerPiece (B i) 3).map (exteriorPower.map 3 LinearMap.id)) ⊔ orbitSum Q g))))
    have idMap : exteriorPower.map 3 (LinearMap.id : H →ₗ[K] H) = LinearMap.id :=
      exteriorPower.map_id
    rw [idMap]
    rw [iSup_congr (fun i : Fin a => Submodule.map_id (wedgePiece (T i) 2)),
      iSup_congr (fun i : Fin s => Submodule.map_id (wedgePiece (D (i.castAdd c)) 2)),
      iSup_congr (fun i : Fin c => Submodule.map_id (wedgePiece (D (i.natAdd s)) 2)),
      iSup_congr (fun i : Fin b => Submodule.map_id (powerPiece (B i) 3))]
    rw [show ∀ A S C B Q : Submodule K (⋀[K]^3 H),
      A ⊔ (S ⊔ (C ⊔ (B ⊔ Q))) = Q ⊔ ((A ⊔ (S ⊔ C)) ⊔ B) by intros; ac_rfl]
    rw [← PureCone.iSup_partition (fun i => wedgePiece (D i) 2)]
    exact rank
  have hr : ∃ f : I → H ≃ₗ[K] H, 2*s ≤ finrank K (orbitSum W f) := by
    choose g' hg' using fun j => exists_equiv_map_plane (D (j.castAdd c)) (X j)
      ((hD _).trans (hX j).symm)
    let e := LinearEquiv.refl K H
    let f : I → H ≃ₗ[K] H := Sum.elim (fun _ => e) (Sum.elim g' (fun _ => e))
    refine ⟨f,?_⟩
    have eq := Wsum f
    change _ = (⨆ j : Fin s, (D (j.castAdd c)).map (g' j).toLinearMap) at eq
    rw [iSup_congr hg'] at eq
    rwa [← (oneEquiv K H).finrank_map_eq (orbitSum W f),eq]
  obtain ⟨f,fl,fr⟩ := exists_simultaneous (finBasis K H) P W hl hr
  let Y (j : Fin s) := (D (j.castAdd c)).map (f (.inr (.inl j))).toLinearMap
  have dY (j : Fin s) : finrank K (Y j) = 2 :=
    (LinearEquiv.finrank_map_eq _ _).trans (hD _)
  have spanY : 2*s ≤ finrank K ↥(⨆ j, Y j) := by
    rw [← Wsum f,(oneEquiv K H).finrank_map_eq]
    exact fr
  choose v hv he using fun j => full_frame_of_plane (dY j)
  have li : LinearIndependent K (fun z : Σ _ : Fin s, Fin 2 => v z.1 z.2) := by
    rw [linearIndependent_iff_card_le_finrank_span,Fintype.card_sigma,Set.finrank,span_group_frame,
      iSup_congr he]
    simpa [Nat.mul_comm] using spanY
  obtain ⟨d,hmap⟩ := place_group_of_full_frames X hX (by simpa [Nat.mul_comm] using spanX)
    (LinearEquiv.refl K H) v li
  let G : Unit ⊕ J → H ≃ₗ[K] H :=
    Sum.elim (fun _ => d) (fun j => f (.inr (.inr (.inr (.inr j)))))
  refine ⟨G,?_⟩
  apply (cubicMixedRank_iff_planes_with_background _).mpr
  let T' (j : Fin a) := (T j).map (f (.inl j)).toLinearMap
  let C' (j : Fin c) := (D (j.natAdd s)).map (f (.inr (.inr (.inl j)))).toLinearMap
  let B' (j : Fin b) := (B j).map (f (.inr (.inr (.inr (.inl j))))).toLinearMap
  refine ⟨T',C',B',fun j => (LinearEquiv.finrank_map_eq _ _).trans (hT j),
    fun j => (LinearEquiv.finrank_map_eq _ _).trans (hD _),
    fun j => (LinearEquiv.finrank_map_eq _ _).trans (hB j),?_⟩
  have eqX (j : Fin s) : (X j).map d.toLinearMap = Y j := (hmap j).trans (he j)
  have eqGroup : moved (⨆ j, wedgePiece (X j) 2) d = ⨆ j, wedgePiece (Y j) 2 := by
    rw [moved,Submodule.map_iSup]
    apply iSup_congr
    intro j
    rw [RankCertificate.map_wedgePiece_equiv,eqX]
  rw [orbitSum,iSup_sum]
  change r ≤ finrank K ↥(((⨆ _ : Unit, moved (⨆ j, wedgePiece (X j) 2) d) ⊔ _) ⊔ _)
  rw [iSup_const,eqGroup]
  rw [Psum] at fl
  have tEq (j : Fin a) : moved (wedgePiece (T j) 2) (f (.inl j)) = wedgePiece (T' j) 2 :=
    RankCertificate.map_wedgePiece_equiv _ _ _
  have sEq (j : Fin s) :
      moved (wedgePiece (D (j.castAdd c)) 2) (f (.inr (.inl j))) = wedgePiece (Y j) 2 :=
    RankCertificate.map_wedgePiece_equiv _ _ _
  have cEq (j : Fin c) :
      moved (wedgePiece (D (j.natAdd s)) 2) (f (.inr (.inr (.inl j)))) = wedgePiece (C' j) 2 :=
    RankCertificate.map_wedgePiece_equiv _ _ _
  have bEq (j : Fin b) :
      moved (powerPiece (B j) 3) (f (.inr (.inr (.inr (.inl j))))) = powerPiece (B' j) 3 :=
    powerPiece_map_linear _ _ _
  rw [iSup_congr tEq,iSup_congr sEq,iSup_congr cEq,iSup_congr bEq] at fl
  rw [show ∀ T S C B Q : Submodule K (⋀[K]^3 H),
      T ⊔ (S ⊔ (C ⊔ (B ⊔ Q))) = (S ⊔ Q) ⊔ ((T ⊔ C) ⊔ B) by intros; ac_rfl] at fl
  exact fl

omit [Infinite K] [FiniteDimensional K H] in
/-- The selected pair group has the exact product of its cubic and square
traces along the newly adjoined common line. -/
theorem transverse_tangent_product {s : ℕ} (X : Fin s → Submodule K H) :
    transverseTangentGroup X =
      (((⨆ i, wedgePiece (X i) 2).prod (⨆ i, wedgePiece (X i) 1))).map (join 2) := by
  rw [transverseTangentGroup,← iSup_prod_eq,Submodule.map_iSup]
  exact iSup_congr fun i => ordinary_outside_template 1 (X i)

set_option maxHeartbeats 850000 in
omit [Infinite K] in
/-- Lift a projected square witness along a section and adjoin the full
kernel supplied by the selected common-line group. -/
theorem retained_common_right {J : Type*} {s a c r : ℕ}
    (X : Fin s → Submodule K H) (R : J → Submodule K (⋀[K]^2 H))
    (W : J → Submodule K (⋀[K]^2 (H ⧸ (⨆ i, X i))))
    (f : (H ⧸ (⨆ i, X i)) →ₗ[K] H) (hf : (⨆ i, X i : Submodule K H).mkQ.comp f = LinearMap.id)
    (same : ∀ j, OrbitRelated (R j) ((W j).map (exteriorPower.map 2 f)))
    (projected : ∃ (T : Fin a → Plane K (H ⧸ (⨆ i, X i)))
      (C : Fin c → Submodule K (H ⧸ (⨆ i, X i)))
      (g : J → (H ⧸ (⨆ i, X i)) ≃ₗ[K] (H ⧸ (⨆ i, X i))),
      (∀ i, finrank K (C i) = 2) ∧ r ≤ finrank K ↥(((⨆ i, powerPiece (T i).val 2) ⊔
        (⨆ i, powerPiece (C i) 2)) ⊔ orbitSum W g)) :
    ∃ (T : Fin a → Plane K H) (C : Fin c → Submodule K H) (g : Unit ⊕ J → H ≃ₗ[K] H),
      (∀ i, finrank K (C i) = 2) ∧
      finrank K ↥(⨆ i, wedgePiece (X i) 1)+r ≤ finrank K ↥(((⨆ i, powerPiece (T i).val 2) ⊔
        (⨆ i, powerPiece (C i) 2)) ⊔
          orbitSum (Sum.elim (fun _ : Unit => ⨆ i, wedgePiece (X i) 1) R) g) := by
  classical
  let U := ⨆ i, X i
  let V := H ⧸ U
  let π := exteriorPower.map 2 U.mkQ
  let A := ⨆ i, wedgePiece (X i) 1
  have ker : π.ker = A := (square_projection_ker U).trans (iSup_square_wedge X).symm
  have hright : Function.RightInverse f U.mkQ := fun x => LinearMap.congr_fun hf x
  have hid : π.comp (exteriorPower.map 2 f) = LinearMap.id := by
    change (exteriorPower.map 2 U.mkQ).comp (exteriorPower.map 2 f) = _
    rw [← exteriorPower.map_comp,hf,exteriorPower.map_id]
  obtain ⟨T,C,g,hC,rank⟩ := projected
  let T' (i : Fin a) := mapPlane f hright.injective (T i)
  let C' (i : Fin c) := (C i).map f
  choose e he using same
  choose g' hg' using fun j => extend_embeddings (LinearEquiv.refl K H) f
    (f.comp (g j).toLinearMap) hright.injective (hright.injective.comp (g j).injective)
  let G : Unit ⊕ J → H ≃ₗ[K] H :=
    Sum.elim (fun _ => LinearEquiv.refl K H) (fun j => (e j).trans (g' j))
  refine ⟨T',C',G,fun i => ((Submodule.equivMapOfInjective f hright.injective _).finrank_eq.symm).trans
    (hC i),?_⟩
  let P := ((⨆ i, powerPiece (T i).val 2) ⊔ (⨆ i, powerPiece (C i) 2)) ⊔ orbitSum W g
  have tEq (i : Fin a) : powerPiece (T' i).val 2 =
      (powerPiece (T i).val 2).map (exteriorPower.map 2 f) :=
    (powerPiece_map_linear _ _ _).symm
  have cEq (i : Fin c) : powerPiece (C' i) 2 =
      (powerPiece (C i) 2).map (exteriorPower.map 2 f) :=
    (powerPiece_map_linear _ _ _).symm
  have rEq (j : J) : moved (R j) (G (.inr j)) = (moved (W j) (g j)).map (exteriorPower.map 2 f) := by
    change (R j).map (exteriorPower.map 2 ((e j).trans (g' j)).toLinearMap) = _
    rw [← exterior_submodule_map_trans,he]
    change (((W j).map (exteriorPower.map 2 f)).map (exteriorPower.map 2 (g' j).toLinearMap)) = _
    rw [← Submodule.map_comp,← exteriorPower.map_comp,hg',
      exteriorPower.map_comp,Submodule.map_comp]
  have moved_id : moved A (LinearEquiv.refl K H) = A := by
    change A.map (exteriorPower.map 2 LinearMap.id) = A
    rw [exteriorPower.map_id,Submodule.map_id]
  have family : orbitSum (Sum.elim (fun _ : Unit => A) R) G =
      A ⊔ (orbitSum W g).map (exteriorPower.map 2 f) := by
    rw [orbitSum,iSup_sum]
    change ((⨆ _ : Unit, moved A (LinearEquiv.refl K H)) ⊔ ⨆ j : J, moved (R j) (G (.inr j))) = _
    rw [moved_id,iSup_const,iSup_congr rEq,orbitSum,Submodule.map_iSup]
  rw [family,iSup_congr tEq,iSup_congr cEq,← Submodule.map_iSup,← Submodule.map_iSup,
    sup_left_comm,← Submodule.map_sup,← Submodule.map_sup]
  change finrank K A+r ≤ finrank K ↥(A ⊔ P.map (exteriorPower.map 2 f))
  have hrank := Trivector.finrank_map_add_trace π (A ⊔ P.map (exteriorPower.map 2 f))
  have hz : A.map π = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨x,hx,rfl⟩
    rw [← ker] at hx
    exact LinearMap.mem_ker.mp hx
  have projectedRank : (A ⊔ P.map (exteriorPower.map 2 f)).map π = P := by
    rw [Submodule.map_sup A (P.map (exteriorPower.map 2 f)) π,hz,bot_sup_eq,
      ← Submodule.map_comp,hid,Submodule.map_id]
  have trace : (A ⊔ P.map (exteriorPower.map 2 f)) ⊓ π.ker = A := by
    rw [ker,inf_eq_right.mpr le_sup_left]
  rw [projectedRank,trace] at hrank
  rw [hrank,add_comm]
  exact Nat.add_le_add_right rank _

set_option maxHeartbeats 850000 in
/-- Join the selected common-line product with the retained product slots.
Both rank bounds act on the same labels, including the regrouped slot. -/
theorem retained_common_line_peel {J : Type*} [Fintype J] {s a c b x l r : ℕ}
    (hn : 3 ≤ finrank K H)
    (X : Fin s → Submodule K H) (hX : ∀ i, finrank K (X i) = 2)
    (spanX : 2*s ≤ finrank K ↥(⨆ i, X i))
    (Q : J → Submodule K (⋀[K]^3 H)) (R : J → Submodule K (⋀[K]^2 H))
    (hcap : l+x ≤ (finrank K H).choose 3)
    (left : CubicOrbitRank Q a (s+c) b l)
    (right : ∃ (T : Fin (a+x) → Plane K H) (C : Fin c → Submodule K H)
      (g : Unit ⊕ J → H ≃ₗ[K] H),
      (∀ i, finrank K (C i) = 2) ∧ r ≤ finrank K ↥(((⨆ i, powerPiece (T i).val 2) ⊔
        (⨆ i, powerPiece (C i) 2)) ⊔
          orbitSum (Sum.elim (fun _ : Unit => ⨆ i, wedgePiece (X i) 1) R) g)) :
    CubicOrbitRank (Sum.elim (fun _ : Unit => transverseTangentGroup X)
      (fun j => ((Q j).prod (R j)).map (join (H := H) 2))) a c (b+x) (l+x+r) := by
  let L : Unit ⊕ J → Submodule K (⋀[K]^3 H) :=
    Sum.elim (fun _ => ⨆ i, wedgePiece (X i) 2) Q
  let M : Unit ⊕ J → Submodule K (⋀[K]^2 H) :=
    Sum.elim (fun _ => ⨆ i, wedgePiece (X i) 1) R
  have joined := retained_cubic_orbit_peel hn L M hcap (retained_common_left X hX spanX Q left) right
  have eq : (fun j => ((L j).prod (M j)).map (join 2)) =
      Sum.elim (fun _ : Unit => transverseTangentGroup X)
        (fun j => ((Q j).prod (R j)).map (join 2)) := by
    funext j
    rcases j with j | j
    · exact (transverse_tangent_product X).symm
    · rfl
  rwa [eq] at joined

end
end BDD.GeneralDegree.CubicAlternative
