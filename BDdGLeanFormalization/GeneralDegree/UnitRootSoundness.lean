module

public import BDdGLeanFormalization.GeneralDegree.UnitRootGeometry
public import BDdGLeanFormalization.GeneralDegree.UnitSlots
public import BDdGLeanFormalization.GeneralDegree.UniformMixedChecks
import Mathlib.Tactic

/-! # Semantic soundness of the unit root checker -/

open Module exteriorPower exteriorPower.Hyperplane BDD.GeneralDegree.ExteriorOrbit

namespace BDD.GeneralDegree.UnitTransfer

@[expose] public section

universe u
variable {K H : Type u} [Field K] [CharZero K] [AddCommGroup H] [Module K H]
  [FiniteDimensional K H]

omit [CharZero K] [FiniteDimensional K H] in
private theorem moved_wedge_iSup {I : Type*} (p : ℕ) (W : I → Submodule K H) (f : H ≃ₗ[K] H) :
    moved (⨆ i, wedgePiece (W i) p) f =
      ⨆ i, wedgePiece ((W i).map f.toLinearMap) p := by
  change (⨆ i, wedgePiece (W i) p).map (exteriorPower.map (p+1) f.toLinearMap) = _
  rw [Submodule.map_iSup]
  exact iSup_congr (fun i => RankCertificate.map_wedgePiece_equiv f (W i) p)

set_option maxHeartbeats 700000 in
theorem tilted_root_rank {k c a b m L R pL pR : ℕ} (S : Configuration K H (k+1) c)
    (X Y : Submodule K (H×K)) (hx : finrank K X = k+3) (hy : finrank K Y = k+2)
    (hl : Witness (k+2) a b m (min L pL) S.enhanced)
    (hr : ∃ g : RootSlots a b m → (H×K) ≃ₗ[K] (H×K),
      min R pR ≤ finrank K ↥(orbitSum (rootSlots (fun _ => powerPiece X (k+2))
        (fun _ => wedgePiece Y (k+1))
        (fun _ => PureCone.rightTrace S.tilted)) g))
    (hc : Compatible ((pL : ℤ)+pR-L-R) ((pL : ℤ)-L) ((pR : ℤ)-R)) :
    OrdinaryMixedRank K ((H×K)×K) (k+3) (a+b+3*m) 0 (min (L+R) (pL+pR)) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  let I := RootSlots a b m
  let A : I → Submodule K (⋀[K]^(k+3) (H×K)) :=
    rootSlots (fun _ => wedgePiece X (k+2)) (fun _ => wedgePiece Y (k+2)) (fun _ => S.enhanced)
  let B : I → Submodule K (⋀[K]^(k+2) (H×K)) :=
    rootSlots (fun _ => powerPiece X (k+2)) (fun _ => wedgePiece Y (k+1))
      (fun _ => PureCone.rightTrace S.tilted)
  let P : I → Submodule K ((⋀[K]^(k+3) (H×K)) × (⋀[K]^(k+2) (H×K))) :=
    rootSlots (fun _ => (wedgePiece X (k+2)).prod (powerPiece X (k+2)))
      (fun _ => (wedgePiece Y (k+2)).prod (wedgePiece Y (k+1))) (fun _ => S.tilted)
  have hA (i : I) : PureCone.leftTrace (P i) = A i := by
    rcases i with i|i|i
    · exact Submodule.prod_comap_inl _ _
    · exact Submodule.prod_comap_inl _ _
    · exact S.tilted_left
  have hB (i : I) : PureCone.rightTrace (P i) = B i := by
    rcases i with i|i|i
    · exact Submodule.prod_map_snd _ _
    · exact Submodule.prod_map_snd _ _
    · rfl
  let M (g : I → (H×K) ≃ₗ[K] (H×K)) :=
    ⨆ i, (P i).map ((extEquiv (k+3) (g i)).prodCongr (extEquiv (k+2) (g i))).toLinearMap
  have hL g : orbitSum A g ≤ PureCone.leftTrace (M g) := by
    apply iSup_le
    intro i
    rw [← hA i]
    change (PureCone.leftTrace (P i)).map (extEquiv (k+3) (g i)).toLinearMap ≤ _
    rw [← leftTrace_prodMap (P i) (extEquiv (k+3) (g i)) (extEquiv (k+2) (g i))]
    exact Submodule.comap_mono (le_iSup (fun j => (P j).map
      ((extEquiv (k+3) (g j)).prodCongr (extEquiv (k+2) (g j))).toLinearMap) i)
  have hR g : orbitSum B g ≤ PureCone.rightTrace (M g) := by
    apply iSup_le
    intro i
    rw [← hB i]
    change (PureCone.rightTrace (P i)).map (extEquiv (k+2) (g i)).toLinearMap ≤ _
    rw [← rightTrace_prodMap (P i) (extEquiv (k+3) (g i)) (extEquiv (k+2) (g i))]
    exact Submodule.map_mono (le_iSup (fun j => (P j).map
      ((extEquiv (k+3) (g j)).prodCongr (extEquiv (k+2) (g j))).toLinearMap) i)
  obtain ⟨g,hg⟩ := ExteriorOrbit.exists_signed_parent_rank (Module.finBasis K (H×K))
    A B M hL hR (rootLeftOrbit X Y hx hy _ hl) hr hc
  let f (i : I) : ((H×K)×K) ≃ₗ[K] ((H×K)×K) := (g i).prodCongr (LinearEquiv.refl K K)
  let W (i : Fin 3) := (S.planes i).map (LinearMap.inl K H K)
  let U (i : Fin 3) := outside (W i) (if i = 2 then (0,1) else 0)
  let T : Fin a ⊕ Fin b ⊕ (Fin m × Fin 3) → Submodule K ((H×K)×K)
    | .inl i => (X.map (LinearMap.inl K _ K)).map (f (.inl i)).toLinearMap
    | .inr (.inl i) => (outside Y 0).map (f (.inr (.inl i))).toLinearMap
    | .inr (.inr i) => (U i.2).map (f (.inr (.inr i.1))).toLinearMap
  have hU (i) : finrank K (U i) = k+3 := by
    change finrank K (outside (W i) _) = _
    rw [finrank_outside, show finrank K (W i) = k+2 from
      (Submodule.equivMapOfInjective _ LinearMap.inl_injective _).finrank_eq.symm.trans (S.degree i)]
  have hT (i) : finrank K (T i) = k+3 := by
    rcases i with i|i|⟨i,j⟩
    · exact ((f (.inl i)).finrank_map_eq _).trans
        (OrdinaryBlock.finrank_parentPlane (k+1) .insideTangent hx)
    · exact ((f (.inr (.inl i))).finrank_map_eq _).trans
        (OrdinaryBlock.finrank_parentPlane (k+1) .outsideTangent hy)
    · exact ((f (.inr (.inr i))).finrank_map_eq _).trans (hU j)
  have hraw : S.tilted.map (join (H := H×K) (k+2)) =
      ⨆ j : Fin 3, wedgePiece (U j) (k+2) := S.tilted_map
  have hpiece (i : Fin m) :
      moved (H := (H×K)×K) (V := (H×K)×K) (p := k+3)
        (S.tilted.map (join (H := H×K) (k+2))) (f (.inr (.inr i))) =
          ⨆ j : Fin 3, wedgePiece ((U j).map (f (.inr (.inr i))).toLinearMap) (k+2) := by
    let F : ((H×K)×K) ≃ₗ[K] ((H×K)×K) := f (.inr (.inr i))
    have E := congrArg (fun Q : Submodule K (⋀[K]^(k+3) ((H×K)×K)) =>
      moved (H := (H×K)×K) (V := (H×K)×K) (p := k+3) Q F) hraw
    exact E.trans (moved_wedge_iSup (H := (H×K)×K) (k+2) U F)
  have hpIT (i : Fin a) :
      moved (H := (H×K)×K) (V := (H×K)×K) (p := k+3) ((P (.inl i)).map (join (H := H×K) (k+2))) (f (.inl i)) =
        wedgePiece (T (.inl i)) (k+2) :=
    (congrArg (fun Q : Submodule K (⋀[K]^(k+3) ((H×K)×K)) =>
      moved (H := (H×K)×K) (V := (H×K)×K) (p := k+3) Q (f (.inl i))) (ordinary_inside_template (k+2) X).symm).trans
      (RankCertificate.map_wedgePiece_equiv (f (.inl i)) (X.map (LinearMap.inl K (H×K) K)) (k+2))
  have hpOT (i : Fin b) :
      moved (H := (H×K)×K) (V := (H×K)×K) (p := k+3) ((P (.inr (.inl i))).map (join (H := H×K) (k+2))) (f (.inr (.inl i))) =
        wedgePiece (T (.inr (.inl i))) (k+2) :=
    (congrArg (fun Q : Submodule K (⋀[K]^(k+3) ((H×K)×K)) =>
      moved (H := (H×K)×K) (V := (H×K)×K) (p := k+3) Q (f (.inr (.inl i)))) (ordinary_outside_template (k+1) Y).symm).trans
      (RankCertificate.map_wedgePiece_equiv (f (.inr (.inl i))) (outside Y 0) (k+2))
  have hgeom : (M g).map (join (H := H×K) (k+2)) = ⨆ i, wedgePiece (T i) (k+2) := by
    have hm := moved_join_iSup (k := k+2) P g
    change (M g).map (join (k+2)) = ⨆ i, moved (H := (H×K)×K) (V := (H×K)×K) (p := k+3) ((P i).map (join (H := H×K) (k+2))) (f i) at hm
    rw [hm, iSup_sum, iSup_sum, iSup_sum, iSup_sum, iSup_prod]
    have hu (i : Fin m) :
        moved (H := (H×K)×K) (V := (H×K)×K) (p := k+3) ((P (.inr (.inr i))).map (join (H := H×K) (k+2))) (f (.inr (.inr i))) =
        ⨆ j : Fin 3, wedgePiece (T (.inr (.inr (i,j)))) (k+2) := hpiece i
    exact congrArg₂ (· ⊔ ·) (iSup_congr hpIT)
      (congrArg₂ (· ⊔ ·) (iSup_congr hpOT) (iSup_congr hu))
  apply ordinaryMixedRank_of_families (k := k+2) T (fun i : Fin 0 => i.elim0)
  · simp [Nat.mul_comm, Nat.add_assoc]
  · simp
  · exact hT
  · exact fun i => i.elim0
  · have he : (⨆ j : Fin 0, wedgePiece (j.elim0 : Submodule K ((H×K)×K)) (k+2)) = ⊥ :=
      iSup_of_empty _
    rw [he, sup_bot_eq, ← hgeom,
      ← (Submodule.equivMapOfInjective _ (join_injective _) _).finrank_eq]
    exact hg

set_option maxHeartbeats 2000000 in
/-- The lifted root fits the canonical templates in both children. -/
theorem unit_root_oriented {a b m L R pL pR : ℕ} (l j : ℕ)
    (hl : UnitMixedRank K (l+5) (j+4) a b m .enhanced (min L pL))
    (hr : UnitMixedRank K (j+5) (l+4) b a m .tangent (min R pR))
    (hc : Compatible ((pL : ℤ)+pR-L-R) ((pL : ℤ)-L) ((pR : ℤ)-R)) :
    min (L+R) (pL+pR) ≤ fullGenericRank K (l+4) (l+5+(j+5)) (a+b+3*m) := by
  let V := Coordinates K (Fin 8 → K) (l+j)
  let H := V × K
  let S := extendedConfiguration K l j
  let W (i : Fin 3) : Submodule K H := (S.planes i).map (LinearMap.inl K V K)
  have hd : finrank K H = (l+4)+(j+5) := by
    change finrank K (V × K) = _
    rw [Module.finrank_prod, Module.finrank_self,
      show finrank K V = (l+3)+1+(j+4) from S.ambient]
    omega
  have hW (i : Fin 3) : finrank K (W i) = l+4 :=
    (Submodule.equivMapOfInjective _ LinearMap.inl_injective _).finrank_eq.symm.trans (S.degree i)
  let vol : (⋀[K]^(finrank K H) H) ≃ₗ[K] K :=
    LinearEquiv.ofFinrankEq _ _ (by rw [exteriorPower.finrank_eq, Nat.choose_self, Module.finrank_self])
  let D := complementDuality vol hd.symm
  let Q : Submodule K (⋀[K]^(j+5) (Dual K H)) :=
    (⨆ i, wedgePiece (W i) (l+3)).map D.toLinearMap
  have hQ : OrbitRelated (templateAt K (j+5) (l+4) .tangent) Q := by
    have h : OrbitRelated (H := Coordinates K (Fin 8 → K) (j+1+l)) (V := Dual K H) (p := j+5)
        (⨆ i, wedgePiece ((extendedConfiguration K (j+1) l).planes i) (j+4)) Q := by
      let E : Coordinates K (Fin 8 → K) (j+1+l) ≃ₗ[K] Dual K H := extendedDual K l (j+1)
      refine ⟨E, ?_⟩
      unfold Q
      rw [Submodule.map_iSup, Submodule.map_iSup]
      apply iSup_congr
      intro i
      rw [RankCertificate.map_wedgePiece_equiv]
      have hE : ((extendedConfiguration K (j+1) l).planes i).map E.toLinearMap =
          (W i).dualAnnihilator := extendedDual_planes K l (j+1) i
      rw [hE]
      exact (map_tangent_complementDuality vol hd.symm _ (hW i)).symm
    exact (tangent_template_raw K (j+1) l).symm.trans h
  let eL : ExteriorSquare.Coord K (l+5+(j+4)) ≃ₗ[K] H :=
    LinearEquiv.ofFinrankEq _ _ ((ExteriorSquare.finrank_coord _ _).trans (by omega))
  let eR : ExteriorSquare.Coord K (j+5+(l+4)) ≃ₗ[K] Dual K H :=
    LinearEquiv.ofFinrankEq _ _ (by rw [ExteriorSquare.finrank_coord, Subspace.dual_finrank_eq, hd]; omega)
  have hL : Witness (l+4) a b m (min L pL) S.enhanced :=
    ((unitMixedRank_iff_witness (K := K) (show Available (l+5) (j+4) .enhanced from
      ⟨by omega,by omega⟩)).mp hl).transport_related eL (enhanced_template_raw K l j).symm
  have hR : Witness (j+4) b a m (min R pR) Q :=
    ((unitMixedRank_iff_witness (K := K) (show Available (j+5) (l+4) .tangent from
      ⟨by omega,by omega⟩)).mp hr).transport_related eR hQ
  obtain ⟨X,hX⟩ := plane_of_dimension (K := K) (H := H) (l+5) (by omega)
  obtain ⟨Y,hY⟩ := plane_of_dimension (K := K) (H := H) (l+4) (by omega)
  have ht := rootRightOrbit vol hd.symm X Y hX hY W hW hR
  have htr : PureCone.rightTrace S.tilted = ⨆ i, wedgePiece (W i) (l+3) := S.tilted_right
  rw [← htr] at ht
  have rank := tilted_root_rank S X Y hX hY hL ht hc
  let e : (H × K) ≃ₗ[K] ExteriorSquare.Coord K (l+5+(j+5)) :=
    LinearEquiv.ofFinrankEq (R := K) (H×K) (ExteriorSquare.Coord K (l+5+(j+5))) (by
      rw [Module.finrank_prod, Module.finrank_self, ExteriorSquare.finrank_coord, hd]
      omega)
  exact rank_le_generic_of_tangents (rank.map e)

end
end BDD.GeneralDegree.UnitTransfer

namespace BDD.GeneralDegree

open UnitTransfer
@[expose] public section

set_option maxHeartbeats 1200000 in
theorem RootStep.sound_unit {K : Type*} [Field K] [CharZero K] {key : RootKey} {step : RootStep}
    {left right : MixedState} {m : ℕ}
    (hq : 5 ≤ step.orientedDegree key) (hh : 5 ≤ step.orientedHeight key)
    (hb : step.blocks = unitBlocks m) (checked : step.check key = some (left,right))
    (hl : UnitAchieves K left) (hr : UnitAchieves K right) : AchievesRoot K key := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  let q := step.orientedDegree key
  let h := step.orientedHeight key
  let a := step.inside
  let b := step.outside
  let L := capacity q (h-1)
  let R := capacity h (q-1)
  let PL := unitNominal q (h-1) a (b-3*m) m .enhanced
  let PR := unitNominal h (q-1) (b-3*m) a m .tangent
  have F := rootFacts hq hh hb checked
  rw [F.left_eq] at hl
  rw [F.right_eq] at hr
  have hPL : (PL : ℤ) = L+step.leftOffset := F.left_balance
  have hPR : (PR : ℤ) = R+step.rightOffset := F.right_balance
  have hsum : q+h = key.degree+key.height := by
    cases hs : step.swap <;> simp [q,h,RootStep.orientedDegree,RootStep.orientedHeight,hs,Nat.add_comm]
  have hcap : L+R = key.ambient := by
    have hs : capacity h (q-1) = capacity (q-1) h := by
      simp only [← replayCapacity_eq,replayCapacity,Nat.add_comm h (q-1),min_comm h (q-1)]
    change capacity q (h-1)+capacity h (q-1) = _
    rw [hs, UniformMixed.capacity_split (by omega) (by omega)]
    cases hs : step.swap <;> simp [q,h,RootStep.orientedDegree,RootStep.orientedHeight,hs,RootKey.ambient]
    rw [← replayCapacity_eq, ← replayCapacity_eq, replayCapacity, replayCapacity,
      Nat.add_comm key.height key.degree, min_comm key.height key.degree]
  have hnom : PL+PR = key.nominal := by
    have he := F.compatible.1
    omega
  have hbud : Compatible ((PL : ℤ)+PR-L-R) ((PL : ℤ)-L) ((PR : ℤ)-R) := by
    rw [show (PL : ℤ)+PR-L-R = (key.nominal : ℤ)-key.ambient by omega,
      show (PL : ℤ)-L = step.leftOffset by omega, show (PR : ℤ)-R = step.rightOffset by omega]
    exact F.compatible
  have horder : a+(b-3*m)+3*m = key.order := by
    have j := F.units_le
    have eq := F.order_eq
    change 3*m ≤ b at j
    change a+b = key.order at eq
    omega
  have hG : min key.ambient key.nominal ≤ fullGenericRank K (q-1) (q+h) key.order := by
    have hleft : UnitMixedRank K q (h-1) a (b-3*m) m .enhanced (min L PL) := unitAchieves_rank hl
    have hright : UnitMixedRank K h (q-1) (b-3*m) a m .tangent (min R PR) := unitAchieves_rank hr
    clear hl hr F
    obtain ⟨l,ql⟩ : ∃ l,q=l+5 := ⟨q-5,by omega⟩
    obtain ⟨j,hj⟩ : ∃ j,h=j+5 := ⟨h-5,by omega⟩
    rw [ql,hj] at hleft hright ⊢
    have hh := unit_root_oriented l j hleft hright hbud
    rwa [hcap,hnom,horder] at hh
  rw [hsum] at hG
  unfold AchievesRoot
  cases hs : step.swap
  · simpa [q,RootStep.orientedDegree,hs] using hG
  · have he : (key.degree-1)+1+((q-1)+1) = key.degree+key.height := by
      have fo : h = key.degree := by simp [h,RootStep.orientedHeight,hs]
      have so : q = key.height := by simp [q,RootStep.orientedDegree,hs]
      omega
    rw [rank_profile_dual he]
    exact hG

end
end BDD.GeneralDegree
