module

public import BDdGLeanFormalization.GeneralDegree.CubicCommonLine
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.ProxyPlacement
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.Gr43Plans
import Mathlib.Tactic

open Module Set exteriorPower exteriorPower.Hyperplane ExteriorSquare

namespace BDD.GeneralDegree.CubicAlternative

open FixedRectangular PacketData

@[expose] public section

/-- The ordered tangent group on a common transverse line and the given
two-plane bases. -/
noncomputable def transverseTangentGroup {K H : Type*} [Field K] [AddCommGroup H] [Module K H]
    {s : ℕ} (X : Fin s → Submodule K H) : Submodule K (⋀[K]^3 (H × K)) :=
  ⨆ i, wedgePiece (outside (X i) 0) 2

/-- In the single-group common-line peel, simultaneous frame genericity
gives independent pair rows and both rank bounds. The selected pair rows
are then placed by one ambient automorphism of the whole marked group. -/
theorem single_common_line_peel {K : Type*} [Field K] [Infinite K] {n a s c b x l r : ℕ}
    (hn : 6 ≤ n) (hs : 2*s ≤ n)
    (X : Fin s → Submodule K (Fin n → K)) (hX : ∀ i, finrank K (X i) = 2)
    (hspan : 2*s ≤ finrank K ↥(⨆ i, X i))
    (hL : CubicMixedRank (⊥ : Submodule K (⋀[K]^3 (Fin n → K))) a (s+c) b l)
    (he : l = ordinaryCubicNominal n a (s+c) b)
    (hcap : l+x ≤ n.choose 3)
    (hR : ∃ f : CommonLine.Frames (Fin n → K) a s c b x, r ≤ finrank K (CommonLine.right (K := K) f)) :
    CubicMixedRank (transverseTangentGroup X) a c (b+x) (l+x+r) := by
  let H := Fin n → K
  have hN : finrank K H = n := finrank_coord _ _
  obtain ⟨v,hv,hr⟩ := hL
  have hupper := cubicMixed_finrank_le (⊥ : Submodule K (⋀[K]^3 H)) (by rwa [hN]) v hv
  rw [bot_sup_eq] at hr
  rw [bot_sup_eq,finrank_bot,zero_add,hN] at hupper
  change _ ≤ ordinaryCubicNominal n a (s+c) b at hupper
  rw [← he] at hupper
  have hleft := CommonLine.left_witness (x := x) ⟨v,le_antisymm hupper hr⟩ (by
    rw [exteriorPower.finrank_eq,hN]
    exact hcap)
  obtain ⟨f,hf,hI,_,_,hpr⟩ := CommonLine.simultaneous (show 4 ≤ n by omega) hs
    (by obtain ⟨g,hg⟩ := hleft; exact ⟨g,hg.ge⟩) hR
  let w (i : Fin s) (j : Fin 2) := f (.inr (.inl i)) j
  have hw : LinearIndependent K (fun z : Σ _ : Fin s, Fin 2 => w z.1 z.2) :=
    hI.comp (Equiv.sigmaEquivProd _ _) (Equiv.sigmaEquivProd _ _).injective
  have hsum : (∑ i : Fin s, 2) ≤ finrank K ↥(⨆ i, X i) := by
    simpa [Nat.mul_comm] using hspan
  obtain ⟨g,hg⟩ := place_group_of_full_frames X hX hsum (LinearEquiv.refl K H) w hw
  let e : (H × K) ≃ₗ[K] (H × K) := g.prodCongr (LinearEquiv.refl K K)
  let P := CommonLine.plane (K := K) f
  have hp (i : CommonLine.Index a s c b x) : finrank K (P i) = (CommonLine.tag i).length 2 :=
    (finrank_span_eq_card (hf i)).trans (Fintype.card_fin _)
  let F := LinearMap.inl K H K
  let T (i : Fin a) := (P (.inl i)).map F
  let C (i : Fin c) := (P (.inr (.inr (.inl i)))).map F
  let B₁ (i : Fin b) := (P (.inr (.inr (.inr (.inl i))))).map F
  let B₂ (i : Fin x) := outside (P (.inr (.inr (.inr (.inr i))))) 0
  let B : Fin (b+x) → Submodule K (H × K) := Fin.addCases B₁ B₂
  let Q := transverseTangentGroup X
  have hmap (A : Submodule K H) : finrank K (A.map F) = finrank K A :=
    (Submodule.equivMapOfInjective F LinearMap.inl_injective A).finrank_eq.symm
  have hT (i : Fin a) : finrank K (T i) = 3 := (hmap _).trans (hp (.inl i))
  have hC (i : Fin c) : finrank K (C i) = 2 := (hmap _).trans (hp (.inr (.inr (.inl i))))
  have hB (i : Fin (b+x)) : finrank K (B i) = 4 := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [show B (j.castAdd x) = B₁ j from Fin.addCases_left ..]
      exact (hmap _).trans (hp (.inr (.inr (.inr (.inl j)))))
    · rw [show B (j.natAdd b) = B₂ j from Fin.addCases_right ..]
      change finrank K (outside _ _) = 4
      rw [finrank_outside]
      exact congrArg (·+1) (hp (.inr (.inr (.inr (.inr j)))))
  have hQ : Q.map (exteriorPower.map 3 e.toLinearMap) =
      ⨆ i, wedgePiece (outside (P (.inr (.inl i))) 0) 2 := by
    change (⨆ i, wedgePiece (outside (X i) 0) 2).map _ = _
    rw [Submodule.map_iSup]
    apply iSup_congr
    intro i
    rw [RankCertificate.map_wedgePiece_equiv]
    change wedgePiece ((outside (X i) 0).map (g.prodCongr (LinearEquiv.refl K K)).toLinearMap) 2 = _
    rw [UnitTransfer.outside_mapProd,hg]
    rfl
  have hparent : CommonLine.parent (K := K) f =
      Q.map (exteriorPower.map 3 e.toLinearMap) ⊔ (((⨆ i, wedgePiece (T i) 2) ⊔
        (⨆ i, wedgePiece (C i) 2)) ⊔ ⨆ i, powerPiece (B i) 3) := by
    rw [hQ,CommonLine.parent]
    simp only [iSup_sum]
    change (⨆ i, wedgePiece (T i) 2) ⊔ ((⨆ i, wedgePiece (outside (P (.inr (.inl i))) 0) 2) ⊔
      ((⨆ i, wedgePiece (C i) 2) ⊔ ((⨆ i, powerPiece (B₁ i) 3) ⊔ (⨆ i, powerPiece (B₂ i) 3)))) = _
    rw [PureCone.iSup_partition (fun i : Fin (b+x) => powerPiece (B i) 3)]
    simp only [B,Fin.addCases_left,Fin.addCases_right]
    generalize (⨆ i, wedgePiece (T i) 2) = T'
    generalize (⨆ i, wedgePiece (C i) 2) = C'
    generalize (⨆ i, powerPiece (B₁ i) 3) = B₁'
    generalize (⨆ i, powerPiece (B₂ i) 3) = B₂'
    generalize (⨆ i, wedgePiece (outside (P (.inr (.inl i))) 0) 2) = Q'
    ac_rfl
  have hout : CubicMixedRank (Q.map (exteriorPower.map 3 e.toLinearMap)) a c (b+x) (l+x+r) :=
    (cubicMixedRank_iff_planes_with_background _).mpr ⟨T,C,B,hT,hC,hB,hparent ▸ hpr⟩
  have hfinal := hout.map_equiv e.symm
  have he' : (Q.map (exteriorPower.map 3 e.toLinearMap)).map
      (exteriorPower.map 3 e.symm.toLinearMap) = Q :=
    (Submodule.map_symm_eq_iff (UnitTransfer.extEquiv 3 e)).mpr rfl
  rwa [he'] at hfinal


def coordinatePairRows {s n : ℕ} (h : 2*s ≤ n) :
    (Σ _ : Fin s, Fin 2) ↪ Fin n :=
  (Equiv.sigmaEquivProd (Fin s) (Fin 2)).toEmbedding.trans
    (finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb (by omega)))

/-- Pair planes on the first twice-as-many coordinate axes. -/
noncomputable def coordinatePairPlanes (K : Type*) [Field K] {s n : ℕ} (h : 2*s ≤ n)
    (i : Fin s) : Submodule K (Fin n → K) :=
  Submodule.span K (range fun j : Fin 2 => Pi.basisFun K (Fin n) (coordinatePairRows h ⟨i,j⟩))

theorem coordinatePairPlanes_dims (K : Type*) [Field K] {s n : ℕ} (h : 2*s ≤ n) :
    (∀ i, finrank K (coordinatePairPlanes K h i) = 2) ∧
      finrank K ↥(⨆ i, coordinatePairPlanes K h i) = 2*s := by
  let f := coordinatePairRows h
  let b := Pi.basisFun K (Fin n)
  have hf := b.linearIndependent.comp f f.injective
  constructor
  · intro i
    have hi : Function.Injective (fun j : Fin 2 => (⟨i,j⟩ : Σ _ : Fin s, Fin 2)) := fun j k e => by
      simpa using (Sigma.mk.inj_iff.mp e).2
    exact (finrank_span_eq_card (hf.comp _ hi)).trans (Fintype.card_fin _)
  · change finrank K ↥(⨆ i, Submodule.span K (range fun j : Fin 2 => b (f ⟨i,j⟩))) = _
    rw [← span_group_frame (fun i j => b (f ⟨i,j⟩))]
    change finrank K (Submodule.span K (range ((⇑b) ∘ (⇑f)))) = _
    rw [finrank_span_eq_card hf]
    simp [Fintype.card_sigma,Nat.mul_comm]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
/-- Source 8712 removes the actual common line of its size-three tangent group. -/
theorem plan8712 {K : Type*} [Field K] [CharZero K] (hc : BDD.Computations.ComputeOK) :
    CubicMixedRank (transverseTangentGroup
      (coordinatePairPlanes K (s := 3) (n := 37) (by decide))) allPlans[83]!.spec.a
      allPlans[83]!.spec.c allPlans[83]!.spec.b allPlans[83]!.spec.nominal := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  let X := coordinatePairPlanes K (s := 3) (n := 37) (by decide)
  have ⟨hX,hspan⟩ := coordinatePairPlanes_dims K (s := 3) (n := 37) (by decide)
  have hv : OrdinaryCubicIndependent K 37 64 11 27 :=
    ordinaryPrefixCheck_sound hc (p := allPlans[82]!) (by decide +kernel)
  have hgroup : finrank K ↥(⨆ i, wedgePiece (X i) 1) = 201 := by
    change finrank K ↥(⨆ i, wedgePiece (coordinatePairPlanes K (s := 3) (n := 37) (by decide) i) 1) = _
    rw [iSup_square_wedge,finrank_wedgePiece,hspan,finrank_coord,
      Nat.choose_eq_fast_choose]
    decide +kernel
  obtain ⟨A,W,hA,hW,hw⟩ := commonLine_right_rank X 152 8
    (by rw [finrank_coord,hspan]; decide)
    (by rw [finrank_coord,hspan]; decide)
    (by rw [finrank_coord,hspan,Nat.choose_eq_fast_choose]; decide +kernel)
  rw [hgroup] at hw
  have hright := CommonLine.right_witness (a := 64) (x := 88) (b := 27) X hX W hW A hA hw
  change CubicMixedRank (transverseTangentGroup X) 64 8 (27+88) (7085+88+665)
  exact single_common_line_peel (by decide) (by decide) X hX (by rw [hspan]) hv rfl
    (by rw [Nat.choose_eq_fast_choose]; decide +kernel)
    (by obtain ⟨f,hf⟩ := hright; exact ⟨f,hf.ge⟩)

end
end BDD.GeneralDegree.CubicAlternative
