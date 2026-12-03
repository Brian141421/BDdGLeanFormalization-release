module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.OrdinaryCubic
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.PairedCore
public import BDdGLeanFormalization.GeneralDegree.Multiway.ReplayPaths
import Mathlib.Tactic

open Module Set exteriorPower PureCone

namespace BDD.GeneralDegree.CubicAlternative

open FixedRectangular Multiway

@[expose] public section

variable {K H : Type*} [Field K] [AddCommGroup H] [Module K H] [FiniteDimensional K H]

/-- In height three, complementary duality gives the actual paired-terminal
right frames when the terminal has no paired flags. -/
theorem dual_paired_zero_right {a t c beta r : ℕ} (hn : finrank K H = a+5)
    (hr : (finrank K H).choose 3 ≤ r+beta)
    (h : CubicMixedRank (⊥ : Submodule K (⋀[K]^3 (Dual K H))) t 0 c r) :
    ∃ f : PairedMixed.Frames H a t beta c 0,
      (finrank K H).choose 3 ≤ finrank K (PairedMixed.right (K := K) f) := by
  obtain ⟨T,C,B,hT,_,hB,ht⟩ := cubicMixedRank_iff_planes.mp h
  let S := (⨆ i, wedgePiece (T i) 2) ⊔ (⨆ i, powerPiece (B i) 3)
  have hS : r ≤ finrank K S := by
    have hz : (⨆ i : Fin 0, wedgePiece (C i) 2) = ⊥ := iSup_of_empty _
    rw [hz,sup_bot_eq] at ht
    exact ht
  have hD := Subspace.dual_finrank_eq (K := K) (V := H)
  obtain ⟨W,hW,hw⟩ := radial_padding (by omega : 3 ≤ finrank K (Dual K H)) S beta
  rw [exteriorPower.finrank_eq,hD,min_eq_left (hr.trans (Nat.add_le_add_right hS _))] at hw
  let T' (i : Fin t) := (T i).dualCoannihilator
  let B' (i : Fin c) := (B i).dualCoannihilator
  let W' (i : Fin beta) := (W i).dualCoannihilator
  have hT' (i) : finrank K (T' i) = a+2 := by
    unfold T'
    have he := Subspace.finrank_add_finrank_dualCoannihilator_eq (T i)
    have hi := hT i
    omega
  have hB' (i) : finrank K (B' i) = a+1 := by
    unfold B'
    have he := Subspace.finrank_add_finrank_dualCoannihilator_eq (B i)
    have hi := hB i
    omega
  have hW' (i) : finrank K (W' i) = a+2 := by
    unfold W'
    have he := Subspace.finrank_add_finrank_dualCoannihilator_eq (W i)
    have hi := hW i
    omega
  choose tf htf using fun i => HyperplaneStep.frame_of_plane (hT' i)
  choose bf hbf using fun i => HyperplaneStep.frame_of_plane (hB' i)
  choose wf hwf using fun i => HyperplaneStep.frame_of_plane (hW' i)
  let f : PairedMixed.Frames H a t beta c 0
    | .inl i => tf i
    | .inr (.inl i) => wf i
    | .inr (.inr (.inl i)) => bf i
    | .inr (.inr (.inr i)) => i.elim0
  let vol : (⋀[K]^(finrank K H) H) ≃ₗ[K] K :=
    LinearEquiv.ofFinrankEq _ _ (by rw [exteriorPower.finrank_eq,Nat.choose_self,Module.finrank_self])
  have hsum : (a+2)+3 = finrank K H := by omega
  let D := complementDuality vol hsum
  refine ⟨f,?_⟩
  have hform : PairedMixed.right (K := K) f =
      (⨆ i, wedgePiece (T' i) (a+1)) ⊔
        ((⨆ i, powerPiece (W' i) (a+2)) ⊔ ⨆ i, wedgePiece (B' i) (a+1)) := by
    simp only [PairedMixed.right,PairedMixed.tangentSlope,HyperplaneStep.right,iSup_sum,
      HyperplaneStep.rightBlock,HyperplaneStep.slopePlane,f,htf,hwf,hbf,iSup_of_empty,sup_bot_eq]
  have heT (i : Fin t) : (wedgePiece (T' i) (a+1)).map D.toLinearMap = wedgePiece (T i) 2 := by
    change (wedgePiece (T' i) (a+1)).map (complementDuality vol hsum).toLinearMap = _
    rw [map_tangent_complementDuality vol hsum _ (hT' i),Subspace.dualCoannihilator_dualAnnihilator_eq]
  have heB (i : Fin c) : (wedgePiece (B' i) (a+1)).map D.toLinearMap = powerPiece (B i) 3 := by
    change (wedgePiece (B' i) (a+1)).map (complementDuality vol hsum).toLinearMap = _
    rw [map_cone_complementDuality vol hsum _ (hB' i),Subspace.dualCoannihilator_dualAnnihilator_eq]
  have heW (i : Fin beta) : (powerPiece (W' i) (a+2)).map D.toLinearMap = powerPiece (W i) 3 := by
    change (powerPiece (W' i) (a+2)).map (complementDuality vol hsum).toLinearMap = _
    rw [map_radial_complementDuality vol hsum _ (hW' i),Subspace.dualCoannihilator_dualAnnihilator_eq]
  have he : (PairedMixed.right (K := K) f).map D.toLinearMap =
      S ⊔ ⨆ i, powerPiece (W i) 3 := by
    simp only [hform,Submodule.map_sup,Submodule.map_iSup,heT,heB,heW,S]
    ac_rfl
  rw [← D.finrank_map_eq (PairedMixed.right (K := K) f),he,hw]

/-- Apply the shared-frame paired assembly to the actual dual cubic witness. -/
theorem paired_zero_dual_achieves [CharZero K] (hc : BDD.Computations.ComputeOK)
    {s : MixedState} {beta c : ℕ} (hh : s.height = 3)
    (checked : Terminal.pairedCore s beta 0 c = true)
    (h : OrdinaryCubicIndependent K (s.degree+2) s.tangents 0 c) :
    CorrelatedAchieves K s := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  obtain ⟨hb,_,hv,hq,_,_,_⟩ := Terminal.pairedCore_facts checked
  let H := ExteriorSquare.Coord K (s.degree+s.height-1)
  have hd : finrank K H = s.degree+2 := by
    rw [ExteriorSquare.finrank_coord,hh]
    omega
  let e : (Fin (s.degree+2) → K) ≃ₗ[K] Dual K H :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Subspace.dual_finrank_eq,hd]; simp)
  have h' := h.map_equiv e
  rw [Submodule.map_bot] at h'
  have hbud := Terminal.pairedCore_right_budget checked
  have hN : capacity (s.degree-1) s.height = (finrank K H).choose 3 := by
    rw [hd,capacity,hh,← show s.degree-1+3 = s.degree+2 by omega]
    exact Nat.choose_symm_add
  have hsize : tangentSize (s.degree-1) s.height = 3*(s.degree+2)-8 := by
    rw [hh,tangentSize]
    omega
  have hR : (finrank K H).choose 3 ≤ ordinaryCubicNominal (s.degree+2) s.tangents 0 c + beta := by
    rw [← hN,← hbud]
    simp only [Terminal.pairedRight,RightSystem.nominal,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil]
    rw [hsize,hh]
    simp [ordinaryCubicNominal, Nat.mul_comm c 4]
  have hright := dual_paired_zero_right (a := s.degree-3) (by rw [hd]; omega) hR h'
  rw [← hN] at hright
  have fill := Terminal.pairedCore_fills_of_actual_right checked
    ((BDD.Computations.cubic_and_pure_cone_of_computations (K := K) hc).2 _ _ hq) hright
  apply (correlatedAchieves_iff_fixed K (by rw [hb]; rfl)).mpr
  apply (fixedAchieves_iff_ordinary K hb hv).mpr
  exact OrdinaryMixedFills.achieves hb fill


/-- In degree four the right exterior degree is three without dualizing.
A full cubic witness supplies the actual zero-pair frames. -/
theorem direct_paired_zero_right {t c beta r : ℕ} (hn : 3 ≤ finrank K H)
    (hr : (finrank K H).choose 3 ≤ r+beta)
    (h : CubicMixedRank (⊥ : Submodule K (⋀[K]^3 H)) t c 0 r) :
    ∃ f : PairedMixed.Frames H 1 t beta c 0,
      (finrank K H).choose 3 ≤ finrank K (PairedMixed.right (K := K) f) := by
  obtain ⟨T,C,B,hT,hC,_,ht⟩ := cubicMixedRank_iff_planes.mp h
  let S := (⨆ i, wedgePiece (T i) 2) ⊔ (⨆ i, wedgePiece (C i) 2)
  have hS : r ≤ finrank K S := by
    have hz : (⨆ i : Fin 0, powerPiece (B i) 3) = ⊥ := iSup_of_empty _
    rwa [hz,sup_bot_eq] at ht
  obtain ⟨W,hW,hw⟩ := radial_padding hn S beta
  rw [exteriorPower.finrank_eq,min_eq_left (hr.trans (Nat.add_le_add_right hS _))] at hw
  choose tf htf using fun i => HyperplaneStep.frame_of_plane (hT i)
  choose cf hcf using fun i => HyperplaneStep.frame_of_plane (hC i)
  choose wf hwf using fun i => HyperplaneStep.frame_of_plane (hW i)
  let f : PairedMixed.Frames H 1 t beta c 0
    | .inl i => tf i
    | .inr (.inl i) => wf i
    | .inr (.inr (.inl i)) => cf i
    | .inr (.inr (.inr i)) => i.elim0
  refine ⟨f,?_⟩
  have he : PairedMixed.right (K := K) f = S ⊔ ⨆ i, powerPiece (W i) 3 := by
    simp only [PairedMixed.right,PairedMixed.tangentSlope,HyperplaneStep.right,iSup_sum,
      HyperplaneStep.rightBlock,HyperplaneStep.slopePlane,f,htf,hwf,hcf,iSup_of_empty,sup_bot_eq,S]
    change (⨆ i, wedgePiece (T i) 2) ⊔ ((⨆ i, powerPiece (W i) 3) ⊔ ⨆ i, wedgePiece (C i) 2) =
      ((⨆ i, wedgePiece (T i) 2) ⊔ (⨆ i, wedgePiece (C i) 2)) ⊔ ⨆ i, powerPiece (W i) 3
    ac_rfl
  rw [he,hw]

/-- Shared-frame soundness for the direct paired terminal with no flags. -/
theorem paired_zero_direct_achieves [CharZero K] (hc : BDD.Computations.ComputeOK)
    {s : MixedState} {beta c : ℕ} (hd : s.degree = 4)
    (checked : Terminal.pairedCore s beta 0 c = true)
    (h : OrdinaryCubicIndependent K (s.degree+s.height-1) s.tangents c 0) :
    CorrelatedAchieves K s := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  obtain ⟨hb,_,hv,hq,hh,_,_⟩ := Terminal.pairedCore_facts checked
  let H := ExteriorSquare.Coord K (s.degree+s.height-1)
  have hdim : finrank K H = s.degree+s.height-1 := ExteriorSquare.finrank_coord K _
  have hbud := Terminal.pairedCore_right_budget checked
  have hN : capacity (s.degree-1) s.height = (finrank K H).choose 3 := by
    rw [hdim,capacity,hd]
    congr 1; omega
  have hR : (finrank K H).choose 3 ≤
      ordinaryCubicNominal (s.degree+s.height-1) s.tangents c 0 + beta := by
    rw [← hN,← hbud]
    simp only [Terminal.pairedRight,RightSystem.nominal,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil]
    rw [hd]
    simp [ordinaryCubicNominal,tangentSize,show 3*(3+s.height)-8 = 3*s.height+1 by omega,
      show 3+s.height-2 = s.height+1 by omega]
  have hright := direct_paired_zero_right (by omega : 3 ≤ finrank K H) hR h
  rw [← hN] at hright
  have ha : s.degree-3 = 1 := by omega
  have hr' : ∃ f : PairedMixed.Frames H (s.degree-3) s.tangents beta c 0,
      capacity (s.degree-1) s.height ≤ finrank K (PairedMixed.right (K := K) f) := by
    rw [ha]
    exact hright
  have fill := Terminal.pairedCore_fills_of_actual_right checked
    ((BDD.Computations.cubic_and_pure_cone_of_computations (K := K) hc).2 _ _ hq) hr'
  apply (correlatedAchieves_iff_fixed K (by rw [hb]; rfl)).mpr
  apply (fixedAchieves_iff_ordinary K hb hv).mpr
  exact OrdinaryMixedFills.achieves hb fill

end
end BDD.GeneralDegree.CubicAlternative
