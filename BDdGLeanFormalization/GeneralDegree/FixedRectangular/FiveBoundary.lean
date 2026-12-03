module

public import BDdGLeanFormalization.GeneralDegree.FixedRectangular.SplitModels
public import BDdGLeanFormalization.GeneralDegree.FixedRectangular.ReplayFacts
public import BDdGLeanFormalization.GeneralDegree.SmallBlocks.ConeSoundness
import Mathlib.Tactic

/-! The actual FIVE cone in degree four and the checked affine return. -/

open Module exteriorPower exteriorPower.Hyperplane ExteriorSquare

namespace BDD.GeneralDegree.FixedRectangular

open UnitTransfer SmallBlocks

@[expose] public section

/-- When the hyperplane is the original three-plane ambient, splitting
along the motion produces the entire radial-plus-relation right trace. -/
noncomputable def fiveEnhanced_boundary (K : Type*) [Field K] [CharZero K] {h : ℕ} (hh : 6 ≤ h) :
    SplitModel K (Coordinates K (Fin 7 → K) (0+(h-4)))
      (Coord K (4+h)) (Coord K (4+(h-1))) (k := 2)
      (fixedTemplateAt K 4 h .enhanced false .five)
      (fixedTemplateAt K 4 (h-1) .cone false .five) 8 true := by
  let S := ofThree (SmallBlocks.Five.configuration K)
  let E := S.extended 0 (h-4)
  let H := Coordinates K (Fin 7 → K) (0+(h-4))
  have hn : finrank K H = 4+(h-1) := E.ambient.trans (by omega)
  refine ⟨⨆ i, wedgePiece (E.planes i) 3, E.radialExtra, ?_, E.radial_relation, ?_⟩
  · have he : fixedTemplateAt K 4 h .enhanced false .five =
        S.enhancedTemplate (q := 4) (h := h) (by decide) (by omega) := by
      simp [fixedTemplateAt, S, Configuration.template, show 4 ≤ h by omega]
    rw [he]
    have hn' : finrank K (H×K) = 4+h := by rw [Module.finrank_prod, Module.finrank_self,hn]; omega
    rw [enhanced_normal_form S _ _ (show 0=4-(1+3) from rfl) rfl rfl hn']
    exact placePiece_related E.enhanced hn'
  · intro _
    have htemp : fixedTemplateAt K 4 (h-1) .cone false .five =
        SmallBlocks.coneTemplate K (h-1) .five := by
      simp [fixedTemplateAt, show 5 ≤ h-1 by omega]
    rw [htemp]
    have hp (i : Fin 3) : E.planes i =
        (fivePlane K i).map (complementIncl 0 (h-4)) := by
      rw [Configuration.extended_planes_map]
      exact congrArg (fun U => U.map (complementIncl 0 (h-4))) (fiveConfiguration_planes K i)
    let e : H ≃ₗ[K] Coord K (4+(h-1)) :=
      LinearEquiv.ofFinrankEq _ _ (hn.trans (finrank_coord K _).symm)
    change OrbitRelated (⨆ i, wedgePiece (E.planes i) 3)
      (⨆ i, wedgePiece ((fivePlane K i).map (includeCoordinates K 7 (4+(h-1)))) 3)
    simp_rw [hp]
    exact embedded_wedge_orbits e _ _ (complementIncl_injective 0 (h-4))
      (includeCoordinates_injective K (by omega)) (fivePlane K) 3

/-- At the FIVE boundary the old cone representative and the canonical
zero-common extension lie in the same actual block orbit. -/
theorem fiveCone_related (K : Type*) [Field K] [CharZero K] {h : ℕ} (hh : 5 ≤ h) :
    OrbitRelated
      ((ofThree (SmallBlocks.Five.configuration K)).template 4 h .cone false)
      (fixedTemplateAt K 4 h .cone false .five) := by
  let S := ofThree (SmallBlocks.Five.configuration K)
  let b := h+1-4
  let E := S.extended 0 b
  let H := Coordinates K (Fin 7 → K) (0+b)
  have hn : finrank K H = 4+h := E.ambient.trans (by omega)
  change OrbitRelated (S.template 4 h .cone false) _
  have hm : S.template 4 h .cone false = S.coneTemplate (q := 4) (h := h)
      (by decide) (by omega) := by
    simp [S, Configuration.template, show 4 ≤ h+1 by omega]
  rw [hm, cone_normal_form S _ _ (show 0 = 4-(1+3) from rfl) rfl rfl hn]
  have htemp : fixedTemplateAt K 4 h .cone false .five = SmallBlocks.coneTemplate K h .five := by
    simp [fixedTemplateAt, hh]
  rw [htemp]
  refine (placePiece_related _ hn).symm.trans ?_
  have hp (i : Fin 3) : E.planes i = (fivePlane K i).map (complementIncl 0 b) := by
    rw [Configuration.extended_planes_map]
    exact congrArg (fun U => U.map (complementIncl 0 b)) (fiveConfiguration_planes K i)
  let e : H ≃ₗ[K] Coord K (4+h) := LinearEquiv.ofFinrankEq _ _ (hn.trans (finrank_coord K _).symm)
  change OrbitRelated (⨆ i, wedgePiece (E.planes i) 3)
    (⨆ i, wedgePiece ((fivePlane K i).map (includeCoordinates K 7 (4+h))) 3)
  simp_rw [hp]
  exact embedded_wedge_orbits e _ _ (complementIncl_injective 0 b)
    (includeCoordinates_injective K (by omega)) (fivePlane K) 3

/-- Use the existing simultaneous affine return for the exceptional genuine
FIVE cone. Its geometry is not a common-line product. -/
theorem sound_five_boundary_cone {K : Type*} [Field K] [CharZero K]
    {s child : MixedState} {step : InternalStep} {right : RightSystem} {u : ℕ}
    (hu : 0 < u) (hq : s.degree = 4) (hh : 5 ≤ s.height) (ht : s.tag = .cone)
    (hd : s.dual = false) (hb : s.blocks = [⟨.five,u⟩]) (hs : s.fixedSupported = true)
    (checked : step.check s = some (child,right)) (hw : FixedAchieves K child) :
    FixedAchieves K s := by
  have hblocks : s.blocks = SmallBlocks.blocks u 0 := by
    simpa [SmallBlocks.blocks, Nat.ne_of_gt hu] using hb
  have hchild : child.blocks = [] := by
    obtain ⟨ps,cs,hp,_,_,_,_,_,_,_,he,_,_⟩ := checked |> InternalStep.fixed_rect_facts
    obtain ⟨P,hP⟩ : ∃ P, ps = [(⟨.five,u⟩,P)] := by
      have h := hp |> MixedState.projections_fst
      rw [hb] at h
      cases ps with
      | nil => simp at h
      | cons x xs =>
        rcases x with ⟨x,P⟩
        simp only [List.map_cons,List.cons.injEq,List.map_eq_nil_iff] at h
        obtain ⟨rfl,rfl⟩ := h
        exact ⟨P,rfl⟩
    subst ps
    have hp' := MixedState.projections_mem hp (by simp : ((⟨.five,u⟩ : BlockMultiplicity),P) ∈ [((⟨.five,u⟩ : BlockMultiplicity),P)])
    change localProjection s.degree s.height s.tag s.dual LocalBlock.five = some P at hp'
    rw [hq, ht, hd, show localProjection 4 s.height .cone false .five =
      some (coneProjection .five s.height) from localProjection_cone .five hh] at hp'
    have he' := Option.some.inj hp'
    rw [he, ← he']
    rfl
  have hv : child.validBudget [] = true := by
    obtain ⟨cs,hc,hv,_,_⟩ := hw
    have hh' : cs = [] := by simpa [hchild] using (MixedState.projections_fst hc)
    subst cs
    exact hv
  have wo := (fixedAchieves_iff_ordinary K hchild hv).mp hw
  have wsmall := (smallAchieves_iff_ordinary K hchild hv).mpr wo
  obtain ⟨u',v',ps,hb',hp,hv,_,wm⟩ :=
    InternalStep.sound_small_quartic_cone hq hh ht hd hblocks checked wsmall
  obtain ⟨eu,ev⟩ := blocks_injective (hb'.symm.trans hblocks)
  subst u' v'
  obtain ⟨q,h,a,b,groups,tag,dual,off⟩ := s
  change q = 4 at hq
  change tag = .cone at ht
  change dual = false at hd
  change groups = [⟨.five,u⟩] at hb
  subst q tag dual groups
  refine ⟨ps,hp,hv,hs,?_⟩
  let e := Fintype.equivOfCardEq (α := Fin u ⊕ Fin 0) (β := BlockSlots [⟨.five,u⟩])
    (by rw [card_blockSlots]; simp)
  apply mixedWitness_extend_slots e.toEmbedding ?_ wm
  · intro j
    rcases j with j|j
    · apply OrbitRelated.symm
      refine ⟨LinearEquiv.refl K _, ?_⟩
      simp [SmallBlocks.templateAt, SmallBlocks.slotKind, fixedTemplateAt, hh, changeDegree]
    · exact j.elim0

end
end BDD.GeneralDegree.FixedRectangular
