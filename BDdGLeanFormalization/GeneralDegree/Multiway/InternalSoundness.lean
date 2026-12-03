module

public import BDdGLeanFormalization.GeneralDegree.Multiway.SupportFacts
public import BDdGLeanFormalization.GeneralDegree.FixedRectangular.InternalSoundness
public import BDdGLeanFormalization.GeneralDegree.FixedRectangular.SplitAssembly
public import BDdGLeanFormalization.GeneralDegree.Multiway.SplitAssembly
import Mathlib.Tactic

/-! Checked internal replay using both fixed and multiway local products. -/

open Module exteriorPower exteriorPower.Hyperplane ExteriorSquare

namespace BDD.GeneralDegree

open FixedRectangular SmallBlocks UnitTransfer Multiway

@[expose] public section

private theorem exists_projectionSlots_equiv (ps : List (BlockMultiplicity × Projection))
    {bs : List BlockMultiplicity} (he : ps.map Prod.fst = bs) :
    ∃ e : BlockSlots bs ≃ (Σ i : Fin ps.length, Fin (ps.get i).1.count),
      ∀ z, bs.get z.1 = (ps.get (e z).1).1 := by
  subst bs
  let f := finCongr (List.length_map (as := ps) (f := Prod.fst))
  have hget (i : Fin (ps.map Prod.fst).length) :
      (ps.map Prod.fst).get i = (ps.get (f i)).1 := by
    simp [f]
  let e : BlockSlots (ps.map Prod.fst) ≃ (Σ i : Fin ps.length, Fin (ps.get i).1.count) :=
    Equiv.sigmaCongr f fun i => finCongr (congrArg BlockMultiplicity.count (hget i))
  exact ⟨e,fun z => hget z.1⟩

private theorem cone_projection_stops {q h : ℕ} {d : Bool} {b : LocalBlock} {P : Projection}
    (hp : localProjection q h .cone d b = some P) : P.continues = false := by
  simp only [localProjection] at hp
  repeat' split at hp <;> try contradiction
  all_goals cases Option.some.inj hp
  all_goals rfl

universe u

set_option maxHeartbeats 4500000 in
/-- An original accepted internal check preserves the genuine exterior rank
target for the supported fixed and multiway blocks. Each retained label uses the same
slot as its parent, and the left and right ranks are glued simultaneously. -/
theorem InternalStep.sound_correlated_rectangular {K : Type*} [Field K] [CharZero K]
    {s child : MixedState} {step : InternalStep} {right : RightSystem}
    (hs : s.correlatedSupported = true)
    (checked : step.check s = some (child,right))
    (hw : CorrelatedAchieves K child) : CorrelatedAchieves K s := by
  classical
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  obtain ⟨ps,cs,hps,hcs,hvp,hvc,hh,ha,hb,hcompat,hchild,hright,hrect⟩ :=
    InternalStep.fixed_rect_facts checked
  by_cases hbd : BoundaryCone s
  · obtain ⟨n,hpos,hq,hh,htag,hdual,hblocks⟩ := hbd
    have hfixed : s.blocks.all (fun b => b.block.fixed) = true := by rw [hblocks]; rfl
    have hchild_empty : child.blocks = [] := by
      rw [hchild]
      change retainedGroups ps Projection.continues = []
      unfold retainedGroups
      suffices ps.filter (fun x => x.2.continues) = [] by rw [this]; rfl
      apply List.filter_eq_nil_iff.mpr
      intro x hx
      have hp := MixedState.projections_mem hps hx
      rw [htag] at hp
      exact fun h => Bool.false_ne_true ((cone_projection_stops hp).symm.trans h)
    have hcf : child.blocks.all (fun b => b.block.fixed) = true := by rw [hchild_empty]; rfl
    exact (correlatedAchieves_iff_fixed K hfixed).2
      (sound_five_boundary_cone hpos hq hh htag hdual hblocks
        ((MixedState.correlatedSupported_eq_fixed hfixed) ▸ hs) checked
        ((correlatedAchieves_iff_fixed K hcf).1 hw))
  have hdeg := (budget_facts hvp).1
  obtain ⟨q,h,a,b,bs,tag,dual,e⟩ := s
  change 2 ≤ q at hdeg
  obtain ⟨k,rfl⟩ : ∃ k, q = k+2 := ⟨q-2,by omega⟩
  change 3 ≤ h at hh
  let s : MixedState := ⟨k+2,h,a,b,bs,tag,dual,e⟩
  let α := step.insideTangents
  let β := step.insideCones
  let sc : MixedState := ⟨k+2,h-1,α,a-α+β,
    retainedGroups ps Projection.continues,.cone,dual,step.leftOffset⟩
  have hcEq : child = sc := hchild
  rw [hcEq] at hw hcs hvc
  obtain ⟨ts,hts,_,hsc,wc⟩ := hw
  have htscs := Option.some.inj (hts.symm.trans hcs)
  subst ts
  let H := Coord K (k+1+h)
  have hn : finrank K H = k+1+h := finrank_coord K _
  let m (i : Fin ps.length) := (ps.get i).1.count
  let G := Σ i, Fin (m i)
  let label (i : Fin ps.length) := (ps.get i).1.block
  have hnot (i : Fin ps.length) :
      ¬ (label i = .five ∧ k+2 = 4 ∧ 5 ≤ h ∧ tag = .cone ∧ dual = false) := by
    intro ⟨hfive,hqfour,_,ht,ed⟩
    have hf := (correlated_supported_item hs (show (ps.get i).1 ∈ s.blocks by
      rw [← MixedState.projections_fst hps]
      exact List.mem_map.mpr ⟨_, List.get_mem _ _, rfl⟩))
    have hgood := hf.2.2.2.2.2
    change s.tag = .cone at ht
    rw [ht] at hgood
    rcases hgood.2 with hd|he
    · change orientedBlockDegree (label i) dual+2 ≤ k+2 at hd
      simp [hfive,ed,hqfour,orientedBlockDegree,LocalBlock.shape] at hd
    · exact hbd ⟨_, hf.2.2.1, he.2.1, he.2.2.1,ht,he.1,he.2.2.2⟩
  have models (i : Fin ps.length) : Nonempty (SplitModel K H _ _
      (correlatedTemplateAt K (k+2) h tag dual (label i))
      (correlatedTemplateAt K (k+2) (h-1) .cone dual (label i))
      (ps.get i).2.right (ps.get i).2.continues) := by
    have hp := MixedState.projections_mem hps (List.get_mem ps i)
    have hh' := correlated_support_dispatch (s := s) (child := sc) hs hsc hbd rfl ⟨rfl,rfl,rfl⟩ hps
      (List.get_mem ps i)
    obtain ⟨hf,hvalid,hroom,hreg|⟨hl,hq,ht,hd,hhb⟩⟩ := hh'
    · have hreg' : RegularSupport (label i).shape.degree (label i).shape.height (k+2) h tag dual := hreg
      obtain ⟨e₁,e₂⟩ := regular_projection_shape hreg' hp
      rw [e₁,e₂]
      rcases Bool.or_eq_true_iff.mp hf with hfixed | hmulti
      · rw [correlatedTemplateAt_eq_fixed _ _ _ _ _ hfixed,
          correlatedTemplateAt_eq_fixed _ _ _ _ _ hfixed]
        exact fixed_regular_model hfixed hh hn hreg' (hnot i)
      · exact multi_regular_model hmulti hvalid hh hn hreg' hroom
    · change label i = .five at hl
      change k+2 = 4 at hq
      change tag = .enhanced at ht
      change dual = false at hd
      obtain rfl : k = 2 := by omega
      subst tag dual
      rw [hl]
      change Nonempty (SplitModel K H _ _ (fixedTemplateAt K 4 h .enhanced false .five)
        (fixedTemplateAt K 4 (h-1) .cone false .five) _ _)
      exact five_boundary_model hhb hn (by simpa only [label, hl] using hp)
  let M (i : Fin ps.length) := (models i).some
  have hlabels : (ps.map Prod.fst).Nodup := by
    have bvalid := (Bool.and_eq_true_iff.mp hvp).1
    have bd := of_decide_eq_true (Bool.and_eq_true_iff.mp bvalid).1
    rw [← MixedState.projections_fst hps] at bd
    exact List.Nodup.of_map BlockMultiplicity.block bd
  obtain ⟨f,hf⟩ := exists_retainedSlots_equiv ps Projection.continues hlabels
  let forget : RetainedSlots ps Projection.continues ↪ G :=
    ⟨fun z => ⟨z.1.val,z.2⟩, by
      rintro ⟨⟨i,hi⟩,xi⟩ ⟨⟨j,hj⟩,yj⟩ he
      change (⟨i,xi⟩ : G) = ⟨j,yj⟩ at he
      cases he
      rfl⟩
  let f' : BlockSlots sc.blocks ↪ G := f.toEmbedding.trans forget
  let Q (z : BlockSlots sc.blocks) :=
    correlatedTemplateAt K (k+2) (h-1) .cone dual (sc.blocks.get z.1).block
  have w' : MixedOrbitWitness (k+1) α (a-α+β)
      (min (capacity (k+2) (h-1)) (nominal sc cs)) Q := wc
  let fH : Coord K (k+2+(h-1)) ≃ₗ[K] H :=
    LinearEquiv.ofFinrankEq _ _ (by rw [finrank_coord,hn]; omega)
  have hleft : MixedOrbitWitness (k+1) α (a-α+β)
      (min (capacity (k+2) (h-1)) (nominal sc cs)) (fun z : G => (M z.1).left) := by
    apply mixedWitness_extend_slots f' ?_ (w'.transport fH)
    intro z
    have hz := (hf z).1
    change sc.blocks.get z.1 = (ps.get (f' z).1).1 at hz
    have ht : (ps.get (f' z).1).2.continues = true := (f z).1.property
    have o := (M (f' z).1).childOrbit ht
    exact o.trans ⟨fH, by dsimp only [Q]; rw [hz]⟩
  have hchecked : (RightSystem.mk (replayCapacity (k+1) h)
      ([(a-α,tangentSize (k+1) h),(α,k+2),(b-β,h+1)] ++
        List.ofFn (fun i => (m i,finrank K (M i).right))) β (e-step.leftOffset)).rect = true := by
    have er : List.ofFn (fun i => (m i,finrank K (M i).right)) =
        ps.map (fun x => (x.1.count,x.2.right)) := by
      simp only [fun i => (M i).right_dim, m, List.get_eq_getElem]
      exact List.ofFn_getElem_eq_map ps (fun x => (x.1.count,x.2.right))
    rw [er]
    rw [hright] at hrect
    exact hrect
  have hpn : (nominal s ps : ℤ) = (capacity (k+2) h : ℤ)+e :=
    (budget_facts hvp).2.2
  have hpl : (nominal sc cs : ℤ) = (capacity (k+2) (h-1) : ℤ)+step.leftOffset :=
    (budget_facts hvc).2.2
  have wa := assemble_fixed_internal hh ha hb hn hpl hpn hcompat m
    (fun i => (M i).left) (fun i => (M i).right) hchecked hleft
  let fP : (H×K) ≃ₗ[K] Coord K (k+2+h) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_prod,Module.finrank_self,hn,finrank_coord]; omega)
  have wP := wa.transport_retemplate fP (fun z : G => (M z.1).parentOrbit.symm)
  obtain ⟨g,hg⟩ := exists_projectionSlots_equiv ps (MixedState.projections_fst hps)
  refine ⟨ps,hps,hvp,hs,?_⟩
  apply mixedWitness_extend_slots g.symm.toEmbedding ?_ wP
  intro z
  exact ⟨LinearEquiv.refl K _, by
    have hz := hg (g.symm z)
    rw [g.apply_symm_apply] at hz
    change (correlatedTemplateAt K (k+2) h tag dual (bs.get (g.symm z).1).block).map _ = _
    rw [hz]
    simp [label]⟩

/-- Assemble the scalar core with a genuine right witness on the supplied
local products. The retained child uses the exact same marked slots. -/
theorem InternalStep.sound_correlated_core {K H : Type u} [Field K] [CharZero K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H]
    {k h a b : ℕ} {bs : List BlockMultiplicity} {tag : GroupTag} {dual : Bool} {e : ℤ}
    {step : InternalStep} {child : MixedState} {right : RightSystem}
    {ps : List (BlockMultiplicity × Projection)}
    (hn : finrank K H = k+1+h)
    (hs : (⟨k+2,h,a,b,bs,tag,dual,e⟩ : MixedState).correlatedSupported = true)
    (hp : (⟨k+2,h,a,b,bs,tag,dual,e⟩ : MixedState).projections = some ps)
    (checked : step.checkCore ⟨k+2,h,a,b,bs,tag,dual,e⟩ = some (child,right))
    (M : (i : Fin ps.length) → SplitModel K H _ _
      (correlatedTemplateAt K (k+2) h tag dual (ps.get i).1.block)
      (correlatedTemplateAt K (k+2) (h-1) .cone dual (ps.get i).1.block)
      (ps.get i).2.right (ps.get i).2.continues)
    (X Y Z : Submodule K H) (hX : finrank K X = k+2) (hY : finrank K Y = k+1)
    (hZ : finrank K Z = k)
    (hr : ∃ g : SplitSlots a b step.insideTangents step.insideCones
        (Σ i : Fin ps.length, Fin (ps.get i).1.count) → H ≃ₗ[K] H,
      min (capacity (k+1) h) right.nominal ≤ finrank K ↥(ExteriorOrbit.orbitSum
        (splitSlots (fun _ => powerPiece X (k+1)) (fun _ => wedgePiece Y k)
          (fun _ => powerPiece Y (k+1)) (fun _ => wedgePiece Z k)
          (fun i => (M i.1).right)) g))
    (hw : CorrelatedAchieves K child) : CorrelatedAchieves K ⟨k+2,h,a,b,bs,tag,dual,e⟩ := by
  classical
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  let s : MixedState := ⟨k+2,h,a,b,bs,tag,dual,e⟩
  have hbgt := step.core_right_budget checked
  obtain ⟨p,cs,hps,hcs,hvp,hvc,hh,ha,hb,hcompat,hchild,hright,_⟩ := step.core_facts checked
  have ep := Option.some.inj (hps.symm.trans hp)
  subst p
  let α := step.insideTangents
  let β := step.insideCones
  let sc : MixedState := ⟨k+2,h-1,α,a-α+β,retainedGroups ps Projection.continues,
    .cone,dual,step.leftOffset⟩
  have hcEq : child = sc := hchild
  rw [hcEq] at hw hcs hvc
  obtain ⟨ts,hts,_,_,wc⟩ := hw
  have htscs := Option.some.inj (hts.symm.trans hcs)
  subst ts
  let m (i : Fin ps.length) := (ps.get i).1.count
  let G := Σ i, Fin (m i)
  have hlabels : (ps.map Prod.fst).Nodup := by
    have bvalid := (Bool.and_eq_true_iff.mp hvp).1
    have bd := of_decide_eq_true (Bool.and_eq_true_iff.mp bvalid).1
    rw [← MixedState.projections_fst hps] at bd
    exact List.Nodup.of_map BlockMultiplicity.block bd
  obtain ⟨f,hf⟩ := exists_retainedSlots_equiv ps Projection.continues hlabels
  let forget : RetainedSlots ps Projection.continues ↪ G :=
    ⟨fun z => ⟨z.1.val,z.2⟩, by
      rintro ⟨⟨i,hi⟩,xi⟩ ⟨⟨j,hj⟩,yj⟩ he
      change (⟨i,xi⟩ : G) = ⟨j,yj⟩ at he
      cases he
      rfl⟩
  let f' : BlockSlots sc.blocks ↪ G := f.toEmbedding.trans forget
  let Q (z : BlockSlots sc.blocks) :=
    correlatedTemplateAt K (k+2) (h-1) .cone dual (sc.blocks.get z.1).block
  have w' : MixedOrbitWitness (k+1) α (a-α+β)
      (min (capacity (k+2) (h-1)) (nominal sc cs)) Q := wc
  have hh' : 3 ≤ h := hh
  let fH : Coord K (k+2+(h-1)) ≃ₗ[K] H :=
    LinearEquiv.ofFinrankEq _ _ (by rw [finrank_coord,hn]; omega)
  have hleft : MixedOrbitWitness (k+1) α (a-α+β)
      (min (capacity (k+2) (h-1)) (nominal sc cs)) (fun z : G => (M z.1).left) := by
    apply mixedWitness_extend_slots f' ?_ (w'.transport fH)
    intro z
    have hz := (hf z).1
    change sc.blocks.get z.1 = (ps.get (f' z).1).1 at hz
    have ht : (ps.get (f' z).1).2.continues = true := (f z).1.property
    have o := (M (f' z).1).childOrbit ht
    exact o.trans ⟨fH, by dsimp only [Q]; rw [hz]⟩

  have hpn : (nominal s ps : ℤ) = (capacity (k+2) h : ℤ)+e :=
    (budget_facts hvp).2.2
  have hpl : (nominal sc cs : ℤ) = (capacity (k+2) (h-1) : ℤ)+step.leftOffset :=
    (budget_facts hvc).2.2
  have hamb : right.ambient = capacity (k+1) h := by
    rw [hright]
    exact replayCapacity_eq (k+1) h
  have hoff : right.offset = e-step.leftOffset := by rw [hright]
  rw [hamb,hoff] at hbgt
  have wa := assemble_internal_of_rightWitness hh ha hb X Y Z hX hY hZ hpl hpn hcompat m
    (fun i => (M i).left) (fun i => (M i).right) hbgt hr hleft
  let fP : (H×K) ≃ₗ[K] Coord K (k+2+h) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_prod,Module.finrank_self,hn,finrank_coord]; omega)
  have wP := wa.transport_retemplate fP (fun z : G => (M z.1).parentOrbit.symm)
  obtain ⟨g,hg⟩ := exists_projectionSlots_equiv ps (MixedState.projections_fst hps)
  refine ⟨ps,hps,hvp,hs,?_⟩
  apply mixedWitness_extend_slots g.symm.toEmbedding ?_ wP
  intro z
  exact ⟨LinearEquiv.refl K _, by
    have hz := hg (g.symm z)
    rw [g.apply_symm_apply] at hz
    change (correlatedTemplateAt K (k+2) h tag dual (bs.get (g.symm z).1).block).map _ = _
    rw [hz]
    simp⟩

end
end BDD.GeneralDegree
