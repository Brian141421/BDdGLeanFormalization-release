module

public import BDdGLeanFormalization.GeneralDegree.Multiway.Dispatch
import Mathlib.Tactic

/-! Extract the local geometry required by a checked retained child. -/

namespace BDD.GeneralDegree.Multiway

open FixedRectangular

@[expose] public section

theorem correlated_supported_item {s : MixedState} (hs : s.correlatedSupported = true)
    {x : BlockMultiplicity} (hx : x ∈ s.blocks) :
    (x.block.fixed || x.block.multiway) = true ∧ x.block.valid = true ∧ 0 < x.count ∧
    orientedBlockDegree x.block s.dual+1 ≤ s.degree ∧ MotionRoom s.tag s.height x.block ∧
    match s.tag with
    | .tangent => orientedBlockHeight x.block s.dual ≤ s.height
    | .cone => orientedBlockHeight x.block s.dual ≤ s.height+1 ∧
        (orientedBlockDegree x.block s.dual+2 ≤ s.degree ∨
          s.dual = false ∧ s.degree = 4 ∧ 5 ≤ s.height ∧ s.blocks = [⟨.five,x.count⟩])
    | .enhanced => s.dual = false ∧ orientedBlockHeight x.block s.dual ≤ s.height ∧
        (orientedBlockDegree x.block s.dual+2 ≤ s.degree ∨
          x.block = .five ∧ s.degree = 4 ∧ 6 ≤ s.height) := by
  unfold MixedState.correlatedSupported at hs
  split at hs
  · obtain ⟨hfix,hpos,hdim,hrest⟩ := supported_item hs hx
    have hv : x.block.valid = true := by cases hb : x.block <;> simp_all [LocalBlock.valid, LocalBlock.fixed]
    have hr : MotionRoom s.tag s.height x.block := by cases hb : x.block <;> simp_all [MotionRoom, LocalBlock.fixed]
    exact ⟨by simp [hfix],hv,hpos,hdim,hr,hrest⟩
  · have hm := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hs).2 x hx
    have hB := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hs).1).2
    have hp := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hB).2 x hx
    obtain ⟨hv,hp⟩ := Bool.and_eq_true_iff.mp hp
    obtain ⟨hb,ht⟩ := Bool.and_eq_true_iff.mp hm
    obtain ⟨hf,hd⟩ := Bool.and_eq_true_iff.mp hb
    refine ⟨hf,hv,of_decide_eq_true hp,of_decide_eq_true hd,?_,?_⟩
    · cases htag : s.tag <;> cases hblock : x.block <;> try trivial
      · simp [MotionRoom]
      · simp [MotionRoom]
      · intro _
        rw [htag,hblock] at ht
        exact of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ht).1).2
    · cases hh : s.tag
      · simp only [hh] at ht
        exact of_decide_eq_true ht
      · simp only [hh] at ht
        obtain ⟨h₁,h₂⟩ := of_decide_eq_true ht
        exact ⟨h₁,Or.inl h₂⟩
      · simp only [hh, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at ht
        exact ⟨ht.1.1.1,ht.1.1.2,ht.2⟩

/-- Both fixed and multiway labels have enough room for their actual
products. For a tangent, the extra common axis is supplied by the retained
cone check. The existing FIVE exceptions retain their original scope. -/
theorem correlated_support_dispatch {s child : MixedState} {ps : List (BlockMultiplicity × Projection)}
    (hs : s.correlatedSupported = true) (hc : child.correlatedSupported = true)
    (hno : ¬ BoundaryCone s)
    (hl : child.blocks = retainedGroups ps Projection.continues)
    (hout : child.degree = s.degree ∧ child.tag = .cone ∧ child.dual = s.dual)
    (hps : s.projections = some ps) {x : BlockMultiplicity × Projection} (hx : x ∈ ps) :
    (x.1.block.fixed || x.1.block.multiway) = true ∧
      x.1.block.valid = true ∧ MotionRoom s.tag s.height x.1.block ∧
      (RegularSupport x.1.block.shape.degree x.1.block.shape.height s.degree s.height s.tag s.dual ∨
       x.1.block = .five ∧ s.degree = 4 ∧ s.tag = .enhanced ∧ s.dual = false ∧ 6 ≤ s.height) := by
  have hm : x.1 ∈ s.blocks := by
    rw [← MixedState.projections_fst hps]
    exact List.mem_map.mpr ⟨x,hx,rfl⟩
  have hp := MixedState.projections_mem hps hx
  obtain ⟨hfix,hvalid,hpos,hdeg,hroom,htag⟩ := correlated_supported_item hs hm
  refine ⟨hfix,hvalid,hroom,?_⟩
  cases ht : s.tag <;> cases hd : s.dual
  · left
    simpa [ht,hd,RegularSupport,orientedBlockDegree,orientedBlockHeight] using
      And.intro hdeg (show orientedBlockHeight x.1.block s.dual ≤ s.height from by simpa [ht] using htag)
  · have hcont : x.2.continues = true := tangent_projection_continues (by simpa only [ht] using hp)
    have hm' : x.1 ∈ child.blocks := by
      rw [hl]
      exact List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨hx,hcont⟩,rfl⟩
    have hc' := (correlated_supported_item hc hm').2.2.2.2.2
    rw [hout.2.1,hout.2.2,hout.1,hd] at hc'
    have hh : x.1.block.shape.degree ≤ s.height := by simpa [ht,hd,orientedBlockHeight] using htag
    exact Or.inl ⟨hc'.2.resolve_right (by simp),hh⟩
  · rw [ht,hd] at htag
    obtain ⟨hh,hd'|hn⟩ := htag
    · exact Or.inl ⟨hd',hh⟩
    · exact False.elim (hno ⟨x.1.count,hpos,hn.2.1,hn.2.2.1,ht,hd,hn.2.2.2⟩)
  · rw [ht,hd] at htag
    exact Or.inl ⟨htag.2.resolve_right (by simp),htag.1⟩
  · rw [ht,hd] at htag
    obtain ⟨_,hh,hd'|hn⟩ := htag
    · exact Or.inl ⟨hd',hh⟩
    · exact Or.inr ⟨hn.1,hn.2.1,rfl,rfl,hn.2.2⟩
  · rw [ht,hd] at htag
    simp at htag

end
end BDD.GeneralDegree.Multiway
