module

public import BDdGLeanFormalization.GeneralDegree.FixedRectangular.Dispatch
import Mathlib.Tactic

/-! Field-free support extraction for genuine local products. -/

namespace BDD.GeneralDegree.FixedRectangular

@[expose] public section

def orientedBlockDegree (label : LocalBlock) (dual : Bool) : ℕ :=
  if dual then label.shape.height else label.shape.degree

def orientedBlockHeight (label : LocalBlock) (dual : Bool) : ℕ :=
  if dual then label.shape.degree else label.shape.height

def BoundaryCone (s : MixedState) : Prop :=
  ∃ n, 0 < n ∧ s.degree = 4 ∧ 5 ≤ s.height ∧ s.tag = .cone ∧
    s.dual = false ∧ s.blocks = [⟨.five,n⟩]

theorem supported_item {s : MixedState} (hs : s.fixedSupported = true)
    {x : BlockMultiplicity} (hx : x ∈ s.blocks) :
    x.block.fixed = true ∧ 0 < x.count ∧
    orientedBlockDegree x.block s.dual+1 ≤ s.degree ∧
    match s.tag with
    | .tangent => orientedBlockHeight x.block s.dual ≤ s.height
    | .cone => orientedBlockHeight x.block s.dual ≤ s.height+1 ∧
        (orientedBlockDegree x.block s.dual+2 ≤ s.degree ∨
          s.dual = false ∧ s.degree = 4 ∧ 5 ≤ s.height ∧ s.blocks = [⟨.five,x.count⟩])
    | .enhanced => s.dual = false ∧ orientedBlockHeight x.block s.dual ≤ s.height ∧
        (orientedBlockDegree x.block s.dual+2 ≤ s.degree ∨
          x.block = .five ∧ s.degree = 4 ∧ 6 ≤ s.height) := by
  have hempty : s.blocks.isEmpty = false := by
    cases he : s.blocks <;> simp_all
  simp only [MixedState.fixedSupported, hempty, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq] at hs
  have hm := List.all_eq_true.mp hs.2 x hx
  have hp := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hs.1.2).2 x hx
  have hpos := of_decide_eq_true (Bool.and_eq_true_iff.mp hp).2
  cases ht : s.tag <;>
    simp only [ht, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hm
  · exact ⟨hm.1.1,hpos,hm.1.2,hm.2⟩
  · exact ⟨hm.1.1,hpos,hm.1.2,hm.2⟩
  · exact ⟨hm.1.1,hpos,hm.1.2,hm.2.1.1,hm.2.1.2,hm.2.2⟩

theorem tangent_projection_continues {q h : ℕ} {d : Bool} {b : LocalBlock} {P : Projection}
    (hp : localProjection q h .tangent d b = some P) : P.continues = true := by
  simp only [localProjection] at hp
  repeat' split at hp <;> try contradiction
  all_goals cases Option.some.inj hp
  all_goals rfl

/-- The single non-product internal case has a separately proved affine
return. In the remaining branches support gives exactly the bounds needed
by an actual local product (including the FIVE motion boundary). -/
theorem support_dispatch {s child : MixedState} {ps : List (BlockMultiplicity × Projection)}
    (hs : s.fixedSupported = true) (hc : child.fixedSupported = true)
    (hno : ¬ BoundaryCone s)
    (hl : child.blocks = retainedGroups ps Projection.continues)
    (hout : child.degree = s.degree ∧ child.tag = .cone ∧ child.dual = s.dual)
    (hps : s.projections = some ps) {x : BlockMultiplicity × Projection} (hx : x ∈ ps) :
    x.1.block.fixed = true ∧
      (RegularSupport x.1.block.shape.degree x.1.block.shape.height s.degree s.height s.tag s.dual ∨
       x.1.block = .five ∧ s.degree = 4 ∧ s.tag = .enhanced ∧ s.dual = false ∧ 6 ≤ s.height) := by
  have hm : x.1 ∈ s.blocks := by rw [← MixedState.projections_fst hps]; exact List.mem_map.mpr ⟨x,hx,rfl⟩
  have hb := supported_item hs hm
  have hp := MixedState.projections_mem hps hx
  refine ⟨hb.1,?_⟩
  obtain ⟨hfix,hpos,hdeg,htag⟩ := hb
  cases ht : s.tag <;> cases hd : s.dual
  · left
    simpa [ht,hd,RegularSupport,orientedBlockDegree,orientedBlockHeight] using
      And.intro hdeg (show orientedBlockHeight x.1.block s.dual ≤ s.height from by
        simpa [ht] using htag)
  · have hcont : x.2.continues = true :=
      tangent_projection_continues (by simpa only [ht] using hp)
    have hm' : x.1 ∈ child.blocks := by
      rw [hl]
      exact List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx,hcont⟩, rfl⟩
    have hc' := (supported_item hc hm').2.2.2
    rw [hout.2.1, hout.2.2, hout.1, hd] at hc'
    have hh : x.1.block.shape.degree ≤ s.height := by simpa [ht,hd,orientedBlockHeight] using htag
    left
    exact ⟨hc'.2.resolve_right (by simp),hh⟩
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
end BDD.GeneralDegree.FixedRectangular
