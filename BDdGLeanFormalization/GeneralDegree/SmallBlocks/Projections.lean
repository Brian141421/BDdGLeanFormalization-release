module

public import BDdGLeanFormalization.GeneralDegree.SmallBlocks.Packing
import Mathlib.Tactic

/-! # Exact projections and inversion for the original quartic checkers -/

namespace BDD.GeneralDegree.SmallBlocks

@[expose] public section

inductive Kind where
  | five | two
  deriving DecidableEq

def Kind.block : Kind → LocalBlock
  | .five => .five
  | .two => .two

def Kind.planes (k : Kind) : ℕ := k.block.shape.planes
def Kind.loss (k : Kind) : ℕ := k.block.shape.loss
def Kind.codim (k : Kind) : ℕ := k.block.shape.height

def enhancedProjection (k : Kind) (h : ℕ) : Projection :=
  ⟨k.planes*(h+1)+k.loss,k.planes*h,k.planes+k.loss,true⟩

def coneProjection (k : Kind) (h : ℕ) : Projection :=
  ⟨k.planes*(h+1),0,k.planes*(h+1),false⟩

def tangentProjection (k : Kind) (q : ℕ) : Projection :=
  ⟨k.planes*tangentSize q 3-k.loss,k.planes*3,
    k.planes*tangentSize (q-1) 3-k.loss,true⟩

theorem localProjection_enhanced (k : Kind) {h : ℕ} (hh : 6 ≤ h) :
    localProjection 4 h .enhanced false k.block = some (enhancedProjection k h) := by
  have h₁ : 4 ≤ h := by omega
  have h₂ : 7 ≤ 4+h := by omega
  have h₃ : 9 ≤ 4+h := by omega
  cases k <;> simp [localProjection,enhancedProjection,Kind.block,Kind.planes,Kind.loss,
    LocalBlock.shape,LocalBlock.valid,LocalBlock.small,hh,h₁,h₂,h₃]

theorem localProjection_cone (k : Kind) {h : ℕ} (hh : 5 ≤ h) :
    localProjection 4 h .cone false k.block = some (coneProjection k h) := by
  have h₁ : 4 ≤ h+1 := by omega
  have h₂ : 6 ≤ h+1 := by omega
  have h₃ : 7 ≤ 4+h := by omega
  have h₄ : 9 ≤ 4+h := by omega
  cases k <;> simp [localProjection,coneProjection,Kind.block,Kind.planes,
    LocalBlock.shape,LocalBlock.valid,LocalBlock.small,h₁,h₂,h₃,h₄]

theorem localProjection_dual_tangent (k : Kind) {q : ℕ} (hq : 8 ≤ q) :
    localProjection q 3 .tangent true k.block = some (tangentProjection k q) := by
  have h₁ : 7 ≤ q+3 := by omega
  have h₂ : 9 ≤ q+3 := by omega
  have h₃ : 5 ≤ q := by omega
  have h₄ : 7 ≤ q := by omega
  have h₅ : 5 ≤ 3*tangentSize (q-1) 3 := by unfold tangentSize; omega
  have h₆ : 2 ≤ 4*tangentSize (q-1) 3 := by unfold tangentSize; omega
  cases k <;> simp [localProjection,tangentProjection,Kind.block,Kind.planes,Kind.loss,
    LocalBlock.shape,LocalBlock.valid,h₁,h₂,h₃,h₄,h₅,h₆]

theorem localProjection_dual_cone (k : Kind) {q : ℕ} (hq : 8 ≤ q) :
    localProjection q 2 .cone true k.block = some (coneProjection k 2) := by
  have h₁ : 7 ≤ q+2 := by omega
  have h₂ : 9 ≤ q+2 := by omega
  have h₃ : 5 ≤ q := by omega
  have h₄ : 7 ≤ q := by omega
  have h₅ : 6 ≤ q := by omega
  cases k <;> simp [localProjection,coneProjection,Kind.block,Kind.planes,
    LocalBlock.shape,LocalBlock.valid,h₁,h₂,h₃,h₄,h₅,hq]

def projectionList (u v : ℕ) (P : Kind → Projection) :
    List (BlockMultiplicity × Projection) :=
  (if u = 0 then [] else [(⟨.five,u⟩,P .five)]) ++
    (if v = 0 then [] else [(⟨.two,v⟩,P .two)])

theorem projections_eq {s : MixedState} {u v : ℕ} (hb : s.blocks = blocks u v)
    {P : Kind → Projection}
    (hP : ∀ k, localProjection s.degree s.height s.tag s.dual k.block = some (P k)) :
    s.projections = some (projectionList u v P) := by
  have h₁ := hP .five
  have h₂ := hP .two
  change localProjection _ _ _ _ .five = _ at h₁
  change localProjection _ _ _ _ .two = _ at h₂
  by_cases hu : u = 0 <;> by_cases hv : v = 0 <;>
    simp [MixedState.projections,hb,blocks,projectionList,hu,hv,h₁,h₂]

def nominal (s : MixedState) (ps : List (BlockMultiplicity × Projection)) : ℕ :=
  s.tangents*tangentSize s.degree s.height+s.cones*(s.height+1)+
    (ps.map fun (bl,P) => bl.count*P.nominal).sum

theorem budget_facts {s : MixedState} {ps : List (BlockMultiplicity × Projection)}
    (hv : s.validBudget ps = true) :
    2 ≤ s.degree ∧ 2 ≤ s.height ∧ (nominal s ps : ℤ) = capacity s.degree s.height+s.offset := by
  simp only [MixedState.validBudget,Bool.and_eq_true,decide_eq_true_eq,replayCapacity_eq] at hv
  exact hv.2

/-- The common continuation flag of the two labelled types determines the exact
child; the right checker still retains the two group labels as separate entries. -/
def routedChild (s : MixedState) (step : InternalStep) (continues : Bool) : MixedState :=
  ⟨s.degree,s.height-1,step.insideTangents,s.tangents-step.insideTangents+step.insideCones,
    if continues then s.blocks else [],.cone,s.dual,step.leftOffset⟩

def routedRight (s : MixedState) (step : InternalStep) (u v : ℕ) (P : Kind → Projection) :
    RightSystem :=
  ⟨replayCapacity (s.degree-1) s.height,
    [(s.tangents-step.insideTangents,tangentSize (s.degree-1) s.height),
      (step.insideTangents,s.degree),(s.cones-step.insideCones,s.height+1)] ++
    (if u = 0 then [] else [(u,(P .five).right)]) ++
    (if v = 0 then [] else [(v,(P .two).right)]), step.insideCones,s.offset-step.leftOffset⟩

structure InternalFacts (s : MixedState) (step : InternalStep) (u v : ℕ)
    (P : Kind → Projection) (continues : Bool) (child : MixedState) (right : RightSystem) : Prop where
  parentValid : s.validBudget (projectionList u v P) = true
  height : 3 ≤ s.height
  tangents : step.insideTangents ≤ s.tangents
  cones : step.insideCones ≤ s.cones
  compatible : Compatible s.offset step.leftOffset (s.offset-step.leftOffset)
  child_eq : child = routedChild s step continues
  right_eq : right = routedRight s step u v P
  leftBudget : ((HyperplaneBudgets.leftBudget s.degree s.height s.tangents
    step.insideTangents step.insideCones +
    ((projectionList u v P).map fun (b,x) => b.count*x.left).sum : ℕ) : ℤ) =
      capacity s.degree (s.height-1)+step.leftOffset
  childValid : ∃ ps, child.projections = some ps ∧ child.validBudget ps = true
  rect : right.rect = true

set_option maxHeartbeats 900000 in
theorem internalFacts {s child : MixedState} {step : InternalStep} {right : RightSystem}
    {u v : ℕ} {P : Kind → Projection} {continues : Bool}
    (hb : s.blocks = blocks u v)
    (hP : ∀ k, localProjection s.degree s.height s.tag s.dual k.block = some (P k))
    (hC : ∀ k, (P k).continues = continues)
    (hc : step.check s = some (child,right)) :
    InternalFacts s step u v P continues child right := by
  have hp := projections_eq hb hP
  simp only [InternalStep.check,hp,bind,Option.bind_some] at hc
  split at hc
  · contradiction
  · rename_i hn
    have hgood : (s.validBudget (projectionList u v P) &&
        decide (3 ≤ s.height ∧ step.insideTangents ≤ s.tangents ∧ step.insideCones ≤ s.cones ∧
          Compatible s.offset step.leftOffset (s.offset-step.leftOffset))) = true := by
      cases he : (s.validBudget (projectionList u v P) &&
        decide (3 ≤ s.height ∧ step.insideTangents ≤ s.tangents ∧ step.insideCones ≤ s.cones ∧
          Compatible s.offset step.leftOffset (s.offset-step.leftOffset))) <;> simp_all
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hgood
    obtain ⟨hv,hh,ha,hb',hcompat⟩ := hgood
    have e₁ := hC .five
    have e₂ := hC .two
    have hleft : ((projectionList u v P).filter (fun x => x.2.continues)).map Prod.fst =
        if continues then s.blocks else [] := by
      by_cases hu : u = 0 <;> by_cases hv' : v = 0 <;> cases continues <;>
        simp [projectionList,blocks,hu,hv',e₁,e₂,hb]
    have hright :
        ((projectionList u v P).map fun (b,x) => (b.count,x.right)) =
          (if u = 0 then [] else [(u,(P .five).right)]) ++
          (if v = 0 then [] else [(v,(P .two).right)]) := by
      by_cases hu : u = 0 <;> by_cases hv' : v = 0 <;> simp [projectionList,hu,hv']
    have hc' : (do
        let ps ← (routedChild s step continues).projections
        if decide (((HyperplaneBudgets.leftBudget s.degree s.height s.tangents
            step.insideTangents step.insideCones +
            ((projectionList u v P).map fun (b,x) => b.count*x.left).sum : ℕ) : ℤ) =
              (replayCapacity s.degree (s.height-1) : ℤ)+step.leftOffset) &&
          (routedChild s step continues).validBudget ps && (routedRight s step u v P).rect
          then some (routedChild s step continues,routedRight s step u v P) else none) =
        some (child,right) := by
      simpa only [bind,hleft,hright,routedChild,routedRight,List.append_assoc] using hc
    cases hcs : (routedChild s step continues).projections with
    | none => simp [hcs] at hc'
    | some ps =>
      simp only [hcs,bind,Option.bind_some] at hc'
      split at hc'
      · rename_i hv'
        simp only [Bool.and_eq_true,decide_eq_true_eq,replayCapacity_eq] at hv'
        have hpair := Option.some.inj hc'
        have hcl : routedChild s step continues = child := congrArg Prod.fst hpair
        have hcr : routedRight s step u v P = right := congrArg Prod.snd hpair
        exact ⟨hv,hh,ha,hb',hcompat,hcl.symm,hcr.symm,hv'.1.1,
          ⟨ps,hcl ▸ hcs,hcl ▸ hv'.1.2⟩,hcr ▸ hv'.2⟩
      · contradiction

structure RootFacts (d r : ℕ) (step : RootStep) (u v : ℕ) (left right : MixedState) : Prop where
  total : step.inside+step.outside = r
  available : 3*u+4*v ≤ step.outside
  compatible : Compatible ((r*tangentSize 4 d : ℕ) - (capacity 4 d : ℤ))
    step.leftOffset step.rightOffset
  left_eq : left = ⟨4,d-1,step.inside,step.outside-(3*u+4*v),step.blocks,.enhanced,false,step.leftOffset⟩
  right_eq : right = ⟨d,3,step.outside-(3*u+4*v),step.inside,step.blocks,.tangent,true,step.rightOffset⟩
  leftValid : ∃ ps, left.projections = some ps ∧ left.validBudget ps = true
  rightValid : ∃ ps, right.projections = some ps ∧ right.validBudget ps = true

theorem rootFacts {d r u v : ℕ} {step : RootStep} {left right : MixedState}
    (hs : step.swap = false) (hb : step.blocks = blocks u v)
    (hc : step.check ⟨4,d,r⟩ = some (left,right)) : RootFacts d r step u v left right := by
  have hj : ((step.blocks.map fun x => x.count*x.block.shape.planes).sum) = 3*u+4*v := by
    simpa only [← hb,Nat.mul_comm] using blocks_plane_count u v
  let l : MixedState := ⟨4,d-1,step.inside,step.outside-(3*u+4*v),step.blocks,.enhanced,false,step.leftOffset⟩
  let t : MixedState := ⟨d,3,step.outside-(3*u+4*v),step.inside,step.blocks,.tangent,true,step.rightOffset⟩
  simp only [RootStep.check,hs,Bool.false_eq_true,ite_false,hj,RootKey.nominal] at hc
  split at hc
  · contradiction
  · rename_i hg
    simp only [Bool.not_eq_true',Bool.not_eq_false,Bool.and_eq_true,decide_eq_true_eq,
      replayCapacity_eq] at hg
    obtain ⟨⟨⟨⟨_,_⟩,ht,ha⟩,_⟩,he,_,_⟩ := hg
    change (do
      let lp ← l.projections
      let tp ← t.projections
      if l.validBudget lp && t.validBudget tp then some (l,t) else none) = some (left,right) at hc
    cases hl : l.projections with
    | none => simp [hl] at hc
    | some lp =>
      cases hr : t.projections with
      | none => simp [hl,hr] at hc
      | some rp =>
        simp only [hl,hr,bind,Option.bind_some] at hc
        split at hc
        · rename_i hv
          simp only [Bool.and_eq_true] at hv
          have hpair := Option.some.inj hc
          have hcl : l = left := congrArg Prod.fst hpair
          have hcr : t = right := congrArg Prod.snd hpair
          exact ⟨ht,ha,he,hcl.symm,hcr.symm,⟨lp,hcl ▸ hl,hcl ▸ hv.1⟩,⟨rp,hcr ▸ hr,hcr ▸ hv.2⟩⟩
        · contradiction

end
end BDD.GeneralDegree.SmallBlocks
