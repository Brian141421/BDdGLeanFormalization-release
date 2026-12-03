module

public import BDdGLeanFormalization.GeneralDegree.FixedRectangular.ReplayFacts
public import BDdGLeanFormalization.GeneralDegree.FixedRectangular.SplitAssembly
import Mathlib.Tactic

/-! The scalar core checker. -/

namespace BDD.GeneralDegree
@[expose] public section

/-- The arithmetic part of the existing checker, omitting only the sufficient
rectangular rank criterion. This does not certify geometric rank. -/
def InternalStep.checkCore (s : MixedState) (step : InternalStep) :
    Option (MixedState × RightSystem) := do
  let q := s.degree
  let h := s.height
  let α := step.insideTangents
  let β := step.insideCones
  let er := s.offset-step.leftOffset
  let ps ← s.projections
  if !(s.validBudget ps && decide (3 ≤ h ∧ α ≤ s.tangents ∧ β ≤ s.cones ∧
      Compatible s.offset step.leftOffset er)) then none else
  let leftGroups := (ps.filter (fun x => x.2.continues)).map Prod.fst
  let leftGroupBudget := (ps.map fun (b,x) => b.count*x.left).sum
  let child : MixedState :=
    ⟨q,h-1,α,s.tangents-α+β,leftGroups,.cone,s.dual,step.leftOffset⟩
  let left := HyperplaneBudgets.leftBudget q h s.tangents α β + leftGroupBudget
  let right : RightSystem :=
    ⟨replayCapacity (q-1) h,
      [(s.tangents-α,tangentSize (q-1) h),(α,q),(s.cones-β,h+1)] ++
        ps.map (fun (b,x) => (b.count,x.right)), β, er⟩
  let cs ← child.projections
  if decide ((left : ℤ) = (replayCapacity q (h-1) : ℤ)+step.leftOffset) &&
      child.validBudget cs then some (child,right)
  else none

/-- The scalar checker recovers both valid budgets and the exact ordered
right-hand list, including when the rectangle test fails. -/
theorem InternalStep.core_facts {s child : MixedState} {step : InternalStep} {right : RightSystem}
    (checked : step.checkCore s = some (child,right)) :
    ∃ ps cs,
      s.projections = some ps ∧ child.projections = some cs ∧
      s.validBudget ps = true ∧ child.validBudget cs = true ∧
      3 ≤ s.height ∧ step.insideTangents ≤ s.tangents ∧ step.insideCones ≤ s.cones ∧
      Compatible s.offset step.leftOffset (s.offset-step.leftOffset) ∧
      child = ⟨s.degree,s.height-1,step.insideTangents,s.tangents-step.insideTangents+step.insideCones,
        (ps.filter (fun x => x.2.continues)).map Prod.fst,.cone,s.dual,step.leftOffset⟩ ∧
      right = ⟨replayCapacity (s.degree-1) s.height,
        [(s.tangents-step.insideTangents,tangentSize (s.degree-1) s.height),
          (step.insideTangents,s.degree),(s.cones-step.insideCones,s.height+1)] ++
            ps.map (fun (b,x) => (b.count,x.right)),step.insideCones,s.offset-step.leftOffset⟩ ∧
      ((HyperplaneBudgets.leftBudget s.degree s.height s.tangents step.insideTangents
        step.insideCones + (ps.map fun (b,x) => b.count*x.left).sum : ℕ) : ℤ) =
          (replayCapacity s.degree (s.height-1) : ℤ)+step.leftOffset := by
  cases hp : s.projections with
  | none => simp [InternalStep.checkCore, hp] at checked
  | some ps =>
    let next : MixedState :=
      ⟨s.degree,s.height-1,step.insideTangents,s.tangents-step.insideTangents+step.insideCones,
        (ps.filter (fun x => x.2.continues)).map Prod.fst,.cone,s.dual,step.leftOffset⟩
    let rhs : RightSystem := ⟨replayCapacity (s.degree-1) s.height,
      [(s.tangents-step.insideTangents,tangentSize (s.degree-1) s.height),
        (step.insideTangents,s.degree),(s.cones-step.insideCones,s.height+1)] ++
          ps.map (fun (b,x) => (b.count,x.right)),step.insideCones,s.offset-step.leftOffset⟩
    have inspect :
        (do
          if !(s.validBudget ps && decide (3 ≤ s.height ∧ step.insideTangents ≤ s.tangents ∧
              step.insideCones ≤ s.cones ∧ Compatible s.offset step.leftOffset
                (s.offset-step.leftOffset))) then none else
          let cs ← next.projections
          if decide ((HyperplaneBudgets.leftBudget s.degree s.height s.tangents step.insideTangents
              step.insideCones + (ps.map fun (b,x) => b.count*x.left).sum : ℕ) =
                (replayCapacity s.degree (s.height-1) : ℤ)+step.leftOffset) &&
              next.validBudget cs then some (next,rhs) else none) =
          some (child,right) := by
      simpa only [InternalStep.checkCore, hp, bind, Option.bind, next, rhs] using checked
    split at inspect
    · contradiction
    · rename_i h
      have h₁ : s.validBudget ps = true ∧ 3 ≤ s.height ∧
          step.insideTangents ≤ s.tangents ∧ step.insideCones ≤ s.cones ∧
          Compatible s.offset step.leftOffset (s.offset-step.leftOffset) := by simpa using h
      cases hc : next.projections with
      | none => simp [hc] at inspect
      | some cs =>
        simp only [hc, bind, Option.bind] at inspect
        split at inspect
        · rename_i h'
          have ⟨hb,hv⟩ := Bool.and_eq_true_iff.mp h'
          have hr := of_decide_eq_true hb
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj inspect).symm
          exact ⟨ps,cs,rfl,hc,h₁.1,hv,h₁.2.1,h₁.2.2.1,h₁.2.2.2.1,h₁.2.2.2.2,
            rfl,rfl,hr⟩
        · contradiction


/-- The original checker is exactly the scalar core followed by the
unchanged rectangular test on the returned right system. -/
theorem InternalStep.check_eq_core_filter (step : InternalStep) (s : MixedState) :
    step.check s = (step.checkCore s).filter (fun r => r.2.rect) := by
  unfold InternalStep.check InternalStep.checkCore
  cases hp : s.projections with
  | none => rfl
  | some ps =>
    simp only [bind, Option.bind]
    split
    · rfl
    · rename_i h
      let child : MixedState := ⟨s.degree,s.height-1,step.insideTangents,
        s.tangents-step.insideTangents+step.insideCones,
        (ps.filter (fun x => x.2.continues)).map Prod.fst,.cone,s.dual,step.leftOffset⟩
      let rhs : RightSystem := ⟨replayCapacity (s.degree-1) s.height,
        [(s.tangents-step.insideTangents,tangentSize (s.degree-1) s.height),
          (step.insideTangents,s.degree),(s.cones-step.insideCones,s.height+1)] ++
            ps.map (fun (b,x) => (b.count,x.right)),step.insideCones,s.offset-step.leftOffset⟩
      let leftOK := decide ((HyperplaneBudgets.leftBudget s.degree s.height s.tangents
          step.insideTangents step.insideCones + (ps.map fun (b,x) => b.count*x.left).sum : ℕ) =
            (replayCapacity s.degree (s.height-1) : ℤ)+step.leftOffset)
      change child.projections.bind (fun cs =>
          if leftOK && child.validBudget cs && rhs.rect then some (child,rhs) else none) =
        (child.projections.bind (fun cs =>
          if leftOK && child.validBudget cs then some (child,rhs) else none)).filter
            (fun r => r.2.rect)
      cases hc : child.projections with
      | none => rfl
      | some cs =>
        cases ha : leftOK <;> cases hb : child.validBudget cs <;> cases hr : rhs.rect <;>
          simp [Option.bind, Option.filter,hb,hr]

theorem InternalStep.check_iff_core {s child : MixedState} {step : InternalStep} {right : RightSystem} :
    step.check s = some (child,right) ↔
      step.checkCore s = some (child,right) ∧ right.rect = true := by
  rw [step.check_eq_core_filter s]
  cases h : step.checkCore s with
  | none => simp
  | some pair =>
    obtain ⟨c,r⟩ := pair
    by_cases hr : r.rect = true
    · simp [Option.filter, hr]
      exact fun hc hr => hr ▸ ‹r.rect = true›
    · simp [Option.filter,hr]
      exact fun _ e => e ▸ Bool.eq_false_of_not_eq_true hr

/-- Scalar conservation for the original ordered marked list. -/
private theorem projection_sum {q h : ℕ} {tag : GroupTag} {dual : Bool}
    (hq : 1 ≤ q) (ps : List (BlockMultiplicity × Projection))
    (hps : ∀ x ∈ ps, localProjection q h tag dual x.1.block = some x.2) :
    (ps.map fun (b,x) => b.count*x.nominal).sum =
      (ps.map fun (b,x) => b.count*x.left).sum + (ps.map fun (b,x) => b.count*x.right).sum := by
  induction ps with
  | nil => rfl
  | cons x xs ih =>
    have hb := localProjection_budget hq (hps x (List.mem_cons_self ..))
    have ht := ih (fun y hy => hps y (List.mem_cons_of_mem _ hy))
    rcases x with ⟨b,x⟩
    simp only [List.map_cons,List.sum_cons] at *
    rw [hb, Nat.mul_add, ht]
    ac_rfl

/-- The nominal right budget is conserved even when the sufficient
rectangular criterion is unavailable. -/
theorem InternalStep.core_right_budget {s child : MixedState} {step : InternalStep} {right : RightSystem}
    (checked : step.checkCore s = some (child,right)) :
    (right.nominal : ℤ) = (right.ambient : ℤ)+right.offset := by
  obtain ⟨ps,cs,hps,_,hv,_,hh,ha,hb,_,_,he,hl⟩ := step.core_facts checked
  obtain ⟨hq,_,hn⟩ := SmallBlocks.budget_facts hv
  have hp := projection_sum (by omega : 1 ≤ s.degree) ps
    (fun _ hx => s.projections_mem hps hx)
  have ho := HyperplaneBudgets.budget_sum s.degree s.height s.tangents s.cones
    step.insideTangents step.insideCones (by omega) (by omega) ha hb
  let L := (ps.map fun (x : BlockMultiplicity × Projection) => x.1.count*x.2.left).sum
  let R := (ps.map fun (x : BlockMultiplicity × Projection) => x.1.count*x.2.right).sum
  let P := (ps.map fun (x : BlockMultiplicity × Projection) => x.1.count*x.2.nominal).sum
  have hLR : P = L+R := hp
  have hR : right.nominal = HyperplaneBudgets.rightBudget s.degree s.height s.tangents
      s.cones step.insideTangents step.insideCones + R := by
    rw [he]
    simp only [RightSystem.nominal, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons,List.map_nil,List.sum_nil, add_zero, List.map_map, Function.comp_def,
      tangentSize, HyperplaneBudgets.rightBudget, R]
    ac_rfl
  have hN : SmallBlocks.nominal s ps = s.tangents*(s.degree*s.height+1)+s.cones*(s.height+1)+P := rfl
  have hleft : ((HyperplaneBudgets.leftBudget s.degree s.height s.tangents step.insideTangents
      step.insideCones + L : ℕ) : ℤ) = (capacity s.degree (s.height-1) : ℤ)+step.leftOffset := by
    rw [← replayCapacity_eq]
    exact hl
  have hc := UniformMixed.capacity_split (by omega : 1 ≤ s.degree) (by omega : 1 ≤ s.height)
  have hamb : right.ambient = capacity (s.degree-1) s.height := by
    rw [he]
    exact replayCapacity_eq ..
  have hoff : right.offset = s.offset-step.leftOffset := by rw [he]
  rw [hR,hamb,hoff]
  rw [hN] at hn
  omega

end
end BDD.GeneralDegree

