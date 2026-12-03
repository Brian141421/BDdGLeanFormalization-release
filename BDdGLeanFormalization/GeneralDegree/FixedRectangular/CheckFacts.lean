module

public import BDdGLeanFormalization.GeneralDegree.FixedRectangular.Scope
import Mathlib.Tactic

/-! Inversion of the original rectangular checker for arbitrary ordered block lists. -/

namespace BDD.GeneralDegree

@[expose] public section

/-- Every accepted split uses exactly the retained marked groups and the
labelled right-hand pieces in the original projection order. -/
theorem InternalStep.fixed_rect_facts {s child : MixedState} {step : InternalStep} {right : RightSystem}
    (checked : step.check s = some (child,right)) :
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
      right.rect = true := by
  cases hp : s.projections with
  | none => simp [InternalStep.check, hp] at checked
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
              next.validBudget cs && rhs.rect then some (next,rhs) else none) =
          some (child,right) := by
      simpa only [InternalStep.check, hp, bind, Option.bind, next, rhs] using checked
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
          have h₂ := (Bool.and_eq_true_iff.mp h').1
          have hv := (Bool.and_eq_true_iff.mp h₂).2
          have hr := (Bool.and_eq_true_iff.mp h').2
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj inspect).symm
          exact ⟨ps,cs,rfl,hc,h₁.1,hv,h₁.2.1,h₁.2.2.1,h₁.2.2.2.1,h₁.2.2.2.2,
            rfl,rfl,hr⟩
        · contradiction

end
end BDD.GeneralDegree
