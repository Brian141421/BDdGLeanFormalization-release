module

public import BDdGLeanFormalization.GeneralDegree.Replay
import Mathlib.Tactic

/-! # Termination measure and signed budgets of replay transitions -/

namespace BDD.GeneralDegree

@[expose] public section

/-- An accepted internal transition decreases the actual stored height by one
and preserves the stored exterior degree. -/
theorem InternalStep.check_dimensions {s child : MixedState} {step : InternalStep}
    {right : RightSystem} (h : step.check s = some (child, right)) :
    child.degree = s.degree ∧ child.height = s.height-1 ∧ child.height < s.height := by
  unfold InternalStep.check at h
  cases hp : s.projections with
  | none => simp [hp] at h
  | some ps =>
    simp only [hp, bind, Option.bind_some] at h
    split at h
    · simp at h
    · rename_i hv
      have hh : 3 ≤ s.height := by
        simpa only [Bool.not_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_false] using
          (show 3 ≤ s.height from by
            have he : (s.validBudget ps && decide (3 ≤ s.height ∧
                step.insideTangents ≤ s.tangents ∧ step.insideCones ≤ s.cones ∧
                Compatible s.offset step.leftOffset (s.offset-step.leftOffset))) = true := by
              simpa using hv
            exact (of_decide_eq_true (Bool.and_eq_true_iff.mp he).2).1)
      generalize hc : ({
        degree := s.degree
        height := s.height-1
        tangents := step.insideTangents
        cones := s.tangents-step.insideTangents+step.insideCones
        blocks := (ps.filter fun x => x.2.continues).map Prod.fst
        tag := GroupTag.cone
        dual := s.dual
        offset := step.leftOffset } : MixedState) = c at h
      cases hs : c.projections with
      | none => simp [hs] at h
      | some cs =>
        simp only [hs, Option.bind_some] at h
        split at h
        · have he : c = child := congrArg Prod.fst (Option.some.inj h)
          subst child
          subst c
          exact ⟨rfl, rfl, by simp only; omega⟩
        · simp at h

/-- Extract the exact ordinary budgets passed by the checker. -/
theorem InternalStep.check_ordinary_budget {s child : MixedState} {step : InternalStep}
    {right : RightSystem} (hb : s.blocks = []) (h : step.check s = some (child, right)) :
    step.insideTangents ≤ s.tangents ∧ step.insideCones ≤ s.cones ∧
    Compatible s.offset step.leftOffset right.offset ∧
    ((HyperplaneBudgets.leftBudget s.degree s.height s.tangents
      step.insideTangents step.insideCones : ℕ) : ℤ) =
        (capacity s.degree (s.height-1) : ℤ)+step.leftOffset ∧
    (HyperplaneBudgets.rightBudget s.degree s.height s.tangents s.cones
      step.insideTangents step.insideCones) = right.nominal ∧
    right.ambient = capacity (s.degree-1) s.height ∧ right.rect = true ∧
    ((s.tangents*tangentSize s.degree s.height+s.cones*(s.height+1) : ℕ) : ℤ) =
      (capacity s.degree s.height : ℤ)+s.offset := by
  unfold InternalStep.check at h
  simp only [MixedState.projections, hb, List.mapM_nil, pure, bind, Option.bind_some,
    List.filter_nil, List.map_nil, List.sum_nil, Nat.add_zero, List.append_nil] at h
  split at h
  · simp at h
  · rename_i hv
    have he : (s.validBudget [] && decide (3 ≤ s.height ∧
        step.insideTangents ≤ s.tangents ∧ step.insideCones ≤ s.cones ∧
        Compatible s.offset step.leftOffset (s.offset-step.leftOffset))) = true := by
      simpa using hv
    have hs : ((s.tangents*tangentSize s.degree s.height+s.cones*(s.height+1) : ℕ) : ℤ) =
        (capacity s.degree s.height : ℤ)+s.offset := by
      have hvalid := (Bool.and_eq_true_iff.mp he).1
      simp only [MixedState.validBudget, List.map_nil, List.sum_nil, Nat.add_zero,
        replayCapacity_eq, Bool.and_eq_true, decide_eq_true_eq] at hvalid
      exact hvalid.2.2.2
    obtain ⟨_, ha, hb', hc⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp he).2
    split at h
    · rename_i hl
      obtain ⟨pair⟩ := h
      have hl' := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hl).1).1
      exact ⟨ha, hb', hc, by simpa only [replayCapacity_eq] using of_decide_eq_true hl',
        by simp [RightSystem.nominal, HyperplaneBudgets.rightBudget, tangentSize, Nat.add_assoc],
        replayCapacity_eq _ _, (Bool.and_eq_true_iff.mp hl).2, hs⟩
    · simp at h

/-- Sound continuation from a selector giving an arithmetic-checked step and
its semantic right witness, or a certified terminal at the current state. -/
theorem RuleSoundness.mixed_of_height_selector {mixed root right}
    (rules : RuleSoundness mixed root right) {P : MixedState → Prop}
    (select : ∀ s, P s →
      mixed s ∨ ∃ step child target, step.check s = some (child, target) ∧
        P child ∧ right s step target) :
    ∀ s, P s → mixed s := by
  intro s
  induction s using (measure MixedState.height).wf.induction with
  | h s ih =>
    intro hs
    obtain ok | ⟨step, child, target, h, hc, hr⟩ := select s hs
    · exact ok
    · exact rules.internal s step child target h (ih child (InternalStep.check_dimensions h).2.2 hc) hr

end

end BDD.GeneralDegree
