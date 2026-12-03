module

public import BDdGLeanFormalization.GeneralDegree.ReplayTransitions
import Mathlib.Tactic

/-! # Exact child states of block-free checked transitions -/

namespace BDD.GeneralDegree

@[expose] public section

def InternalStep.ordinaryChild (step : InternalStep) (s : MixedState) : MixedState :=
  ⟨s.degree,s.height-1,step.insideTangents,s.tangents-step.insideTangents+step.insideCones,
    [],.cone,s.dual,step.leftOffset⟩

def InternalStep.ordinaryRight (step : InternalStep) (s : MixedState) : RightSystem :=
  ⟨replayCapacity (s.degree-1) s.height,
    [(s.tangents-step.insideTangents,tangentSize (s.degree-1) s.height),
      (step.insideTangents,s.degree),(s.cones-step.insideCones,s.height+1)],
    step.insideCones,s.offset-step.leftOffset⟩

theorem InternalStep.check_ordinary_shapes {s child : MixedState} {right : RightSystem}
    {step : InternalStep} (hb : s.blocks = []) (hc : step.check s = some (child,right)) :
    2 ≤ s.degree ∧ 3 ≤ s.height ∧ child = step.ordinaryChild s ∧ right = step.ordinaryRight s := by
  unfold InternalStep.check at hc
  simp only [MixedState.projections, hb, List.mapM_nil, pure, bind, Option.bind_some,
    List.filter_nil, List.map_nil, List.sum_nil, Nat.add_zero, List.append_nil] at hc
  split at hc
  · simp at hc
  · rename_i hh
    have hgood : (s.validBudget [] && decide (3 ≤ s.height ∧
        step.insideTangents ≤ s.tangents ∧ step.insideCones ≤ s.cones ∧
        Compatible s.offset step.leftOffset (s.offset-step.leftOffset))) = true := by simpa using hh
    have h := Bool.and_eq_true_iff.mp hgood
    have hd := (of_decide_eq_true h.2).1
    have he := (Bool.and_eq_true_iff.mp h.1).2
    have hq := (of_decide_eq_true he).1
    split at hc
    · exact ⟨hq,hd,(congrArg Prod.fst (Option.some.inj hc)).symm,
        (congrArg Prod.snd (Option.some.inj hc)).symm⟩
    · simp at hc

def RootStep.orientedDegree (step : RootStep) (key : RootKey) : ℕ :=
  if step.swap then key.height else key.degree

def RootStep.orientedHeight (step : RootStep) (key : RootKey) : ℕ :=
  if step.swap then key.degree else key.height

def RootStep.ordinaryLeft (step : RootStep) (key : RootKey) : MixedState :=
  ⟨step.orientedDegree key,step.orientedHeight key-1,step.inside,step.outside,
    [],.enhanced,false,step.leftOffset⟩

def RootStep.ordinaryRight (step : RootStep) (key : RootKey) : MixedState :=
  ⟨step.orientedHeight key,step.orientedDegree key-1,step.outside,step.inside,
    [],.tangent,true,step.rightOffset⟩

theorem RootStep.check_ordinary_shapes {key : RootKey} {step : RootStep}
    {left right : MixedState} (hb : step.blocks = []) (hc : step.check key = some (left,right)) :
    left = step.ordinaryLeft key ∧ right = step.ordinaryRight key ∧
    step.inside+step.outside = key.order ∧
    Compatible ((key.nominal : ℤ)-capacity key.degree key.height) step.leftOffset step.rightOffset ∧
    (step.ordinaryLeft key).validBudget [] = true ∧ (step.ordinaryRight key).validBudget [] = true := by
  unfold RootStep.check at hc
  cases hs : step.swap <;>
    simp only [hs, Bool.false_eq_true, ite_false, ite_true, hb, List.map_nil, List.sum_nil,
      List.all_nil, Nat.sub_zero, Int.natCast_zero, add_zero, sub_zero, Bool.and_true] at hc
  all_goals
    split at hc
    · simp at hc
    · rename_i h
      simp only [Bool.not_eq_true, Bool.not_eq_false'] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [MixedState.projections, List.mapM_nil, pure, bind, Option.bind_some] at hc
      split at hc
      · rename_i hvalid
        obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hvalid
        refine ⟨?_,?_,h.1.2.1,by simpa only [replayCapacity_eq] using h.2.1,?_,?_⟩
        · simpa only [RootStep.ordinaryLeft, RootStep.orientedDegree, RootStep.orientedHeight,
            hs, Bool.false_eq_true, ite_false, ite_true] using
            (congrArg Prod.fst (Option.some.inj hc)).symm
        · simpa only [RootStep.ordinaryRight, RootStep.orientedDegree, RootStep.orientedHeight,
            hs, Bool.false_eq_true, ite_false, ite_true] using
            (congrArg Prod.snd (Option.some.inj hc)).symm
        · simpa only [RootStep.ordinaryLeft, RootStep.orientedDegree, RootStep.orientedHeight,
            hs, Bool.false_eq_true, ite_false, ite_true] using hl
        · simpa only [RootStep.ordinaryRight, RootStep.orientedDegree, RootStep.orientedHeight,
            hs, Bool.false_eq_true, ite_false, ite_true] using hr
      · simp at hc

end
end BDD.GeneralDegree
