module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.ForwardReplayModel
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.OrdinaryAnnotated
import Mathlib.Tactic

open Module ExteriorSquare

namespace BDD.GeneralDegree.CubicAlternative

open Multiway PacketData

@[expose] public section

abbrev ProjectionSlots (ps : List (BlockMultiplicity × Projection)) :=
  Σ i : Fin ps.length, Fin (ps.get i).1.count

def projectionSize {ps : List (BlockMultiplicity × Projection)} (i : Fin ps.length) : ℕ :=
  (ps.get i).1.block.shape.planes

/-- Normalize the complete ordered list, including the original block shape. -/
def forwardSpec (ps : List (BlockMultiplicity × Projection)) (n a c b : ℕ) :
    CubicSpecLiteral :=
  ⟨n,a,c,b,List.ofFn fun i : Fin ps.length =>
    let s := projectionSize i
    ⟨.radials,s*(n-2)+loss s,(ps.get i).1.count,s,[s,loss s,2,s*2-2]⟩⟩

private theorem forwardSpec_nominal (ps : List (BlockMultiplicity × Projection)) (n a c b : ℕ) :
    (forwardSpec ps n a c b).nominal =
      (∑ z : ProjectionSlots ps, ((projectionSize z.1)*(n-2)+loss (projectionSize z.1))) +
        ordinaryCubicNominal n a c b := by
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,
    forwardSpec,CubicSpecLiteral.nominal,List.map_ofFn,List.sum_ofFn,Function.comp_apply,
    ordinaryCubicNominal]
  ac_rfl

/-- A frozen forward plan is checked against the tuples and counts extracted
from the actual split. The cutoff charges only the last preceding cofactor. -/
def forwardMarkedCheck (s : MixedState) (step : InternalStep) (right : RightSystem)
    (plan : PlanLiteral) : Bool :=
  match s.projections with
  | none => false
  | some ps =>
    let n := 3+s.height
    let a := s.tangents-step.insideTangents
    let c := s.cones-step.insideCones
    let b := step.insideTangents
    let D := 3*n-8
    let cap := Nat.fast_choose n 3
    let total := ∑ z : ProjectionSlots ps, projectionSize z.1
    let R := (forwardSpec ps n a c 0).nominal
    decide (s.degree = 4 ∧ s.tag = .enhanced ∧ s.dual = false ∧
      plan.rule = .frozenPrefix ∧ plan.base = .absorb ∧ plan.seed = none ∧ plan.child = none ∧
      plan.spec = forwardSpec ps n a c b ∧ plan.H = n ∧ plan.t = a+total ∧ plan.used = R ∧
      10 ≤ n ∧ (∀ i : Fin ps.length, (ps.get i).1.block = .multi (projectionSize i) ∧
        3 ≤ projectionSize i ∧ 3*projectionSize i ≤ n) ∧
      (∑ z : ProjectionSlots ps, 3*projectionSize z.1)+4 ≤ n ∧
      (a+total+c)*D ≤ cap ∧ (b = 0 ∨ R+(b-1)*4+D*3 < cap) ∧
      plan.spec.nominal+step.insideCones = right.nominal)

/-- A checked literal forward plan supplies the right rank in the signed split. -/
theorem forward_marked_sound {K : Type*} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) {s child : MixedState} {step : InternalStep}
    {right : RightSystem} {plan : PlanLiteral}
    (hs : s.correlatedSupported = true) (core : step.checkCore s = some (child,right))
    (ok : forwardMarkedCheck s step right plan = true)
    (left : CorrelatedAchieves K child) : CorrelatedAchieves K s := by
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  cases hp : s.projections with
  | none => simp [forwardMarkedCheck,hp] at ok
  | some ps =>
    simp only [forwardMarkedCheck,hp,decide_eq_true_eq,← Nat.choose_eq_fast_choose] at ok
    obtain ⟨hq,ht,hd,_,_,_,_,hspec,_,_,_,hn,labels,hL,hproxy,hcut,hbudget⟩ := ok
    obtain ⟨q,h,a,b,bs,t,d,e⟩ := s
    dsimp only at hq ht hd
    subst q t d
    let u : ProjectionSlots ps → ℕ := fun z => projectionSize z.1
    rw [hspec,forwardSpec_nominal] at hbudget
    rw [forwardSpec_nominal] at hcut
    exact sound_forward_enhanced_cubic hs hp core projectionSize
      (fun i => (labels i).1) (fun i => (labels i).2.1) (fun i => (labels i).2.2)
      hbudget (forward_frozen_prefix_of_computations (K := K) hc hn u
        (fun z => (le_trans (by decide : 1 ≤ 3) (labels z.1).2.1))
        (fun z => (labels z.1).2.2) hL hproxy hcut) left

/-- Use a marked plan only at the referenced internal path position. -/
def forwardOverride (plans : Array PlanLiteral) : OrdinaryArchive.ExtraOverride :=
  fun s step right link =>
    !link.paired && (plans[link.plan]?).any (forwardMarkedCheck s step right)

theorem forward_override_sound {K : Type*} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) (plans : Array PlanLiteral)
    {s child : MixedState} {step : InternalStep} {right : RightSystem} {link : PlanLink}
    (hs : s.correlatedSupported = true) (core : step.checkCore s = some (child,right))
    (ok : forwardOverride plans s step right link = true)
    (left : CorrelatedAchieves K child) : CorrelatedAchieves K s := by
  have ht := (Bool.and_eq_true_iff.mp ok).2
  cases h : plans[link.plan]? with
  | none => simp [h] at ht
  | some p => exact forward_marked_sound hc hs core (by simpa only [h,Option.any] using ht) left

end
end BDD.GeneralDegree.CubicAlternative
