module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.DirectRadialReplay
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.ForwardPeel
import Mathlib.Tactic

open Module ExteriorSquare

namespace BDD.GeneralDegree.CubicAlternative

open Multiway PacketData UnitTransfer ExteriorOrbit

@[expose] public section

def singleForwardSpec (s n a c b : ℕ) : CubicSpecLiteral :=
  ⟨n,a,c,b,[⟨.radials,s*(n-2)+loss s,1,s,[s,loss s,2,s*2-2]⟩]⟩

private theorem singleForwardSpec_nominal (s n a c b : ℕ) :
    (singleForwardSpec s n a c b).nominal = s*(n-2)+loss s+ordinaryCubicNominal n a c b := by
  simp [singleForwardSpec,CubicSpecLiteral.nominal,ordinaryCubicNominal]
  ac_rfl

/-- Validate a one-step forward-enhanced peel and its literal frozen child. -/
def forwardPeelCheck (s : MixedState) (step : InternalStep) (right : RightSystem)
    (plan prefixPlan : PlanLiteral) : Bool :=
  match s.projections with
  | some [z] =>
    let u := z.1.block.shape.planes
    let n := 2+s.height
    let a := s.tangents-step.insideTangents
    let c := s.cones-step.insideCones
    let b := step.insideTangents-plan.x
    let R := (singleForwardSpec u n a c 0).nominal
    decide (s.degree = 4 ∧ s.tag = .enhanced ∧ s.dual = false ∧
      z.1.block = .multi u ∧ z.1.count = 1 ∧ 3 ≤ u ∧
      plan.rule = .peel ∧ plan.base = .absent ∧ plan.seed = none ∧ plan.allocation = [] ∧
      0 < plan.x ∧ plan.x ≤ step.insideTangents ∧
      plan.spec = singleForwardSpec u (n+1) a c step.insideTangents ∧
      prefixPlan.rule = .frozenPrefix ∧
      prefixPlan.seed = none ∧ prefixPlan.child = none ∧
      prefixPlan.spec = singleForwardSpec u n a c b ∧ prefixPlan.H = n ∧
      prefixPlan.t = a+u ∧ prefixPlan.used = R ∧
      10 ≤ n ∧ 3*u+4 ≤ n ∧
      (prefixPlan.base = .absorb ∧ (a+u+c)*(3*n-8) ≤ Nat.fast_choose n 3 ∨
       prefixPlan.base = .mixed ∧ (a+u)*(3*n-8) ≤ Nat.fast_choose n 3 ∧
        (c = 0 ∨ ordinaryCubicNominal n (a+u) c 0+(3*n-8)*(n-2-1) < Nat.fast_choose n 3)) ∧
      (b = 0 ∨ R+(b-1)*4+(3*n-8)*3 < Nat.fast_choose n 3) ∧
      prefixPlan.spec.nominal+plan.x ≤ Nat.fast_choose n 3 ∧
      3*(a+plan.x)+c+u ≤ Nat.fast_choose n 2 ∧
      plan.spec.nominal+step.insideCones = right.nominal)
  | _ => false

set_option maxHeartbeats 1000000 in
theorem forward_peel_sound {K : Type*} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) {s child : MixedState} {step : InternalStep}
    {right : RightSystem} {plan prefixPlan : PlanLiteral}
    (hs : s.correlatedSupported = true) (core : step.checkCore s = some (child,right))
    (ok : forwardPeelCheck s step right plan prefixPlan = true)
    (left : CorrelatedAchieves K child) : CorrelatedAchieves K s := by
  cases hp : s.projections with
  | none => simp [forwardPeelCheck,hp] at ok
  | some ps =>
    rcases ps with _ | ⟨z,rest⟩
    · simp [forwardPeelCheck,hp] at ok
    cases rest with
    | cons => simp [forwardPeelCheck,hp] at ok
    | nil =>
      simp only [forwardPeelCheck,hp,decide_eq_true_eq,← Nat.choose_eq_fast_choose] at ok
      obtain ⟨hq,ht,hd,hl,hcount,hv,_,_,_,_,_,hx,hParent,_,_,_,hPrefix,_,_,_,
        hn,hRoom,hProxy,hCut,hLeft,hRight,hBudget⟩ := ok
      obtain ⟨q,h,a,b,bs,t,d,e⟩ := s
      dsimp only at hq ht hd
      subst q t d
      let u := z.1.block.shape.planes
      let p := 2+h
      let A := a-step.insideTangents
      let C := b-step.insideCones
      let B := step.insideTangents-plan.x
      have hv' : 1 ≤ u := by change 3 ≤ u at hv; omega
      rw [hParent,singleForwardSpec_nominal] at hBudget
      rw [hPrefix,singleForwardSpec_nominal] at hLeft
      rw [singleForwardSpec_nominal] at hCut
      have proxy : OrdinaryCubicIndependent K p (A+u) C 0 := by
        rcases hProxy with ⟨_,ha⟩ | ⟨_,ht,hc'⟩
        · exact ordinary_cubic_prefix_of_computations hc hn ha (Or.inl rfl)
        · let z : PlanLiteral :=
            { sourceId := 0, spec := ⟨p,A+u,C,0,[]⟩, rule := .prefix, base := .mixed,
              H := p, t := A+u, used := ordinaryCubicNominal p (A+u) C 0 }
          have checked : ordinaryMixedPrefixCheck z = true := by
            simp only [ordinaryMixedPrefixCheck,z,decide_eq_true_eq,← Nat.choose_eq_fast_choose]
            exact ⟨trivial,trivial,trivial,trivial,trivial,hn,trivial,trivial,trivial,ht,hc',Or.inl ⟨trivial,trivial⟩⟩
          exact ordinary_mixed_prefix_check_sound hc checked
      have actual := forward_enhanced_peel_of_prefix (K := K) hv'
        (n := p) (a := A) (c := C) (b := B) (x := plan.x) hn hRoom proxy hCut hLeft hRight
      have eb : B+plan.x = step.insideTangents := Nat.sub_add_cancel hx
      rw [eb] at actual
      let G := ProjectionSlots [z]
      let _ : Nonempty G := ⟨⟨0,⟨0,by change 0 < z.1.count; omega⟩⟩⟩
      have dimEq : p+1 = 3+h := by dsimp [p]; omega
      have transport (v : ℕ) (he : v = 3+h) (fit : 3*u ≤ finrank K (Fin v → K))
          (w : CubicMixedRank (forwardCubicSpace (K := K) (H := Fin v → K) hv' fit)
            A C step.insideTangents (u*(v-2)+loss u+ordinaryCubicNominal v A C step.insideTangents)) :
          CubicMixedRank (forwardCubicSpace (K := K) (H := Coord K (3+h)) hv'
            (by rw [finrank_coord]; change 3*u+4 ≤ p at hRoom; omega))
            A C step.insideTangents (u*(3+h-2)+loss u+ordinaryCubicNominal (3+h) A C step.insideTangents) := by
        subst v
        exact w
      have rank := transport (p+1) dimEq _ actual
      have horbit : CubicOrbitRank (G := G) (fun _ =>
          forwardCubicSpace (K := K) (H := Coord K (3+h)) hv'
            (by rw [finrank_coord]; change 3*u+4 ≤ p at hRoom; omega))
          A C step.insideTangents (u*(3+h-2)+loss u+ordinaryCubicNominal (3+h) A C step.insideTangents) := by
        refine ⟨fun _ => LinearEquiv.refl K _,?_⟩
        simpa only [orbitSum,moved,LinearEquiv.refl_toLinearMap,exteriorPower.map_id,Submodule.map_id,
          iSup_const] using rank
      have budget : (u*(3+h-2)+loss u+ordinaryCubicNominal (3+h) A C step.insideTangents)+
          step.insideCones = right.nominal := by
        change (u*(p+1-2)+loss u+ordinaryCubicNominal (p+1) A C step.insideTangents)+
          step.insideCones = right.nominal at hBudget
        simpa only [dimEq] using hBudget
      exact sound_forward_enhanced_cubic hs hp core (fun _ => u)
        (fun i => by
          have hi := i.isLt
          change i.val < 1 at hi
          have he : i = 0 := Fin.ext (by change i.val = 0; omega)
          subst i
          exact hl)
        (fun _ => hv) (fun _ => by change 3*u+4 ≤ p at hRoom; omega) budget horbit left

/-- One predecessor link is sufficient for the checked one-step peel. -/
def forwardPeelOverride (plans : Array PlanLiteral) : OrdinaryArchive.ExtraOverride :=
  fun s step right link => !link.paired && (plans[link.plan]?).any fun plan =>
    plan.child.any fun i => i < link.plan && (plans[i]?).any (forwardPeelCheck s step right plan)

theorem forward_peel_override_sound {K : Type*} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) (plans : Array PlanLiteral)
    {s child : MixedState} {step : InternalStep} {right : RightSystem} {link : PlanLink}
    (hs : s.correlatedSupported = true) (core : step.checkCore s = some (child,right))
    (ok : forwardPeelOverride plans s step right link = true)
    (left : CorrelatedAchieves K child) : CorrelatedAchieves K s := by
  have check := (Bool.and_eq_true_iff.mp ok).2
  cases hp : plans[link.plan]? with
  | none => simp [hp] at check
  | some plan =>
    cases hi : plan.child with
    | none => simp [hp,hi] at check
    | some i =>
      cases hq : plans[i]? with
      | none => simp [hp,hi,hq] at check
      | some prefixPlan =>
        simp only [hp,hi,hq,Option.any,Bool.and_eq_true] at check
        exact forward_peel_sound hc hs core check.2 left

end
end BDD.GeneralDegree.CubicAlternative
