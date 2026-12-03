module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.OrdinaryPaired
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.PacketData.PilotRouting
public import BDdGLeanFormalization.GeneralDegree.Multiway.RootSoundness
import Mathlib.Tactic
import all Mathlib.Data.List.Sort
import all BDdGLeanFormalization.GeneralDegree.Replay

open Module exteriorPower

namespace BDD.GeneralDegree.CubicAlternative

open PacketData Multiway

@[expose] public section

def ordinaryPrefixCheck (p : PlanLiteral) : Bool :=
  let z := p.spec
  decide (p.rule = .prefix ∧ p.base = .absorb ∧ p.seed = none ∧ p.child = none ∧
    z.groups = [] ∧ 10 ≤ z.n ∧ (z.a+z.c)*(3*z.n-8) ≤ Nat.fast_choose z.n 3 ∧
    (z.b = 0 ∨ ordinaryCubicNominal z.n z.a z.c 0 + (z.b-1)*4+(3*z.n-8)*3 <
      Nat.fast_choose z.n 3))

def ordinaryPeelCheck (child parent : ℕ) (z p : PlanLiteral) : Bool :=
  let n := z.spec.n
  let s := p.spec
  decide (child < parent ∧ p.rule = .peel ∧ p.child = some child ∧ p.seed = none ∧
    p.group = none ∧ p.removed = 0 ∧ p.allocation = [] ∧
    s.groups = [] ∧ z.spec.groups = [] ∧ 5 ≤ n ∧ 0 < p.x ∧ p.x ≤ s.b ∧
    s.n = n+1 ∧ s.a = z.spec.a ∧ s.c = z.spec.c ∧ z.spec.b = s.b-p.x ∧
    ordinaryCubicNominal n s.a s.c (s.b-p.x)+p.x ≤ Nat.fast_choose n 3 ∧
    3*(s.a+p.x)+s.c ≤ Nat.fast_choose n 2)

variable {K : Type*} [Field K] [CharZero K]

theorem ordinaryPrefixCheck_sound (hc : BDD.Computations.ComputeOK) {p : PlanLiteral}
    (checked : ordinaryPrefixCheck p = true) :
    OrdinaryCubicIndependent K p.spec.n p.spec.a p.spec.c p.spec.b := by
  simp only [ordinaryPrefixCheck,decide_eq_true_eq,← Nat.choose_eq_fast_choose] at checked
  obtain ⟨_,_,_,_,_,hn,ha,hcut⟩ := checked
  apply ordinary_cubic_prefix_of_computations hc hn ha
  simpa only [ordinaryCubicNominal,Nat.mul_zero,Nat.add_zero] using hcut

theorem ordinaryPeelCheck_sound {i j : ℕ} {p z : PlanLiteral}
    (checked : ordinaryPeelCheck i j z p = true)
    (child : OrdinaryCubicIndependent K z.spec.n z.spec.a z.spec.c z.spec.b) :
    OrdinaryCubicIndependent K p.spec.n p.spec.a p.spec.c p.spec.b := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  simp only [ordinaryPeelCheck,decide_eq_true_eq,← Nat.choose_eq_fast_choose] at checked
  obtain ⟨_,_,_,_,_,_,_,_,_,hn,_,hx,he,ha,hc,hb,hL,hR⟩ := checked
  rw [he]
  exact ordinary_cubic_peel hn hx hL hR (by simpa only [ha,hc,← hb] using child)

set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

theorem plan8431 (hc : BDD.Computations.ComputeOK) :
    OrdinaryCubicIndependent K allPlans[3]!.spec.n allPlans[3]!.spec.a
      allPlans[3]!.spec.c allPlans[3]!.spec.b :=
  ordinaryPrefixCheck_sound hc (by decide +kernel)

theorem plan8432 (hc : BDD.Computations.ComputeOK) :
    OrdinaryCubicIndependent K allPlans[4]!.spec.n allPlans[4]!.spec.a
      allPlans[4]!.spec.c allPlans[4]!.spec.b :=
  ordinaryPeelCheck_sound (i := 3) (j := 4) (z := allPlans[3]!) (by decide +kernel) (plan8431 hc)

theorem plan8439 (hc : BDD.Computations.ComputeOK) :
    OrdinaryCubicIndependent K allPlans[5]!.spec.n allPlans[5]!.spec.a
      allPlans[5]!.spec.c allPlans[5]!.spec.b :=
  ordinaryPrefixCheck_sound hc (by decide +kernel)

theorem plan8440 (hc : BDD.Computations.ComputeOK) :
    OrdinaryCubicIndependent K allPlans[6]!.spec.n allPlans[6]!.spec.a
      allPlans[6]!.spec.c allPlans[6]!.spec.b :=
  ordinaryPeelCheck_sound (i := 5) (j := 6) (z := allPlans[5]!) (by decide +kernel) (plan8439 hc)

theorem plan8441 (hc : BDD.Computations.ComputeOK) :
    OrdinaryCubicIndependent K allPlans[7]!.spec.n allPlans[7]!.spec.a
      allPlans[7]!.spec.c allPlans[7]!.spec.b :=
  ordinaryPeelCheck_sound (i := 6) (j := 7) (z := allPlans[6]!) (by decide +kernel) (plan8440 hc)

/-- Replay original signed rectangular transitions to a specified endpoint.
The endpoint must be the exact leaf of the given path. -/
def MixedPath.checkedTo (endpoint : MixedState) : MixedPath → Bool
  | .split s step next =>
    s.correlatedSupported &&
      (step.check s).any (fun (child,_) => decide (child = next.state)) &&
      checkedTo endpoint next
  | .terminal s _ => decide (s = endpoint)
  | .rankInput _ => false

theorem MixedPath.sound_checkedTo {endpoint : MixedState} (h : CorrelatedAchieves K endpoint)
    {p : MixedPath} (hc : MixedPath.checkedTo endpoint p = true) : CorrelatedAchieves K p.state := by
  induction p with
  | rankInput s => contradiction
  | terminal s t =>
    have hs : s = endpoint := of_decide_eq_true hc
    exact hs ▸ h
  | split s step p ih =>
    cases he : step.check s with
    | none => simp [MixedPath.checkedTo,he] at hc
    | some result =>
      obtain ⟨child,right⟩ := result
      simp only [MixedPath.checkedTo,he,Option.any,Bool.and_eq_true,decide_eq_true_eq] at hc
      exact InternalStep.sound_correlated_rectangular hc.1.1 he (hc.1.2 ▸ ih hc.2)

def gr5_49_paired_state : MixedState := ⟨44,3,23,3289,[],.cone,true,0⟩
def gr6_29_paired_state : MixedState := ⟨23,3,12,440,[],.cone,true,0⟩

theorem paired49 (hc : BDD.Computations.ComputeOK) : CorrelatedAchieves K gr5_49_paired_state :=
  paired_zero_dual_achieves hc (beta := 322) (c := 2967) rfl (by decide +kernel) (plan8432 hc)

theorem paired29 (hc : BDD.Computations.ComputeOK) : CorrelatedAchieves K gr6_29_paired_state :=
  paired_zero_dual_achieves hc (beta := 88) (c := 352) rfl (by decide +kernel) (plan8441 hc)

theorem gr5_49_floor (hc : BDD.Computations.ComputeOK) : AchievesRoot K ⟨5,44,8628⟩ := by
  let r := root_5_44_8628
  exact RootStep.sound_correlated (step := r.step)
    (left := r.leftPath.state) (right := r.rightPath.state) (by decide +kernel)
    (MixedPath.sound_correlated_rectangular_closed hc (path := r.leftPath) (by decide +kernel) (by decide +kernel))
    (MixedPath.sound_checkedTo (p := r.rightPath) (paired49 hc) (by decide +kernel))

theorem gr5_49_ceil (hc : BDD.Computations.ComputeOK) : AchievesRoot K ⟨5,44,8629⟩ := by
  let r := root_5_44_8629
  exact RootStep.sound_correlated (step := r.step)
    (left := r.leftPath.state) (right := r.rightPath.state) (by decide +kernel)
    (MixedPath.sound_correlated_rectangular_closed hc (path := r.leftPath) (by decide +kernel) (by decide +kernel))
    (MixedPath.sound_checkedTo (p := r.rightPath) (paired49 hc) (by decide +kernel))

theorem gr6_29_floor (hc : BDD.Computations.ComputeOK) : AchievesRoot K ⟨6,23,3417⟩ := by
  let r := root_6_23_3417
  exact RootStep.sound_correlated (step := r.step)
    (left := r.leftPath.state) (right := r.rightPath.state) (by decide +kernel)
    (MixedPath.sound_correlated_rectangular_closed hc (path := r.leftPath) (by decide +kernel) (by decide +kernel))
    (MixedPath.sound_checkedTo (p := r.rightPath) (paired29 hc) (by decide +kernel))

theorem gr5_49_profile (hc : BDD.Computations.ComputeOK) (r : ℕ) :
    fullGenericRank K 4 49 r = min (221*r) 1906884 := by
  have hlo : floorOrder 5 44 = 8628 := by rw [floorOrder,← replayCapacity_eq]; decide +kernel
  have hhi : ceilOrder 5 44 = 8629 := by rw [ceilOrder,← replayCapacity_eq]; decide +kernel
  have hp := ordinary_profile_of_checkpoints K (k := 5) (d := 44) (by decide)
    (hlo.symm ▸ gr5_49_floor hc) (hhi.symm ▸ gr5_49_ceil hc) r
  have hn : capacity 5 44 = 1906884 := by rw [← replayCapacity_eq]; decide +kernel
  simpa only [hn,tangentSize,Nat.mul_comm r] using hp

theorem gr5_49_8628_rank (hc : BDD.Computations.ComputeOK) : fullGenericRank K 4 49 8628 = 1906788 :=
  (gr5_49_profile hc _).trans (by decide +kernel)

theorem gr5_49_8629_rank (hc : BDD.Computations.ComputeOK) : fullGenericRank K 4 49 8629 = 1906884 :=
  (gr5_49_profile hc _).trans (by decide +kernel)

theorem gr6_29_3417_rank (hc : BDD.Computations.ComputeOK) : fullGenericRank K 5 29 3417 = 474963 := by
  have hu := rank_profile_upper (K := K) (p := 5) (n := 29) (by decide) 3417
  have hl := gr6_29_floor (K := K) hc
  have he : min (RootKey.ambient ⟨6,23,3417⟩) (RootKey.nominal ⟨6,23,3417⟩) = 474963 := by
    rw [RootKey.ambient,← replayCapacity_eq]
    decide +kernel
  exact le_antisymm (hu.trans (by rw [Nat.choose_eq_fast_choose]; decide +kernel))
    (he ▸ hl)

end
end BDD.GeneralDegree.CubicAlternative
