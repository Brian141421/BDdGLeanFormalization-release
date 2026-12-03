module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.SingleCommonReplay
import Mathlib.Tactic

open Module ExteriorSquare

namespace BDD.GeneralDegree.CubicAlternative

open Multiway PacketData UnitTransfer ExteriorOrbit

@[expose] public section

universe u

def retainedChildCheck (template : ℕ → ℕ → ℕ → ℕ → ℕ → CubicSpecLiteral)
    (size n a c b : ℕ) (p q : PlanLiteral) : Bool :=
  let m := n-1
  let L := (template size m a c (b-p.x)).nominal+p.x
  let R := 3*(a+p.x)+c+size
  decide (p.spec = template size n a c b ∧ p.rule = .peel ∧ p.seed = none ∧
    p.allocation = [] ∧ 0 < p.x ∧ p.x ≤ b ∧ 3*size+4 ≤ m ∧
    q.spec = template size m a c (b-p.x) ∧
    p.leftRank = L ∧ p.rightRank = R ∧ L ≤ Nat.fast_choose m 3 ∧
    R ≤ Nat.fast_choose m 2 ∧ L+R = p.spec.nominal)

def retainedFrozenChildCheck (template : ℕ → ℕ → ℕ → ℕ → ℕ → CubicSpecLiteral)
    (size n a c b : ℕ) (p q : PlanLiteral) : Bool :=
  let R := (template size n a c 0).nominal
  decide (p.spec = template size n a c b ∧ p.rule = .frozenPrefix ∧ p.seed = none ∧
    10 ≤ n ∧ 3*size+4 ≤ n ∧ q.spec = ⟨n,a+size,c,0,[]⟩ ∧
    p.H = n ∧ p.t = a+size ∧ p.used = R ∧
    (b = 0 ∨ R+(b-1)*4+(3*n-8)*3 < Nat.fast_choose n 3))

private theorem forwardSpec_nominal (size n a c b : ℕ) :
    (singleForwardSpec size n a c b).nominal =
      size*(n-2)+loss size+ordinaryCubicNominal n a c b := by
  simp [singleForwardSpec,CubicSpecLiteral.nominal,ordinaryCubicNominal]
  ac_rfl

def retainedPeelChainCheck (template : ℕ → ℕ → ℕ → ℕ → ℕ → CubicSpecLiteral)
    (ps : Array PlanLiteral) (eligible : ℕ → Bool) (size : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => false
  | fuel+1, j, n, a, c, b => (ps[j]?).any fun p =>
    p.child.any fun i => i < j && (ps[i]?).any fun q =>
      (retainedFrozenChildCheck template size n a c b p q && eligible i) ||
      (retainedChildCheck template size n a c b p q &&
        retainedPeelChainCheck template ps eligible size fuel i (n-1) a c (b-p.x))

def forwardPeelChainCheck (ps : Array PlanLiteral) (eligible : ℕ → Bool) (size : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  retainedPeelChainCheck singleForwardSpec ps eligible size

set_option maxHeartbeats 600000 in
theorem forward_peel_chain_sound {K : Type u} [Field K] [CharZero K]
    (ps : Array PlanLiteral) {eligible : ℕ → Bool}
    (plans : ∀ i, eligible i = true → OrdinaryCubicIndependent K ps[i]!.spec.n
      ps[i]!.spec.a ps[i]!.spec.c ps[i]!.spec.b)
    {size n a c b j fuel : ℕ} (sizePos : 1 ≤ size) (room : 3*size ≤ n)
    (ok : forwardPeelChainCheck ps eligible size fuel j n a c b = true) :
    CubicMixedRank (forwardCubicSpace (K := K) (H := Fin n → K) sizePos
      (by rw [finrank_coord]; exact room))
      a c b (size*(n-2)+loss size+ordinaryCubicNominal n a c b) := by
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  induction fuel generalizing j n b with
  | zero => contradiction
  | succ fuel ih =>
    cases hp : ps[j]? with
    | none => simp [forwardPeelChainCheck,retainedPeelChainCheck,hp] at ok
    | some p =>
      cases hi : p.child with
      | none => simp [forwardPeelChainCheck,retainedPeelChainCheck,hp,hi] at ok
      | some i =>
        cases hq : ps[i]? with
        | none => simp [forwardPeelChainCheck,retainedPeelChainCheck,hp,hi,hq] at ok
        | some q =>
          simp only [forwardPeelChainCheck,retainedPeelChainCheck,hp,hi,hq,Option.any,Bool.and_eq_true,
            Bool.or_eq_true_iff] at ok
          rcases ok.2 with ⟨base,ordinary⟩ | ⟨peel,smaller⟩
          · simp only [retainedFrozenChildCheck,decide_eq_true_eq,← Nat.choose_eq_fast_choose] at base
            obtain ⟨_,_,_,hn,hroom,spec,_,_,_,cut⟩ := base
            rw [forwardSpec_nominal] at cut
            have initial := plans i ordinary
            rw [show ps[i]! = q by simp [getElem!_def,hq],spec] at initial
            have w := forward_frozen_prefix_of_prefix (K := K) (J := Unit)
              (a := a) (c := c) (b := b) hn (fun _ => size) (fun _ => sizePos)
              (fun _ => room) (by simpa using hroom) (by simpa using initial) (by simpa using cut)
            exact (cubicOrbitRank_unit_iff _).mp (by simpa using w)
          · simp only [retainedChildCheck,decide_eq_true_eq,← Nat.choose_eq_fast_choose] at peel
            obtain ⟨_,_,_,_,_,hx,hroom,_,_,_,cap,square,_⟩ := peel
            rw [forwardSpec_nominal] at cap
            have w := forward_enhanced_peel_of_child (K := K) sizePos hroom
              (ih (by omega) smaller) cap square
            rw [Nat.sub_add_cancel hx] at w
            have resize (m : ℕ) (eq : m = n) (fit : 3*size ≤ finrank K (Fin m → K))
                (h : CubicMixedRank (forwardCubicSpace (K := K) (H := Fin m → K) sizePos fit)
                  a c b (size*(m-2)+loss size+ordinaryCubicNominal m a c b)) :
                CubicMixedRank (forwardCubicSpace (K := K) (H := Fin n → K) sizePos
                  (by rw [finrank_coord]; exact room))
                  a c b (size*(n-2)+loss size+ordinaryCubicNominal n a c b) := by
              subst m
              exact h
            exact resize (n-1+1) (by omega) _ w

def forwardChainOverride (ps : Array PlanLiteral) (eligible : ℕ → Bool) :
    OrdinaryArchive.ExtraOverride :=
  fun s step right link =>
    match s.projections with
    | some [z] =>
      let u := z.1.block.shape.planes
      let n := 3+s.height
      let a := s.tangents-step.insideTangents
      let c := s.cones-step.insideCones
      let b := step.insideTangents
      !link.paired && decide (s.degree = 4 ∧ s.tag = .enhanced ∧ s.dual = false ∧
        z.1.block = .multi u ∧ z.1.count = 1 ∧ 3 ≤ u ∧ 3*u ≤ n ∧
        (singleForwardSpec u n a c b).nominal+step.insideCones = right.nominal) &&
        forwardPeelChainCheck ps eligible u (link.plan+1) link.plan n a c b
    | _ => false

set_option maxHeartbeats 1000000 in
theorem forward_chain_override_sound {K : Type u} [Field K] [CharZero K]
    (ps : Array PlanLiteral) {eligible : ℕ → Bool}
    (plans : ∀ i, eligible i = true → OrdinaryCubicIndependent K ps[i]!.spec.n
      ps[i]!.spec.a ps[i]!.spec.c ps[i]!.spec.b)
    {s child : MixedState} {step : InternalStep} {right : RightSystem} {link : PlanLink}
    (hs : s.correlatedSupported = true) (core : step.checkCore s = some (child,right))
    (ok : forwardChainOverride ps eligible s step right link = true)
    (left : CorrelatedAchieves K child) : CorrelatedAchieves K s := by
  cases hp : s.projections with
  | none => simp [forwardChainOverride,hp] at ok
  | some zs =>
    rcases zs with _ | ⟨z,rest⟩
    · simp [forwardChainOverride,hp] at ok
    cases rest with
    | cons => simp [forwardChainOverride,hp] at ok
    | nil =>
      simp only [forwardChainOverride,hp,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨⟨_,hq,htag,hdual,hl,hcount,hv,hroom,budget⟩,chain⟩ := ok
      obtain ⟨q,h,a,b,bs,t,d,e⟩ := s
      dsimp only at hq htag hdual
      subst q t d
      let u := z.1.block.shape.planes
      let n := 3+h
      let A := a-step.insideTangents
      let C := b-step.insideCones
      let B := step.insideTangents
      have pos : 1 ≤ u := le_trans (by decide : 1 ≤ 3) hv
      have actual := forward_peel_chain_sound ps plans pos hroom chain
      let := single_copy_nonempty z hcount
      have orbit : CubicOrbitRank (G := SingleCopies z)
          (fun _ => forwardCubicSpace (K := K) (H := Coord K n) pos
            (by rw [finrank_coord]; exact hroom))
          A C B (u*(n-2)+loss u+ordinaryCubicNominal n A C B) := by
        refine ⟨fun _ => LinearEquiv.refl K _,?_⟩
        simpa only [orbitSum,LinearEquiv.refl_toLinearMap,exteriorPower.map_id,Submodule.map_id,
          iSup_const] using actual
      rw [forwardSpec_nominal] at budget
      exact sound_forward_enhanced_cubic hs hp core (fun _ => u)
        (fun i => by rw [single_index_zero z i]; exact hl) (fun _ => hv)
        (fun _ => hroom) budget orbit left

end
end BDD.GeneralDegree.CubicAlternative
