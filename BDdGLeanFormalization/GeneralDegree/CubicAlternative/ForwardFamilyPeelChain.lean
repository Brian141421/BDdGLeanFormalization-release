module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.RetainedRadialFamily
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.FourEnhancedReplay
import Mathlib.Tactic

open Module ExteriorSquare

namespace BDD.GeneralDegree.CubicAlternative

open Multiway PacketData UnitTransfer ExteriorOrbit FixedRectangular

@[expose] public section

universe u

def forwardFamilyPeelChainCheck (plans : Array PlanLiteral) (eligible : ℕ → Bool)
    (ps : List (BlockMultiplicity × Projection)) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  retainedPeelChainCheck (fun _ => forwardSpec ps) plans eligible
    (∑ j : ProjectionSlots ps, projectionSize j.1)

private theorem forward_family_spec_nominal (ps : List (BlockMultiplicity × Projection))
    (n a c b : ℕ) : (forwardSpec ps n a c b).nominal =
      (∑ z : ProjectionSlots ps, (projectionSize z.1*(n-2)+loss (projectionSize z.1))) +
        ordinaryCubicNominal n a c b := by
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,
    forwardSpec,CubicSpecLiteral.nominal,List.map_ofFn,List.sum_ofFn,Function.comp_apply,
    ordinaryCubicNominal]
  ac_rfl

private theorem forward_family_room {J : Type*} [Fintype J] (s : J → ℕ) {n : ℕ}
    (room : 3*(∑ j, s j)+4 ≤ n) (j : J) : 3*s j ≤ n := by
  classical
  have le : s j ≤ ∑ j, s j := Finset.single_le_sum (fun i _ => Nat.zero_le (s i)) (Finset.mem_univ j)
  omega

set_option maxHeartbeats 850000 in
/-- Replay an acyclic chain of pure peels for all enhanced radial copies.
A terminal frozen prefix counts one ordinary proxy per retained pair. -/
theorem forward_family_peel_chain_sound {K : Type u} [Field K] [CharZero K]
    (plans : Array PlanLiteral) {eligible : ℕ → Bool}
    (ordinary : ∀ i, eligible i = true → OrdinaryCubicIndependent K plans[i]!.spec.n
      plans[i]!.spec.a plans[i]!.spec.c plans[i]!.spec.b)
    (ps : List (BlockMultiplicity × Projection))
    {n a c b j fuel : ℕ} (pos : ∀ i : Fin ps.length, 1 ≤ projectionSize i)
    (positive : 0 < ∑ z : ProjectionSlots ps, projectionSize z.1)
    (room : 3*(∑ z : ProjectionSlots ps, projectionSize z.1)+4 ≤ n)
    (ok : forwardFamilyPeelChainCheck plans eligible ps fuel j n a c b = true) :
    CubicOrbitRank (G := ProjectionSlots ps)
      (fun z : ProjectionSlots ps => forwardCubicSpace (K := K) (H := Fin n → K) (pos z.1)
        (by rw [finrank_coord]; exact forward_family_room _ room z))
      a c b ((∑ z : ProjectionSlots ps, (projectionSize z.1*(n-2)+loss (projectionSize z.1))) +
        ordinaryCubicNominal n a c b) := by
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  let s (z : ProjectionSlots ps) := projectionSize z.1
  induction fuel generalizing j n b with
  | zero => contradiction
  | succ fuel ih =>
    cases hp : plans[j]? with
    | none => simp [forwardFamilyPeelChainCheck,retainedPeelChainCheck,hp] at ok
    | some p =>
      cases hi : p.child with
      | none => simp [forwardFamilyPeelChainCheck,retainedPeelChainCheck,hp,hi] at ok
      | some i =>
        cases hq : plans[i]? with
        | none => simp [forwardFamilyPeelChainCheck,retainedPeelChainCheck,hp,hi,hq] at ok
        | some q =>
          simp only [forwardFamilyPeelChainCheck,retainedPeelChainCheck,hp,hi,hq,Option.any,
            Bool.and_eq_true,Bool.or_eq_true_iff] at ok
          rcases ok.2 with ⟨base,eligible_i⟩ | ⟨peel,smaller⟩
          · simp only [retainedFrozenChildCheck,decide_eq_true_eq,← Nat.choose_eq_fast_choose] at base
            obtain ⟨_,_,_,hn,_,spec,_,_,_,cut⟩ := base
            rw [forward_family_spec_nominal] at cut
            have initial := ordinary i eligible_i
            rw [show plans[i]! = q by simp [getElem!_def,hq],spec] at initial
            have supp : (∑ z, 3*s z)+4 ≤ n := by rwa [← Finset.mul_sum]
            exact forward_frozen_prefix_of_prefix hn s (fun z => pos z.1)
              (forward_family_room s room) supp initial cut
          · simp only [retainedChildCheck,decide_eq_true_eq,← Nat.choose_eq_fast_choose] at peel
            obtain ⟨_,_,_,_,_,hx,hroom,_,_,_,cap,square,_⟩ := peel
            rw [forward_family_spec_nominal] at cap
            have child := ih hroom smaller
            have large : 5 ≤ n-1 := by omega
            have w := forward_family_peel_of_child s (fun z => pos z.1) large
              (forward_family_room s hroom) child cap square
            rw [Nat.sub_add_cancel hx] at w
            have resize (m : ℕ) (eq : m = n) (fit : ∀ z, 3*s z ≤ m)
                (h : CubicOrbitRank (fun z : ProjectionSlots ps => forwardCubicSpace (K := K) (H := Fin m → K) (pos z.1)
                  (by rw [finrank_coord]; exact fit z)) a c b
                  ((∑ z, (s z*(m-2)+loss (s z)))+ordinaryCubicNominal m a c b)) :
                CubicOrbitRank (fun z : ProjectionSlots ps => forwardCubicSpace (K := K) (H := Fin n → K) (pos z.1)
                  (by rw [finrank_coord]; exact forward_family_room s room z)) a c b
                  ((∑ z, (s z*(n-2)+loss (s z)))+ordinaryCubicNominal n a c b) := by
              subst m
              exact h
            exact resize (n-1+1) (by omega) (fun z =>
              (forward_family_room s room z).trans (by omega)) w

private theorem forward_family_valid_positive {label : LocalBlock}
    (valid : label = .four ∨ ∃ u, label = .multi u ∧ 3 ≤ u) : 1 ≤ label.shape.planes := by
  rcases valid with rfl | ⟨u,rfl,hu⟩
  · decide
  · exact le_trans (by decide : 1 ≤ 3) hu

private theorem forward_family_model {K : Type u} [Field K] [CharZero K]
    {h n : ℕ} (hn : n = 3+h) (label : LocalBlock) (p : Projection)
    (valid : label = .four ∨ ∃ u, label = .multi u ∧ 3 ≤ u)
    (room : 3*label.shape.planes ≤ n)
    (pr : localProjection 4 h .enhanced false label = some p) :
    ∃ M : SplitModel K (Coord K n) _ _
      (correlatedTemplateAt K 4 h .enhanced false label)
      (correlatedTemplateAt K 4 (h-1) .cone false label) p.right p.continues,
      OrbitRelated M.right (forwardCubicSpace (K := K) (H := Coord K n)
        (s := label.shape.planes) (forward_family_valid_positive valid)
        (by rw [finrank_coord]; exact room)) := by
  have hd : finrank K (Coord K n) = 3+h := (finrank_coord K _).trans hn
  rcases valid with rfl | ⟨u,rfl,hu⟩
  · have fit : 3*2 ≤ finrank K (Coord K n) := by
      rw [finrank_coord]
      exact room
    have hh : 2 ≤ h := by
      by_contra ht
      simp [localProjection,LocalBlock.shape,LocalBlock.valid,ht] at pr
    have pr' : p = ⟨2*(h+1)+4,0,2*(h+1)+4,false⟩ := by
      symm
      simpa [localProjection,LocalBlock.shape,LocalBlock.valid,hh] using pr
    subst p
    exact four_enhanced_replay_model hd fit
  · change 3*u ≤ n at room
    have fit : 3*u ≤ finrank K (Coord K n) := by
      rw [finrank_coord]
      exact room
    have hh : 2*u-2 ≤ h := by omega
    have room' : 3*u-3 ≤ h := by omega
    have hd' : 2+(2*u-2) ≤ 4+h := by omega
    have pr' : p = ⟨u*(h+1)+loss u,0,u*(h+1)+loss u,false⟩ := by
      symm
      simpa [localProjection,LocalBlock.shape,LocalBlock.valid,hu,hh,room',hd',loss] using pr
    subst p
    obtain ⟨M,_,eq⟩ := forwardEnhanced_replay_model hu hd fit
    exact ⟨M,eq⟩

def forwardFamilyChainOverride (plans : Array PlanLiteral) (eligible : ℕ → Bool) :
    OrdinaryArchive.ExtraOverride :=
  fun s step right link =>
    match s.projections with
    | none => false
    | some ps =>
      let n := 3+s.height
      let a := s.tangents-step.insideTangents
      let c := s.cones-step.insideCones
      let b := step.insideTangents
      let total := ∑ z : ProjectionSlots ps, projectionSize z.1
      !link.paired && decide (s.degree = 4 ∧ s.tag = .enhanced ∧ s.dual = false ∧
        (∀ i : Fin ps.length, ((ps.get i).1.block = .four ∨
          (ps.get i).1.block = .multi (projectionSize i) ∧ 3 ≤ projectionSize i) ∧
          3*projectionSize i ≤ n) ∧
        0 < total ∧ 3*total+4 ≤ n ∧ (forwardSpec ps n a c b).nominal+step.insideCones = right.nominal) &&
        forwardFamilyPeelChainCheck plans eligible ps (link.plan+1) link.plan n a c b

set_option maxHeartbeats 850000 in
theorem forward_family_chain_override_sound {K : Type u} [Field K] [CharZero K]
    (plans : Array PlanLiteral) {eligible : ℕ → Bool}
    (ordinary : ∀ i, eligible i = true → OrdinaryCubicIndependent K plans[i]!.spec.n
      plans[i]!.spec.a plans[i]!.spec.c plans[i]!.spec.b)
    {s child : MixedState} {step : InternalStep} {right : RightSystem} {link : PlanLink}
    (hs : s.correlatedSupported = true) (core : step.checkCore s = some (child,right))
    (ok : forwardFamilyChainOverride plans eligible s step right link = true)
    (left : CorrelatedAchieves K child) : CorrelatedAchieves K s := by
  cases hp : s.projections with
  | none => simp [forwardFamilyChainOverride,hp] at ok
  | some ps =>
    simp only [forwardFamilyChainOverride,hp,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨_,degree,tag,dual,labels,pos,room,budget⟩,chain⟩ := ok
    obtain ⟨q,h,a,b,bs,t,d,e⟩ := s
    dsimp only at degree tag dual
    subst q t d
    have valid (i : Fin ps.length) : (ps.get i).1.block = .four ∨
        ∃ u, (ps.get i).1.block = .multi u ∧ 3 ≤ u :=
      (labels i).1.imp id (fun e => ⟨projectionSize i,e⟩)
    have positive (i : Fin ps.length) : 1 ≤ projectionSize i :=
      forward_family_valid_positive (valid i)
    have actual := forward_family_peel_chain_sound plans ordinary ps positive pos room chain
    have models (i : Fin ps.length) := forward_family_model (K := K) (n := 3+h) rfl
      (ps.get i).1.block (ps.get i).2 (valid i) (labels i).2
      (MixedState.projections_mem hp (List.get_mem ps i))
    choose M hM using models
    rw [forward_family_spec_nominal] at budget
    exact sound_direct_cubic_model hs hp core M budget
      (CubicOrbitRank.of_related (fun z : ProjectionSlots ps => hM z.1) actual) left

end
end BDD.GeneralDegree.CubicAlternative
