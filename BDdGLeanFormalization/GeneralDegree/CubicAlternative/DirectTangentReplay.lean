module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.FourTangentReplay
import Mathlib.Tactic

open Module exteriorPower ExteriorSquare

namespace BDD.GeneralDegree.CubicAlternative

open Multiway SmallBlocks UnitTransfer FixedRectangular PacketData

@[expose] public section

universe u

/-- A reverse label in the dual orientation has an actual forward
common-line cubic right factor in a degree-four tangent split. -/
theorem directReverseTangent_model {K H : Type u} [Field K] [CharZero K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H] {s h : ℕ}
    (hs : 3 ≤ s) (hc : 2*s-2 ≤ h) (hh : 1 ≤ h) (hn : finrank K H = 3+h) :
    ∃ M : SplitModel K H _ _
      (correlatedTemplateAt K 4 h .tangent true (.reverseMulti s))
      (correlatedTemplateAt K 4 (h-1) .cone true (.reverseMulti s))
      (s*(3*h+1)-loss s) true,
      ∀ m, 2*s+1+m = 3+h →
        OrbitRelated (cubicGroup (H := Fin m → K) (markedTangentPlanes K (by omega : 1 ≤ s)))
          M.right := by
  let F := forwardTuple K (by omega : 1 ≤ s)
  let m := h-(s*2-2)
  have he : s*2-2+m = h := by dsimp [m]; omega
  have hc' : s*2-2 ≤ h-1+1 := by omega
  let M := F.tangentSplit 1 m h hh he
  let e : (TangentSupport K s × (Fin m → K)) ≃ₗ[K] H :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_prod,tangentSupport_dim,finrank_coord,hn]; omega)
  let N := M.place e
  have hP : F.tangentTemplate (q := 4) (h := h) (by decide) (by omega) =
      correlatedTemplateAt K 4 h .tangent true (.reverseMulti s) := by
    simp [correlatedTemplateAt,forwardTemplateAt,hs,show s*2-2 ≤ h by omega,F]
  have hC : F.coneTemplate (q := 4) (h := h-1) (by decide) hc' =
      correlatedTemplateAt K 4 (h-1) .cone true (.reverseMulti s) := by
    simp [correlatedTemplateAt,forwardTemplateAt,hs,hc',F]
  refine ⟨⟨N.left,N.right,hP ▸ N.parentOrbit,N.right_dim,fun hkeep => hC ▸ N.childOrbit hkeep⟩,
    fun m' hm' => ?_⟩
  have hm : m' = m := by dsimp [m]; omega
  subst m'
  refine ⟨e,?_⟩
  change (cubicGroup (H := Fin m → K) (markedTangentPlanes K (by omega : 1 ≤ s))).map _ =
    (⨆ i, wedgePiece (((F.common 1).withComplement m).planes i) 2).map _
  congr 1
  apply iSup_congr
  intro i
  rw [RankedTuple.withComplement_planes]
  rfl

theorem sound_direct_cubic_model {K : Type u} [Field K] [CharZero K]
    {h a b : ℕ} {bs : List BlockMultiplicity} {e : ℤ} {tag : GroupTag} {dual : Bool}
    {step : InternalStep} {child : MixedState} {right : RightSystem}
    {ps : List (BlockMultiplicity × Projection)} {rank : ℕ}
    (hs : (⟨4,h,a,b,bs,tag,dual,e⟩ : MixedState).correlatedSupported = true)
    (hp : (⟨4,h,a,b,bs,tag,dual,e⟩ : MixedState).projections = some ps)
    (checked : step.checkCore ⟨4,h,a,b,bs,tag,dual,e⟩ = some (child,right))
    (M : (i : Fin ps.length) → SplitModel K (Coord K (3+h)) _ _
      (correlatedTemplateAt K 4 h tag dual (ps.get i).1.block)
      (correlatedTemplateAt K 4 (h-1) .cone dual (ps.get i).1.block)
      (ps.get i).2.right (ps.get i).2.continues)
    (budget : rank+step.insideCones = right.nominal)
    (witness : CubicOrbitRank (fun z : ProjectionSlots ps => (M z.1).right)
      (a-step.insideTangents) (b-step.insideCones) step.insideTangents rank)
    (left : CorrelatedAchieves K child) : CorrelatedAchieves K ⟨4,h,a,b,bs,tag,dual,e⟩ := by
  let H := Coord K (3+h)
  have hn : finrank K H = 3+h := finrank_coord K _
  obtain ⟨_,_,_,_,_,_,hh,_,_,_,_,_,_⟩ := step.core_facts checked
  have hh' : 3 ≤ h := hh
  obtain ⟨X,hX⟩ := plane_of_dimension (K := K) (H := H) 4 (by omega)
  obtain ⟨Y,hY⟩ := plane_of_dimension (K := K) (H := H) 3 (by omega)
  obtain ⟨Z,hZ⟩ := plane_of_dimension (K := K) (H := H) 2 (by omega)
  have wr := direct_cubic_right_orbit_family (a := a) (b := b) (α := step.insideTangents)
    (β := step.insideCones) (by omega) X Y Z hX hY hZ _ witness
  rw [hn,budget] at wr
  exact InternalStep.sound_correlated_core (k := 2) hn hs hp checked M X Y Z hX hY hZ wr left

def directTangentSpec (ps : List (BlockMultiplicity × Projection)) (n a c b : ℕ) :
    CubicSpecLiteral :=
  ⟨n,a,c,b,List.ofFn fun i : Fin ps.length =>
    let s := projectionSize i
    ⟨.tangentGroup,s*(3*n-8)-loss s,(ps.get i).1.count,2*s+1,[s,loss s,s*2-2,2]⟩⟩

private theorem directTangentSpec_nominal (ps : List (BlockMultiplicity × Projection))
    (n a c b : ℕ) :
    (directTangentSpec ps n a c b).nominal =
      (∑ z : ProjectionSlots ps, (projectionSize z.1*(3*n-8)-loss (projectionSize z.1))) +
        ordinaryCubicNominal n a c b := by
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,
    directTangentSpec,CubicSpecLiteral.nominal,List.map_ofFn,List.sum_ofFn,Function.comp_apply,
    ordinaryCubicNominal]
  ac_rfl

/-- Check the forward tangent groups of an actual dual, reverse-labelled split. -/
def directTangentPrefixCheck (prefixOK : CubicSpecLiteral → Bool) (s : MixedState) (step : InternalStep) (right : RightSystem)
    (plan : PlanLiteral) : Bool :=
  match s.projections with
  | none => false
  | some ps =>
    let n := 3+s.height
    let a := s.tangents-step.insideTangents
    let c := s.cones-step.insideCones
    let b := step.insideTangents
    let support := ∑ z : ProjectionSlots ps, (2*projectionSize z.1+1)
    let m := n-support
    let R := (directTangentSpec ps n a c 0).nominal
    prefixOK ⟨m,a,c,0,[]⟩ &&
      decide (s.degree = 4 ∧ s.tag = .tangent ∧ s.dual = true ∧
      plan.rule = .frozenPrefix ∧ plan.seed = none ∧
      plan.spec = directTangentSpec ps n a c b ∧ plan.H = m ∧ plan.t = a ∧ plan.used = R ∧
      (∀ i : Fin ps.length, (ps.get i).1.block = .four ∨
        ((ps.get i).1.block = .reverseMulti (projectionSize i) ∧
          3 ≤ projectionSize i ∧ 2*projectionSize i-2 ≤ s.height)) ∧
      support+10 ≤ n ∧
      (b = 0 ∨ R+(b-1)*4+(3*n-8)*3 < Nat.fast_choose n 3) ∧
      plan.spec.nominal+step.insideCones = right.nominal)

def directTangentMarkedCheck (s : MixedState) (step : InternalStep) (right : RightSystem)
    (plan : PlanLiteral) : Bool :=
  decide (plan.base = .absorb ∧ plan.child = none) &&
    directTangentPrefixCheck (fun z =>
      decide (10 ≤ z.n ∧ (z.a+z.c)*(3*z.n-8) ≤ Nat.fast_choose z.n 3)) s step right plan

set_option maxHeartbeats 800000 in
theorem direct_tangent_prefix_sound {K : Type u} [Field K] [CharZero K]
    {prefixOK : CubicSpecLiteral → Bool}
    (initial : ∀ z, prefixOK z = true → OrdinaryCubicIndependent K z.n z.a z.c 0) {s child : MixedState} {step : InternalStep}
    {right : RightSystem} {plan : PlanLiteral}
    (hs : s.correlatedSupported = true) (checked : step.checkCore s = some (child,right))
    (ok : directTangentPrefixCheck prefixOK s step right plan = true)
    (left : CorrelatedAchieves K child) : CorrelatedAchieves K s := by
  cases hp : s.projections with
  | none => simp [directTangentPrefixCheck,hp] at ok
  | some ps =>
    simp only [directTangentPrefixCheck,hp,Bool.and_eq_true,decide_eq_true_eq,← Nat.choose_eq_fast_choose] at ok
    obtain ⟨hinit,hq,ht,hd,_,_,hspec,_,_,_,labels,room,hcut,hbudget⟩ := ok
    obtain ⟨q,h,a,b,bs,t,d,e⟩ := s
    dsimp only at hq ht hd
    subst q t d
    let H := Coord K (3+h)
    have hn : finrank K H = 3+h := finrank_coord K _
    obtain ⟨_,_,_,_,_,_,hh,_,_,_,_,_,_⟩ := step.core_facts checked
    have hh' : 3 ≤ h := hh
    let size (i : Fin ps.length) := projectionSize i
    change (∑ z : ProjectionSlots ps, (2*size z.1+1))+10 ≤ 3+h at room
    have positive (i : Fin ps.length) : 1 ≤ size i := by
      rcases labels i with four | ⟨_,hv,_⟩
      · change 1 ≤ (ps.get i).1.block.shape.planes
        rw [four]
        decide
      · exact le_trans (by decide : 1 ≤ 3) hv
    have models (i : Fin ps.length) : ∃ M : SplitModel K H _ _
        (correlatedTemplateAt K 4 h .tangent true (ps.get i).1.block)
        (correlatedTemplateAt K 4 (h-1) .cone true (ps.get i).1.block)
        (ps.get i).2.right (ps.get i).2.continues,
        ∀ m, 2*size i+1+m = 3+h → OrbitRelated
          (cubicGroup (H := Fin m → K) (markedTangentPlanes K
            (positive i))) M.right := by
      have pr := MixedState.projections_mem hp (List.get_mem ps i)
      change localProjection 4 h .tangent true (ps.get i).1.block = some (ps.get i).2 at pr
      rcases labels i with four | ⟨hl,hv,hr⟩
      · have size_eq : size i = 2 := by
          change (ps.get i).1.block.shape.planes = 2
          rw [four]
          rfl
        have place (k : ℕ) (hk : k = 2) (pos : 1 ≤ k)
            (l : LocalBlock) (p : Projection) (hel : l = .four)
            (hep : localProjection 4 h .tangent true l = some p) :
            ∃ M : SplitModel K H _ _
              (correlatedTemplateAt K 4 h .tangent true l)
              (correlatedTemplateAt K 4 (h-1) .cone true l) p.right p.continues,
              ∀ m, 2*k+1+m = 3+h → OrbitRelated
                (cubicGroup (H := Fin m → K) (markedTangentPlanes K pos)) M.right := by
          subst k l
          have eq : localProjection 4 h .tangent true .four =
              some ⟨2*(4*h+1)-4,2*h,2*(3*h+1)-4,true⟩ := by
            simp [localProjection,LocalBlock.shape,LocalBlock.valid,tangentSize]
            omega
          rw [eq] at hep
          have hpEq := Option.some.inj hep
          subst p
          obtain ⟨t,ht⟩ : ∃ t, h = t+2 := ⟨h-2,by omega⟩
          subst h
          obtain ⟨M,hM⟩ := directFourTangent_model hn
          refine ⟨M,fun m hm => ?_⟩
          exact hM m (by omega)
        exact place _ size_eq (positive i) _ _ four pr
      ·
        have room' : 2*size i-2 ≤ h := hr
        have loss_le : loss (size i) ≤ size i*(3*h+1) := by
          unfold loss
          rw [Nat.mul_assoc,Nat.mul_left_comm 2]
          apply Nat.mul_le_mul_left
          omega
        have eq : localProjection 4 h .tangent true (.reverseMulti (size i)) =
            some ⟨size i*(4*h+1)-loss (size i),size i*h,size i*(3*h+1)-loss (size i),true⟩ := by
          simp [localProjection,LocalBlock.shape,LocalBlock.valid,tangentSize,loss]
          exact ⟨⟨by omega,by omega⟩,⟨by omega,loss_le⟩⟩
        have place (l : LocalBlock) (p : Projection) (hel : l = .reverseMulti (size i))
            (hep : localProjection 4 h .tangent true l = some p) :
            ∃ M : SplitModel K H _ _
              (correlatedTemplateAt K 4 h .tangent true l)
              (correlatedTemplateAt K 4 (h-1) .cone true l) p.right p.continues,
              ∀ m, 2*size i+1+m = 3+h → OrbitRelated
                (cubicGroup (H := Fin m → K) (markedTangentPlanes K
                  (positive i))) M.right := by
          subst l
          rw [eq] at hep
          have hpEq := Option.some.inj hep
          subst p
          exact directReverseTangent_model hv room' (by omega) hn
        exact place _ _ hl pr
    choose M hM using models
    rw [hspec,directTangentSpec_nominal] at hbudget
    rw [directTangentSpec_nominal] at hcut
    have fit : (∑ z : ProjectionSlots ps, (2*size z.1+1))+6 ≤ 3+h :=
      (Nat.add_le_add_left (by decide : 6 ≤ 10) _).trans room
    exact sound_direct_cubic_model hs hp checked M hbudget
      (tangent_frozen_family_with_prefix (fun z : ProjectionSlots ps => size z.1)
        (fun z => positive z.1) _ hn fit
        (fun z => hM z.1) (initial _ hinit) hcut) left

theorem direct_tangent_marked_sound {K : Type u} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) {s child : MixedState} {step : InternalStep}
    {right : RightSystem} {plan : PlanLiteral}
    (hs : s.correlatedSupported = true) (checked : step.checkCore s = some (child,right))
    (ok : directTangentMarkedCheck s step right plan = true)
    (left : CorrelatedAchieves K child) : CorrelatedAchieves K s := by
  apply direct_tangent_prefix_sound (K := K) _ hs checked (Bool.and_eq_true_iff.mp ok).2 left
  intro z hz
  simp only [decide_eq_true_eq,← Nat.choose_eq_fast_choose] at hz
  exact ordinary_cubic_prefix_of_computations hc hz.1 hz.2 (Or.inl rfl)

end
end BDD.GeneralDegree.CubicAlternative
