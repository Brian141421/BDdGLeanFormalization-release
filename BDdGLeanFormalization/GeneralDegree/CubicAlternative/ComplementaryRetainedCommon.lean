module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.RetainedTangentCommon
import Mathlib.Tactic

open Module exteriorPower ExteriorSquare

namespace BDD.GeneralDegree.CubicAlternative

open Multiway SmallBlocks PacketData ExteriorOrbit FixedRectangular UnitTransfer

@[expose] public section

universe u

def complementaryRetainedCommonCheck (state : MixedState) (step : InternalStep)
    (right : RightSystem) (p q base : PlanLiteral) (eligible : CubicSpecLiteral → Bool) : Bool :=
  match state.projections with
  | some [z,w] =>
    let s := z.1.block.shape.planes
    let t := w.1.block.shape.planes
    let m := state.degree+1
    let a := state.tangents-step.insideTangents
    let c := step.insideTangents
    let b := state.cones-step.insideCones
    let v := m-2*s
    let L := (reverseTangentSpec [w] m a (s+c) (b-p.x)).nominal+p.x
    let R := Nat.fast_choose m 2-Nat.fast_choose v 2+(3*(a+p.x+t)+c)
    eligible base.spec &&
      decide (4 ≤ state.degree ∧ state.height = 3 ∧ state.tag = .tangent ∧ state.dual = true ∧
        (z.1.block = .four ∧ s = 2 ∨ z.1.block = .multi s ∧ 3 ≤ s) ∧
        (w.1.block = .four ∧ t = 2 ∨ w.1.block = .multi t ∧ 3 ≤ t) ∧
        z.1.count = 1 ∧ w.1.count = 1 ∧ 2*s ≤ m ∧ 5 ≤ v-6 ∧ 2*t+2 ≤ v-6 ∧
        p.rule = .commonLine ∧ p.seed = none ∧ p.group = some 0 ∧ p.removed = s ∧
        p.allocation = [0,0,2*t,0] ∧ p.quotient = v ∧ 0 < p.x ∧ p.x ≤ b ∧
        p.spec = reverseTangentSpec [z,w] (m+1) a c b ∧
        q.spec = reverseTangentSpec [w] m a (s+c) (b-p.x) ∧
        p.leftRank = L ∧ p.rightRank = R ∧ L ≤ Nat.fast_choose m 3 ∧
        3*(a+p.x+t)+c ≤ Nat.fast_choose v 2 ∧ L+R = p.spec.nominal ∧
        p.spec.nominal+step.insideCones = right.nominal) &&
      retainedTangentChildCheck w m a (s+c) (b-p.x) q base false
  | _ => false

theorem complementary_retained_model {K : Type u} [Field K] [CharZero K]
    {k u : ℕ} (hk : 2 ≤ k) (pos : 1 ≤ u) (room : 2*u+1 ≤ k+4)
    (z : BlockMultiplicity × Projection)
    (label : z.1.block = .four ∧ u = 2 ∨ z.1.block = .multi u ∧ 3 ≤ u)
    (pr : localProjection (k+2) 3 .tangent true z.1.block = some z.2) :
    ∃ (M : SplitModel K (Coord K (k+4)) _ _
      (correlatedTemplateAt K (k+2) 3 .tangent true z.1.block)
      (correlatedTemplateAt K (k+2) 2 .cone true z.1.block) z.2.right z.2.continues)
      (W : Fin u → Submodule K (Coord K (k+4))),
      (∀ j, finrank K (W j) = k+1) ∧ M.right = (⨆ j, wedgePiece (W j) k) ∧
      ∀ m, 2*u+1+m = k+4 → OrbitRelated
        (cubicGroup (H := Fin m → K) (markedTangentPlanes K pos))
        (⨆ j, wedgePiece (W j).dualAnnihilator 2) := by
  rcases label with ⟨hl,eq⟩ | ⟨hl,hu⟩
  · exact complementary_four_model_of_projection (finrank_coord K _) hk _ _ hl pr u eq pos
  · let m := k+4-(2*u+1)
    have hm : u*2+m+1 = k+4 := by dsimp [m]; omega
    have ke : u*2-3+m = k := by omega
    have parts := reverseTangent_replay_model (K := K) (H := Coord K (k+4)) (a := m)
      hu ((finrank_coord K _).trans hm.symm)
    dsimp only at parts
    rw [ke] at parts
    obtain ⟨M,W,hw,he,hrel⟩ := parts
    have hLoss : loss u ≤ u*((k+1)*3+1) := by
      unfold loss
      rw [Nat.mul_assoc,Nat.mul_left_comm 2]
      apply Nat.mul_le_mul_left
      omega
    have hc : localProjection (k+2) 3 .tangent true (.multi u) =
        some ⟨u*((k+2)*3+1)-loss u,u*3,u*((k+1)*3+1)-loss u,true⟩ := by
      simp [localProjection,LocalBlock.shape,LocalBlock.valid,hu,tangentSize,loss]
      exact ⟨⟨by omega,by omega⟩,hLoss⟩
    rw [hl,hc] at pr
    rw [hl,← Option.some.inj pr]
    refine ⟨M,W,hw,he,fun m' hm' => ?_⟩
    obtain rfl : m' = m := by omega
    exact hrel

set_option maxHeartbeats 1300000 in
theorem complementary_retained_common_sound {K : Type u} [Field K] [CharZero K]
    {state child : MixedState} {step : InternalStep} {right : RightSystem} {p q base : PlanLiteral}
    {eligible : CubicSpecLiteral → Bool}
    (initial : ∀ spec, eligible spec = true → OrdinaryCubicIndependent K spec.n spec.a spec.c spec.b)
    (hs : state.correlatedSupported = true) (core : step.checkCore state = some (child,right))
    (ok : complementaryRetainedCommonCheck state step right p q base eligible = true)
    (left : CorrelatedAchieves K child) : CorrelatedAchieves K state := by
  cases hp : state.projections with
  | none => simp [complementaryRetainedCommonCheck,hp] at ok
  | some ps =>
    rcases ps with _ | ⟨z,rest⟩
    · simp [complementaryRetainedCommonCheck,hp] at ok
    rcases rest with _ | ⟨w,rest⟩
    · simp [complementaryRetainedCommonCheck,hp] at ok
    cases rest with
    | cons => simp [complementaryRetainedCommonCheck,hp] at ok
    | nil =>
      simp only [complementaryRetainedCommonCheck,hp,Bool.and_eq_true,decide_eq_true_eq,
        ← Nat.choose_eq_fast_choose] at ok
      obtain ⟨⟨eligible',degree,height,tag,dual,hz,hw,cz,cw,span,large,room,_,_,_,_,_,_,_,hx,
        parent,desc,_,_,cap,square,total,budget⟩,child_ok⟩ := ok
      obtain ⟨degree',h,a,b,bs,t,d,e⟩ := state
      dsimp only at degree height tag dual
      subst h t d
      obtain ⟨k,rfl⟩ : ∃ k, degree' = k+2 := ⟨degree'-2,by omega⟩
      let m := k+2+1
      let n := k+4
      let s₀ := z.1.block.shape.planes
      let t₀ := w.1.block.shape.planes
      let A := a-step.insideTangents
      let C := step.insideTangents
      let B := b-step.insideCones
      have hk : 2 ≤ k := by omega
      change z.1.block = .four ∧ s₀ = 2 ∨ z.1.block = .multi s₀ ∧ 3 ≤ s₀ at hz
      change w.1.block = .four ∧ t₀ = 2 ∨ w.1.block = .multi t₀ ∧ 3 ≤ t₀ at hw
      have hs₀ : 1 ≤ s₀ := by rcases hz with ⟨_,eq⟩ | ⟨_,ge⟩ <;> omega
      have ht₀ : 1 ≤ t₀ := by rcases hw with ⟨_,eq⟩ | ⟨_,ge⟩ <;> omega
      change 2*s₀ ≤ m at span
      change 2*t₀+2 ≤ m-2*s₀-6 at room
      have ready := retained_tangent_child_checked (K := K) w cw (m := m) (b := B-p.x) ht₀
        (by omega) child_ok desc (initial base.spec eligible')
      obtain ⟨Q,modelS,modelT,rank⟩ := one_retained_tangent_common hs₀ ht₀ span large room square cap ready
      rw [Nat.sub_add_cancel hx,total] at rank
      let H := Coord K n
      let E : ((Fin m → K) × K) ≃ₗ[K] Dual K H := LinearEquiv.ofFinrankEq _ _ (by
        rw [Module.finrank_prod,Module.finrank_self,finrank_coord,Subspace.dual_finrank_eq,finrank_coord])
      let slot := twoCommonSlots z w
      let size (i : Fin [z,w].length) := projectionSize i
      have either (i : Fin [z,w].length) : i = 0 ∨ i = 1 := by
        have e := i.isLt
        change i.val < 2 at e
        by_cases h0 : i.val = 0
        · exact Or.inl (Fin.ext h0)
        · exact Or.inr (Fin.ext (by change i.val = 1; omega))
      have positive (i : Fin [z,w].length) : 1 ≤ size i := by
        rcases either i with rfl | rfl
        · exact hs₀
        · exact ht₀
      have provision (i : Fin [z,w].length) :=
        complementary_retained_model (K := K) hk (positive i) (by
          rcases either i with rfl | rfl
          · change 2*s₀+1 ≤ k+4
            dsimp [m] at span
            omega
          · change 2*t₀+1 ≤ k+4
            dsimp [m] at room
            omega) ([z,w].get i) (by
          rcases either i with rfl | rfl
          · exact hz
          · exact hw) (MixedState.projections_mem hp (List.get_mem _ _))
      have mn : m+1 = n := rfl
      change p.spec = reverseTangentSpec [z,w] (m+1) A C B at parent
      rw [parent,mn,reverseTangentSpec_nominal] at budget rank
      apply sound_complementary_tangent_with hs hp core size positive budget provision _ left
      intro P pol
      have pulled := cubic_orbit_rank_pullback slot (twoCommonSlots_surjective z w cz cw) Q rank
      apply pulled.transport_retemplate E
      intro j
      obtain ⟨i,j⟩ := j
      rcases either i with rfl | rfl
      · exact (pol ⟨0,j⟩ (m-2*s₀) (by change 2*s₀+1+(m-2*s₀) = n; omega)).symm.trans modelS
      · exact (pol ⟨1,j⟩ (m+1-(2*t₀+1)) (by change 2*t₀+1+(m+1-(2*t₀+1)) = n; omega)).symm.trans modelT

def complementaryRetainedCommonOverride (plans : Array PlanLiteral) (eligible : ℕ → Bool) :
    OrdinaryArchive.ExtraOverride :=
  fun state step right link =>
    !link.paired && (plans[link.plan]?).any fun p =>
      p.child.any fun i => i < link.plan && (plans[i]?).any fun q =>
        q.child.any fun j => j < i && eligible j && (plans[j]?).any fun base =>
          complementaryRetainedCommonCheck state step right p q base (fun spec => decide (base.spec = spec))

theorem complementary_retained_common_override_sound {K : Type u} [Field K] [CharZero K]
    (plans : Array PlanLiteral) {eligible : ℕ → Bool}
    (ordinary : ∀ i, eligible i = true → OrdinaryCubicIndependent K plans[i]!.spec.n
      plans[i]!.spec.a plans[i]!.spec.c plans[i]!.spec.b)
    {state child : MixedState} {step : InternalStep} {right : RightSystem} {link : PlanLink}
    (hs : state.correlatedSupported = true) (core : step.checkCore state = some (child,right))
    (ok : complementaryRetainedCommonOverride plans eligible state step right link = true)
    (left : CorrelatedAchieves K child) : CorrelatedAchieves K state := by
  have check := (Bool.and_eq_true_iff.mp ok).2
  cases hp : plans[link.plan]? with
  | none => simp [hp] at check
  | some p =>
    cases hc : p.child with
    | none => simp [hp,hc] at check
    | some i =>
      cases hq : plans[i]? with
      | none => simp [hp,hc,hq] at check
      | some q =>
        cases hqc : q.child with
        | none => simp [hp,hc,hq,hqc] at check
        | some j =>
          cases hb : plans[j]? with
          | none => simp [hp,hc,hq,hqc,hb] at check
          | some base =>
            simp only [hp,hc,hq,hqc,hb,Option.any,Bool.and_eq_true] at check
            obtain ⟨_,⟨⟨_,elig⟩,valid⟩⟩ := check
            apply complementary_retained_common_sound (eligible := fun spec => decide (base.spec = spec))
              _ hs core valid left
            intro spec eq
            have baseRank := ordinary j elig
            rwa [show plans[j]! = base by simp [getElem!_def,hb],of_decide_eq_true eq] at baseRank

end
end BDD.GeneralDegree.CubicAlternative
