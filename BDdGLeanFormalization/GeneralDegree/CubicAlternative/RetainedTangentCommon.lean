module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.RetainedCommonLine
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.TangentFrozenFamily
import Mathlib.Tactic

open Module exteriorPower exteriorPower.Hyperplane ExteriorSquare

namespace BDD.GeneralDegree.CubicAlternative

open Multiway SmallBlocks ExteriorOrbit FixedRectangular UnitTransfer

@[expose] public section

universe u

private theorem tangent_seed_placement {K H : Type u} [Field K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H] {t n : ℕ}
    (ht : 1 ≤ t) (hn : finrank K H = 2*t+1+n)
    (f : TangentSupport K t →ₗ[K] H) (hf : Function.Injective f) :
    OrbitRelated (cubicGroup (H := Fin n → K) (markedTangentPlanes K ht))
      (retainedCubic (multiGraph K t).planes f) := by
  let V := TangentSupport K t × (Fin n → K)
  let d : V ≃ₗ[K] H := LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_prod,tangentSupport_dim,finrank_coord,hn])
  exact embedded_wedge_orbits d (LinearMap.inl K (TangentSupport K t) (Fin n → K)) f
    LinearMap.inl_injective hf (markedTangentPlanes K ht) 2

theorem coordinate_common_square_rank {K : Type u} [Field K] {s m : ℕ} (hm : 2*s ≤ m) :
    finrank K ↥(⨆ i, wedgePiece (coordinatePairPlanes K hm i) 1) =
      m.choose 2-(m-2*s).choose 2 := by
  obtain ⟨_,hspan⟩ := coordinatePairPlanes_dims K hm
  let U := ⨆ i, coordinatePairPlanes K hm i
  have eq : finrank K ((Fin m → K) ⧸ U) = m-2*s := by
    have d := U.finrank_quotient_add_finrank
    rw [finrank_coord] at d
    change finrank K U = 2*s at hspan
    omega
  have d := (exteriorPower.map 2 U.mkQ).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (exteriorPower.map_surjective U.mkQ_surjective),
    finrank_top,exteriorPower.finrank_eq,exteriorPower.finrank_eq,finrank_coord,eq,
    square_projection_ker] at d
  rw [iSup_square_wedge]
  change (m-2*s).choose 2 + finrank K ↥(wedgePiece U 1) = m.choose 2 at d
  exact Nat.eq_sub_of_add_eq ((Nat.add_comm _ _).trans d)

set_option maxHeartbeats 850000 in
/-- Retain a whole tangent group after removing a common line from a
different group. The mixed child uses the same retained tangent seed.
The quotient square proof packs the retained tangent planes as a block. -/
theorem one_retained_tangent_common {K : Type u} [Field K] [CharZero K]
    {s t m a c b x l : ℕ}
    (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hm : 2*s ≤ m) (large : 5 ≤ m-2*s-6) (room : 2*t+2 ≤ m-2*s-6)
    (square : 3*(a+x+t)+c ≤ (m-2*s).choose 2) (cap : l+x ≤ m.choose 3)
    (left : CubicMixedRank (cubicGroup (H := Fin (m-(2*t+1)) → K) (markedTangentPlanes K ht))
      a (s+c) b l) :
    ∃ (Q : Unit ⊕ Unit → Submodule K (⋀[K]^3 ((Fin m → K) × K))),
      OrbitRelated (cubicGroup (H := Fin (m-2*s) → K) (markedTangentPlanes K hs)) (Q (.inl ())) ∧
      OrbitRelated (cubicGroup (H := Fin (m+1-(2*t+1)) → K) (markedTangentPlanes K ht)) (Q (.inr ())) ∧
      CubicOrbitRank Q a c (b+x)
        (l+x+(m.choose 2-(m-2*s).choose 2+(3*(a+x+t)+c))) := by
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  let H := Fin m → K
  let X := coordinatePairPlanes K hm
  let U : Submodule K H := ⨆ i, X i
  let V := H ⧸ U
  have dH : finrank K H = m := finrank_coord K _
  have ⟨dimX,spanX⟩ := coordinatePairPlanes_dims K hm
  have dV : finrank K V = m-2*s := by
    have d := U.finrank_quotient_add_finrank
    rw [dH] at d
    change finrank K V + finrank K U = m at d
    change finrank K U = 2*s at spanX
    omega
  obtain ⟨f,hf⟩ := U.mkQ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 U.mkQ_surjective)
  have f_inj : Function.Injective f := (show Function.RightInverse f U.mkQ from
    fun x => LinearMap.congr_fun hf x).injective
  let B := (Ax t → K) × K
  let W := Fin (m-2*s-(2*t+1)) → K
  let d : (B × W) ≃ₗ[K] V := LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_prod,show finrank K B = 2*t+1 from tangentSupport_dim K t,finrank_coord,dV]
    omega)
  let g : B →ₗ[K] V := d.toLinearMap.comp (LinearMap.inl K B W)
  have gi : Function.Injective g := d.injective.comp LinearMap.inl_injective
  let e := f.comp g
  let Y := (multiGraph K t).planes
  let L : Submodule K (⋀[K]^3 H) := retainedCubic Y e
  let R : Submodule K (⋀[K]^2 H) := retainedSquare Y e
  let S : Submodule K (⋀[K]^2 V) := retainedSquare Y g
  let P : Unit ⊕ Unit → Submodule K (⋀[K]^3 (H × K)) :=
    Sum.elim (fun _ => transverseTangentGroup X) (fun _ => retainedCubic Y (retainInl e))
  have lift_left : CubicOrbitRank (fun _ : Unit => L) a (s+c) b l := by
    rw [cubicOrbitRank_unit_iff]
    have rel := tangent_seed_placement ht (n := m-(2*t+1)) (by rw [dH]; omega) e
      (f_inj.comp gi)
    obtain ⟨φ,hφ⟩ := rel
    have moved := left.map_equiv φ
    rwa [hφ] at moved
  have projected := retained_tangent_squares (K := K) (H := V) (a := a+x) (c := c) large
    (by rw [dV]; omega) room (by convert square using 2; omega) g gi
  have right := retained_common_right (J := Unit) (r := 3*(a+x+t)+c) X (fun _ => R) (fun _ => S) f hf
    (fun _ => ⟨LinearEquiv.refl K H,by
      change R.map (exteriorPower.map 2 LinearMap.id) = S.map (exteriorPower.map 2 f)
      rw [exteriorPower.map_id,Submodule.map_id]
      exact (retainedSquare_map Y g f).symm⟩)
    (by
      obtain ⟨T,C,σ,hC,rank⟩ := projected
      refine ⟨T,C,fun _ => σ,hC,?_⟩
      have eq : orbitSum (fun _ : Unit => S) (fun _ => σ) = moved S σ := iSup_unique _
      rwa [eq])
  rw [coordinate_common_square_rank hm] at right
  have out := retained_common_line_peel (by rw [dH]; omega) X dimX spanX.ge
    (fun _ : Unit => L) (fun _ : Unit => R) (by rwa [dH]) lift_left right
  have target : (Sum.elim (fun _ : Unit => transverseTangentGroup X)
      (fun _ : Unit => (L.prod R).map (join (H := H) 2))) = P := by
    funext j
    rcases j with j | j
    · rfl
    · exact retained_inside_product Y e
  rw [target] at out
  refine ⟨P, (transverse_common_orbit hs hm (by omega)).symm,?_,out⟩
  apply tangent_seed_placement ht _ _ (LinearMap.inl_injective.comp (f_inj.comp gi))
  rw [Module.finrank_prod,Module.finrank_self,dH]
  omega

open PacketData

def orientedTangentSpec (direct : Bool) :=
  if direct then directTangentSpec else reverseTangentSpec

def retainedTangentChildCheck (w : BlockMultiplicity × Projection)
    (m a c b : ℕ) (q base : PlanLiteral) (direct : Bool := true) : Bool :=
  let t := w.1.block.shape.planes
  let u := m-(2*t+1)
  let d := (orientedTangentSpec direct [w] m a c 0).nominal
  decide (base.spec = ⟨u,a,c,0,[]⟩ ∧ q.rule = .frozenPrefix ∧ q.seed = none ∧
    q.H = u ∧ q.t = a ∧ q.used = d ∧
    (b = 0 ∨ d+(b-1)*4+(3*m-8)*3 < Nat.fast_choose m 3)) ||
  singleCommonPlanCheck q base t (m-1) a c b direct

def retainedTangentCommonCheck (state : MixedState) (step : InternalStep) (right : RightSystem)
    (p q base : PlanLiteral) (eligible : CubicSpecLiteral → Bool) : Bool :=
  match state.projections with
  | some [z,w] =>
    let s := z.1.block.shape.planes
    let t := w.1.block.shape.planes
    let m := state.height+2
    let a := state.tangents-step.insideTangents
    let c := state.cones-step.insideCones
    let b := step.insideTangents
    let v := m-2*s
    let L := (directTangentSpec [w] m a (s+c) (b-p.x)).nominal+p.x
    let R := Nat.fast_choose m 2-Nat.fast_choose v 2+(3*(a+p.x+t)+c)
    eligible base.spec &&
      decide (state.degree = 4 ∧ state.tag = .tangent ∧ state.dual = true ∧
        (z.1.block = .four ∧ s = 2 ∨ z.1.block = .reverseMulti s ∧ 3 ≤ s) ∧
        (w.1.block = .four ∧ t = 2 ∨ w.1.block = .reverseMulti t ∧ 3 ≤ t) ∧
        z.1.count = 1 ∧ w.1.count = 1 ∧ 2*s ≤ m ∧ 5 ≤ v-6 ∧ 2*t+2 ≤ v-6 ∧
        p.rule = .commonLine ∧ p.seed = none ∧ p.group = some 0 ∧ p.removed = s ∧
        p.allocation = [0,0,2*t,0] ∧ p.quotient = v ∧ 0 < p.x ∧ p.x ≤ b ∧
        p.spec = directTangentSpec [z,w] (m+1) a c b ∧
        q.spec = directTangentSpec [w] m a (s+c) (b-p.x) ∧
        p.leftRank = L ∧ p.rightRank = R ∧ L ≤ Nat.fast_choose m 3 ∧
        3*(a+p.x+t)+c ≤ Nat.fast_choose v 2 ∧ L+R = p.spec.nominal ∧
        p.spec.nominal+step.insideCones = right.nominal) &&
      retainedTangentChildCheck w m a (s+c) (b-p.x) q base
  | _ => false

theorem retained_tangent_single_nominal (direct : Bool) (w : BlockMultiplicity × Projection)
    (copies : w.1.count = 1) (m a c b : ℕ) :
    (orientedTangentSpec direct [w] m a c b).nominal =
      (w.1.block.shape.planes*(3*m-8)-loss w.1.block.shape.planes)+ordinaryCubicNominal m a c b := by
  cases direct <;> simp [orientedTangentSpec,directTangentSpec,reverseTangentSpec,
    CubicSpecLiteral.nominal,List.ofFn_succ,projectionSize,copies,ordinaryCubicNominal] <;> ac_rfl

set_option maxHeartbeats 850000 in
private theorem retained_tangent_child {K : Type u} [Field K] [CharZero K]
    {t m a c b : ℕ} (ht : 1 ≤ t) (room : 2*t+1+6 ≤ m)
    (initial : OrdinaryCubicIndependent K (m-(2*t+1)) a c 0)
    (cut : b = 0 ∨ (t*(3*m-8)-loss t)+ordinaryCubicNominal m a c 0+
      (b-1)*4+(3*m-8)*3 < m.choose 3) :
    CubicMixedRank (cubicGroup (H := Fin (m-(2*t+1)) → K) (markedTangentPlanes K ht))
      a c b ((t*(3*m-8)-loss t)+ordinaryCubicNominal m a c b) := by
  let V := TangentSupport K t × (Fin (m-(2*t+1)) → K)
  let Q : Submodule K (⋀[K]^3 V) := cubicGroup (markedTangentPlanes K ht)
  have dn : finrank K V = m := by
    change finrank K (TangentSupport K t × (Fin (m-(2*t+1)) → K)) = _
    rw [Module.finrank_prod,tangentSupport_dim,finrank_coord]
    omega
  have models (_ : Unit) (r : ℕ) (e : 2*t+1+r = m) : OrbitRelated
      (cubicGroup (H := Fin r → K) (markedTangentPlanes K ht)) Q := by
    obtain rfl : r = m-(2*t+1) := by omega
    exact ⟨LinearEquiv.refl K V,by
      change Q.map (exteriorPower.map 3 LinearMap.id) = Q
      rw [exteriorPower.map_id,Submodule.map_id]⟩
  have out := tangent_frozen_family_with_prefix (J := Unit) (fun _ => t) (fun _ => ht)
    (fun _ => Q) dn (by simpa using room) models (by simpa using initial) (by simpa using cut)
  exact (cubicOrbitRank_unit_iff Q).mp (by simpa using out)

theorem retained_tangent_child_checked {K : Type u} [Field K] [CharZero K]
    (w : BlockMultiplicity × Projection) (copies : w.1.count = 1) {m a c b : ℕ}
    (ht : 1 ≤ w.1.block.shape.planes) (room : 2*w.1.block.shape.planes+1+6 ≤ m)
    {q base : PlanLiteral} {direct : Bool} (checked : retainedTangentChildCheck w m a c b q base direct = true)
    (desc : q.spec = orientedTangentSpec direct [w] m a c b)
    (init : OrdinaryCubicIndependent K base.spec.n base.spec.a base.spec.c base.spec.b) :
    CubicMixedRank (cubicGroup (H := Fin (m-(2*w.1.block.shape.planes+1)) → K)
      (markedTangentPlanes K ht)) a c b (orientedTangentSpec direct [w] m a c b).nominal := by
  let t := w.1.block.shape.planes
  simp only [retainedTangentChildCheck,Bool.or_eq_true_iff,decide_eq_true_eq,
    ← Nat.choose_eq_fast_choose] at checked
  rcases checked with frozen | common
  · obtain ⟨eq,_,_,_,_,_,cut⟩ := frozen
    rw [eq] at init
    rw [retained_tangent_single_nominal direct w copies] at cut ⊢
    exact retained_tangent_child ht room init cut
  · let Q := cubicGroup (H := Fin (m-(2*t+1)) → K) (markedTangentPlanes K ht)
    have model (d : ℕ) (hd : 2*t+1+d = (m-1)+1) : OrbitRelated
        (cubicGroup (H := Fin d → K) (markedTangentPlanes K ht)) Q := by
      obtain rfl : d = m-(2*t+1) := by omega
      refine ⟨LinearEquiv.refl K _,?_⟩
      change Q.map (exteriorPower.map 3 LinearMap.id) = Q
      rw [exteriorPower.map_id,Submodule.map_id]
    have rank := single_common_plan_sound ht common init Q model
    rw [desc] at rank
    exact rank

private theorem retained_tangent_direct_model {K : Type u} [Field K] [CharZero K]
    {h n v : ℕ} (hn : n = 3+h) (hm : 3 ≤ v) (room : 2*v-2 ≤ h) (hh : 1 ≤ h)
    (z : BlockMultiplicity × Projection) (label : z.1.block = .reverseMulti v)
    (pr : localProjection 4 h .tangent true z.1.block = some z.2) :
    ∃ M : SplitModel K (Coord K n) _ _
      (correlatedTemplateAt K 4 h .tangent true z.1.block)
      (correlatedTemplateAt K 4 (h-1) .cone true z.1.block) z.2.right z.2.continues,
      ∀ m, 2*v+1+m = n → OrbitRelated
        (cubicGroup (H := Fin m → K) (markedTangentPlanes K (by omega : 1 ≤ v))) M.right := by
  have hd : finrank K (Coord K n) = 3+h := (finrank_coord K _).trans hn
  obtain ⟨M,related⟩ := directReverseTangent_model (K := K) hm room hh hd
  rw [label] at pr ⊢
  have loss_le : loss v ≤ v*(3*h+1) := by
    unfold loss
    rw [Nat.mul_assoc,Nat.mul_left_comm 2]
    apply Nat.mul_le_mul_left
    omega
  have eq : localProjection 4 h .tangent true (.reverseMulti v) =
      some ⟨v*(4*h+1)-loss v,v*h,v*(3*h+1)-loss v,true⟩ := by
    simp [localProjection,LocalBlock.shape,LocalBlock.valid,hm,tangentSize,loss]
    exact ⟨by omega,⟨by omega,loss_le⟩⟩
  rw [eq] at pr
  rw [← Option.some.inj pr]
  exact ⟨M,fun m em => related m (em.trans hn)⟩

private theorem retained_tangent_four_model {K : Type u} [Field K] [CharZero K]
    {h n : ℕ} (hn : n = 3+h) (room : 2 ≤ h)
    (z : BlockMultiplicity × Projection) (label : z.1.block = .four)
    (pr : localProjection 4 h .tangent true z.1.block = some z.2) :
    ∃ M : SplitModel K (Coord K n) _ _
      (correlatedTemplateAt K 4 h .tangent true z.1.block)
      (correlatedTemplateAt K 4 (h-1) .cone true z.1.block) z.2.right z.2.continues,
      ∀ m, 5+m = n → OrbitRelated
        (cubicGroup (H := Fin m → K) (markedTangentPlanes K (s := 2) (by decide))) M.right := by
  obtain ⟨j,rfl⟩ : ∃ j, h = j+2 := ⟨h-2, by omega⟩
  have hd : finrank K (Coord K n) = 3+(j+2) := (finrank_coord K _).trans hn
  obtain ⟨M,related⟩ := directFourTangent_model (K := K) hd
  rw [label] at pr ⊢
  have hpr : z.2 = ⟨2*(4*(j+2)+1)-4,2*(j+2),2*(3*(j+2)+1)-4,true⟩ := by
    symm
    simpa [localProjection,LocalBlock.shape,LocalBlock.valid,tangentSize,show 4 ≤ 2*(3*(j+2)+1) by omega] using pr
  rw [hpr]
  exact ⟨M,fun m em => related m (em.trans hn)⟩

private theorem retained_tangent_model {K : Type u} [Field K] [CharZero K]
    {h n v : ℕ} (hn : n = 3+h) (hv : 1 ≤ v) (room : 2*v-2 ≤ h)
    (z : BlockMultiplicity × Projection)
    (label : z.1.block = .four ∧ v = 2 ∨ z.1.block = .reverseMulti v ∧ 3 ≤ v)
    (pr : localProjection 4 h .tangent true z.1.block = some z.2) :
    ∃ M : SplitModel K (Coord K n) _ _
      (correlatedTemplateAt K 4 h .tangent true z.1.block)
      (correlatedTemplateAt K 4 (h-1) .cone true z.1.block) z.2.right z.2.continues,
      ∀ m, 2*v+1+m = n → OrbitRelated
        (cubicGroup (H := Fin m → K) (markedTangentPlanes K hv)) M.right := by
  rcases label with ⟨lh,rfl⟩ | ⟨lh,lv⟩
  · exact retained_tangent_four_model hn (by omega) z lh pr
  · exact retained_tangent_direct_model hn lv room (by omega) z lh pr

def twoCommonSlots (z w : BlockMultiplicity × Projection) :
    ProjectionSlots [z,w] → Unit ⊕ Unit :=
  fun i => if i.1.val = 0 then .inl () else .inr ()

theorem twoCommonSlots_surjective (z w : BlockMultiplicity × Projection)
    (hz : z.1.count = 1) (hw : w.1.count = 1) : Function.Surjective (twoCommonSlots z w) := by
  intro i
  rcases i with ⟨⟩ | ⟨⟩
  · exact ⟨⟨0,⟨0,by change 0 < z.1.count; omega⟩⟩,rfl⟩
  · exact ⟨⟨1,⟨0,by change 0 < w.1.count; omega⟩⟩,rfl⟩

theorem cubic_orbit_rank_pullback {K H : Type u} [Field K] [AddCommGroup H] [Module K H]
    {I J : Type*} (e : I → J) (he : Function.Surjective e)
    (Q : J → Submodule K (⋀[K]^3 H)) {a c b r : ℕ} (w : CubicOrbitRank Q a c b r) :
    CubicOrbitRank (Q ∘ e) a c b r := by
  obtain ⟨g,hg⟩ := w
  refine ⟨g ∘ e,?_⟩
  have eq : orbitSum (Q ∘ e) (g ∘ e) = orbitSum Q g := he.iSup_comp (fun j => moved (Q j) (g j))
  rwa [eq]

set_option maxHeartbeats 1300000 in
theorem retained_tangent_common_sound {K : Type u} [Field K] [CharZero K]
    {state child : MixedState} {step : InternalStep} {right : RightSystem} {p q base : PlanLiteral}
    {eligible : CubicSpecLiteral → Bool}
    (initial : ∀ spec, eligible spec = true → OrdinaryCubicIndependent K spec.n spec.a spec.c spec.b)
    (hs : state.correlatedSupported = true) (core : step.checkCore state = some (child,right))
    (ok : retainedTangentCommonCheck state step right p q base eligible = true)
    (left : CorrelatedAchieves K child) : CorrelatedAchieves K state := by
  cases hp : state.projections with
  | none => simp [retainedTangentCommonCheck,hp] at ok
  | some ps =>
    rcases ps with _ | ⟨z,rest⟩
    · simp [retainedTangentCommonCheck,hp] at ok
    rcases rest with _ | ⟨w,rest⟩
    · simp [retainedTangentCommonCheck,hp] at ok
    cases rest with
    | cons => simp [retainedTangentCommonCheck,hp] at ok
    | nil =>
      simp only [retainedTangentCommonCheck,hp,Bool.and_eq_true,decide_eq_true_eq,
        ← Nat.choose_eq_fast_choose] at ok
      obtain ⟨⟨prefix_ok,degree,tag,dual,hz,hw,cz,cw,span,large,room,_,_,_,_,_,_,_,hx,
        _,desc,_,_,cap,square,total,budget⟩,child_ok⟩ := ok
      obtain ⟨degree',h,a,b,bs,t,d,e⟩ := state
      dsimp only at degree tag dual
      subst degree' t d
      let m := h+2
      let n := 3+h
      let s₀ := z.1.block.shape.planes
      let t₀ := w.1.block.shape.planes
      let A := a-step.insideTangents
      let C := b-step.insideCones
      let B := step.insideTangents
      have hs₀ : 1 ≤ s₀ := by
        change z.1.block = .four ∧ s₀ = 2 ∨ z.1.block = .reverseMulti s₀ ∧ 3 ≤ s₀ at hz
        rcases hz with ⟨_,eq⟩ | ⟨_,ge⟩ <;> omega
      have ht₀ : 1 ≤ t₀ := by
        change w.1.block = .four ∧ t₀ = 2 ∨ w.1.block = .reverseMulti t₀ ∧ 3 ≤ t₀ at hw
        rcases hw with ⟨_,eq⟩ | ⟨_,ge⟩ <;> omega
      change 2*s₀ ≤ m at span
      change 2*t₀+2 ≤ m-2*s₀-6 at room
      have ready := retained_tangent_child_checked (K := K) w cw (m := m) (b := B-p.x) ht₀
        (by omega) child_ok desc (initial base.spec prefix_ok)
      obtain ⟨Q,modelS,modelT,rank⟩ := one_retained_tangent_common hs₀ ht₀ span large room square cap ready
      rw [Nat.sub_add_cancel hx,total] at rank
      let H := Coord K n
      let E : ((Fin m → K) × K) ≃ₗ[K] H := LinearEquiv.ofFinrankEq _ _ (by
        rw [Module.finrank_prod,Module.finrank_self,finrank_coord,finrank_coord]
        dsimp [m,n]
        omega)
      obtain ⟨M,MS⟩ := retained_tangent_model (K := K) (n := n) rfl hs₀ (by
        dsimp [m] at span
        omega) z hz (MixedState.projections_mem hp (by simp))
      obtain ⟨N,MT⟩ := retained_tangent_model (K := K) (n := n) rfl ht₀ (by
        dsimp [m] at room
        omega) w hw (MixedState.projections_mem hp (by simp))
      let slot := twoCommonSlots z w
      have adopt (i : Fin [z,w].length) : ∃ U : SplitModel K H _ _
          (correlatedTemplateAt K 4 h .tangent true ([z,w].get i).1.block)
          (correlatedTemplateAt K 4 (h-1) .cone true ([z,w].get i).1.block)
          ([z,w].get i).2.right ([z,w].get i).2.continues,
          ∀ j : Fin ([z,w].get i).1.count, OrbitRelated U.right (Q (slot ⟨i,j⟩)) := by
        have either : i = 0 ∨ i = 1 := by
          have e := i.isLt
          change i.val < 2 at e
          by_cases h0 : i.val = 0
          · exact Or.inl (Fin.ext h0)
          · exact Or.inr (Fin.ext (by change i.val = 1; omega))
        rcases either with rfl | rfl
        · exact ⟨M,fun j => (MS (m-2*s₀) (by dsimp [m,n] at *; omega)).symm.trans modelS⟩
        · exact ⟨N,fun j => (MT (m+1-(2*t₀+1)) (by dsimp [m,n] at *; omega)).symm.trans modelT⟩
      choose U hU using adopt
      have pulled := cubic_orbit_rank_pullback slot (twoCommonSlots_surjective z w cz cw) Q rank
      have out := pulled.transport_retemplate E (fun j : ProjectionSlots [z,w] => hU j.1 j.2)
      exact sound_direct_cubic_model hs hp core U budget out left

def retainedTangentCommonOverride (plans : Array PlanLiteral) (eligible : ℕ → Bool) :
    OrdinaryArchive.ExtraOverride :=
  fun state step right link =>
    !link.paired && (plans[link.plan]?).any fun p =>
      p.child.any fun i => i < link.plan && (plans[i]?).any fun q =>
        q.child.any fun j => j < i && eligible j && (plans[j]?).any fun base =>
          retainedTangentCommonCheck state step right p q base (fun spec => decide (base.spec = spec))

theorem retained_tangent_common_override_sound {K : Type u} [Field K] [CharZero K]
    (plans : Array PlanLiteral) {eligible : ℕ → Bool}
    (ordinary : ∀ i, eligible i = true → OrdinaryCubicIndependent K plans[i]!.spec.n
      plans[i]!.spec.a plans[i]!.spec.c plans[i]!.spec.b)
    {state child : MixedState} {step : InternalStep} {right : RightSystem} {link : PlanLink}
    (hs : state.correlatedSupported = true) (core : step.checkCore state = some (child,right))
    (ok : retainedTangentCommonOverride plans eligible state step right link = true)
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
            apply retained_tangent_common_sound (eligible := fun spec => decide (base.spec = spec))
              _ hs core valid left
            intro spec eq
            have baseRank := ordinary j elig
            rwa [show plans[j]! = base by simp [getElem!_def,hb],of_decide_eq_true eq] at baseRank

end
end BDD.GeneralDegree.CubicAlternative
