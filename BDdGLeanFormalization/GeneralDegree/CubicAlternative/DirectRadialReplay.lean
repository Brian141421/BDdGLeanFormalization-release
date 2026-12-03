module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.DirectTangentReplay
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.RadialSeedPrefix
import Mathlib.Tactic

open Module exteriorPower ExteriorSquare

namespace BDD.GeneralDegree.CubicAlternative

open Multiway SmallBlocks UnitTransfer FixedRectangular PacketData

@[expose] public section

universe u

/-- An ordinary reverse-labelled cone split gives the actual independent
pair cones in its cubic factor. -/
theorem directReverseRadial_model {K H : Type u} [Field K] [CharZero K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H] {s h : ℕ}
    (hs : 3 ≤ s) (hc : 2*s-2 ≤ h+1) (hn : finrank K H = 3+h) :
    ∃ M : SplitModel K H _ _
      (correlatedTemplateAt K 4 h .cone true (.reverseMulti s))
      (correlatedTemplateAt K 4 (h-1) .cone true (.reverseMulti s))
      (s*(h+1)) false,
      ∀ m, 2*s+m = 3+h →
        OrbitRelated (forwardRadialGroup K (by omega : 1 ≤ s) m) M.right := by
  let F := forwardTuple K (by omega : 1 ≤ s)
  let m := h+1-(s*2-2)
  have he : s*2-2+m = h+1 := by dsimp [m]; omega
  let M := F.coneSplit (W := Coord K (4+(h-1))) 0 m h he
  let e : ((Ax s → K) × (Fin m → K)) ≃ₗ[K] H :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_prod,finrank_coord,finrank_coord,hn]; omega)
  let N := M.place e
  have hP : F.coneTemplate (q := 4) (h := h) (by decide) (by omega) =
      correlatedTemplateAt K 4 h .cone true (.reverseMulti s) := by
    simp [correlatedTemplateAt,forwardTemplateAt,hs,show s*2-2 ≤ h+1 by omega,F]
  refine ⟨⟨N.left,N.right,hP ▸ N.parentOrbit,N.right_dim,by simp⟩,fun m' hm' => ?_⟩
  have hm : m' = m := by dsimp [m]; omega
  subst m'
  refine ⟨e,?_⟩
  change (forwardRadialGroup K (by omega : 1 ≤ s) m).map _ =
    (⨆ i, wedgePiece (((F.common 0).withComplement m).planes i) 2).map _
  congr 1

/-- Put an ordered pair family in a cubic ambient space. Its support is
exactly its pair axes, and it fits into designated tangent proxies. -/
theorem radial_supported_proxy {K H : Type u} [Field K] [AddCommGroup H] [Module K H]
    [FiniteDimensional K H] {s m : ℕ} (hs : 1 ≤ s) (hm : s ≤ m)
    (e : ((Ax s → K) × (Fin m → K)) ≃ₗ[K] H) :
    let Q := (forwardRadialGroup K hs m).map (exteriorPower.map 3 e.toLinearMap)
    ∃ L : Submodule K H, finrank K Q = s*(2*s-2+m) ∧ finrank K L = 2*s ∧
      (∀ g : H ≃ₗ[K] H, (∀ x ∈ L, g x = x) → Q.map (exteriorPower.map 3 g.toLinearMap) ≤ Q) ∧
      ∀ w : Fin s → Fin 3 → H,
        LinearIndependent K (fun z : Σ _ : Fin s, Fin 3 => w z.1 z.2) →
        ∃ g : H ≃ₗ[K] H, Q.map (exteriorPower.map 3 g.toLinearMap) ≤
          ⨆ i, wedgePiece (Submodule.span K (Set.range (w i))) 2 := by
  let B := Ax s → K
  let W := Fin m → K
  let f := LinearMap.inl K B W
  let P := forwardRadialGroup K hs m
  let L := LinearMap.range (e.toLinearMap.comp f)
  refine ⟨L,?_,?_,?_,?_⟩
  · rw [show exteriorPower.map 3 e.toLinearMap = (extEquiv 3 e).toLinearMap from rfl,
      (extEquiv 3 e).finrank_map_eq]
    have hr := ((forwardTuple K hs).withComplement m).cone
    change finrank K P = s*(s*2-2+m) at hr
    simpa only [Nat.mul_comm s 2] using hr
  · have hinj : Function.Injective (e.toLinearMap.comp f) :=
      e.injective.comp LinearMap.inl_injective
    change finrank K (e.toLinearMap.comp f).range = _
    rw [LinearMap.finrank_range_of_inj hinj,finrank_coord]
    omega
  · intro g hg
    let u := (e.trans g).trans e.symm
    have hu (x : B) : u (x,0) = (x,0) := by
      have hx : e (x,0) ∈ L := ⟨x,rfl⟩
      change e.symm (g (e (x,0))) = (x,0)
      rw [hg _ hx,e.symm_apply_apply]
    have stable : InvariantSubmodule.Stable (pointwiseAction K B W 3) P := by
      simp only [P,forwardRadialGroup,RankedTuple.withComplement_planes]
      exact stable_group_cubic _
    have hP := (Submodule.map_le_iff_le_comap).mpr
      ((stable_pointwiseAction_iff P).mp stable u hu)
    have he : e.toLinearMap.comp u.toLinearMap = g.toLinearMap.comp e.toLinearMap :=
      LinearMap.ext fun _ => e.apply_symm_apply _
    have hmap := Submodule.map_mono (f := exteriorPower.map 3 e.toLinearMap) hP
    rwa [← Submodule.map_comp,← exteriorPower.map_comp,he,exteriorPower.map_comp,Submodule.map_comp] at hmap
  · intro w hw
    obtain ⟨g,hg⟩ := forward_enhanced_in_proxy_tangents hs hm e w hw
    refine ⟨e.symm.trans g, ?_⟩
    rw [← Submodule.map_comp,← exteriorPower.map_comp]
    have eq : (e.symm.trans g).toLinearMap.comp e.toLinearMap = g.toLinearMap :=
      LinearMap.ext fun _ => congrArg g (e.symm_apply_apply _)
    rw [eq]
    exact (Submodule.map_mono (f := exteriorPower.map 3 g.toLinearMap) le_sup_left).trans hg

/-- Multiple ordinary radial groups share the proxy prefix, with one orbit
variable per group and a common cofactor continuation. -/
theorem radial_frozen_family_with_prefix {K H : Type u} [Field K] [CharZero K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H] {J : Type*} [Fintype J]
    (size : J → ℕ) (valid : ∀ j, 1 ≤ size j)
    (R : J → Submodule K (⋀[K]^3 H)) {n a c b : ℕ} (hn : finrank K H = n)
    (large : 6 ≤ n) (each : ∀ j, 3*size j ≤ n) (room : (∑ j, 2*size j)+4 ≤ n)
    (models : ∀ j m, 2*size j+m = n → OrbitRelated (forwardRadialGroup K (valid j) m) (R j))
    (initial : OrdinaryCubicIndependent K n (a+(∑ j, size j)) c 0)
    (cut : b = 0 ∨ (∑ j, size j*(n-2))+ordinaryCubicNominal n a c 0+(b-1)*4+
      (3*n-8)*3 < n.choose 3) :
    CubicOrbitRank R a c b ((∑ j, size j*(n-2))+ordinaryCubicNominal n a c b) := by
  classical
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  let V := Fin n → K
  have hV : finrank K V = n := finrank_coord K _
  let m (j : J) := n-2*size j
  have dims (j : J) : 2*size j+m j = n := by have := each j; dsimp [m]; omega
  let e (j : J) : ((Ax (size j) → K) × (Fin (m j) → K)) ≃ₗ[K] V :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_prod,finrank_coord,finrank_coord,hV]; have := dims j; omega)
  let Q (j : J) := (forwardRadialGroup K (valid j) (m j)).map (exteriorPower.map 3 (e j).toLinearMap)
  choose L hQ hdim hStable hPlace using fun j =>
    radial_supported_proxy (valid j) (show size j ≤ m j by have := each j; dsimp [m]; omega) (e j)
  have hQdim (j : J) : finrank K (Q j) = size j*(n-2) := by
    have eq : 2*size j-2+m j = n-2 := by have := dims j; have := valid j; omega
    simpa only [Q,eq] using hQ j
  let pick : (Σ j, Fin (size j)) ↪ Fin (∑ j, size j) :=
    ((Fintype.equivFin _).trans (finCongr (by simp [Fintype.card_sigma]))).toEmbedding
  have hpre : CubicOrbitRank Q a c 0
      ((∑ j, finrank K (Q j)) + ordinaryCubicNominal (finrank K V) a c 0) :=
    cubic_prefix_replacing_proxy_family (by omega) size pick (fun j => by rw [hV]; exact each j) Q
      (by rw [hV]; exact initial) hPlace
  have he := cubic_extend_supported_family Q L hStable (by omega)
    (by simpa only [hdim,hV] using room) hpre
    (by simpa only [hQdim,hV] using cut)
  have out := he.transport_retemplate (LinearEquiv.ofFinrankEq V H (hV.trans hn.symm))
    (fun j => (models j _ (dims j)).symm.trans (show OrbitRelated _ (Q j) from ⟨e j,rfl⟩))
  simpa only [hQdim,hV] using out

theorem radial_frozen_family_sound {K H : Type u} [Field K] [CharZero K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H] {J : Type*} [Fintype J]
    (hc : BDD.Computations.ComputeOK) (size : J → ℕ) (valid : ∀ j, 1 ≤ size j)
    (R : J → Submodule K (⋀[K]^3 H)) {n a c b : ℕ} (hn : finrank K H = n)
    (large : 10 ≤ n) (each : ∀ j, 3*size j ≤ n) (room : (∑ j, 2*size j)+4 ≤ n)
    (models : ∀ j m, 2*size j+m = n → OrbitRelated (forwardRadialGroup K (valid j) m) (R j))
    (initial : (a+(∑ j, size j)+c)*(3*n-8) ≤ n.choose 3)
    (cut : b = 0 ∨ (∑ j, size j*(n-2))+ordinaryCubicNominal n a c 0+(b-1)*4+
      (3*n-8)*3 < n.choose 3) :
    CubicOrbitRank R a c b ((∑ j, size j*(n-2))+ordinaryCubicNominal n a c b) := by
  apply radial_frozen_family_with_prefix size valid R hn (by omega) each room models _ cut
  exact ordinary_cubic_prefix_of_computations hc large initial (Or.inl rfl)


def directRadialSpec (ps : List (BlockMultiplicity × Projection)) (n a c b : ℕ) :
    CubicSpecLiteral :=
  ⟨n,a,c,b,List.ofFn fun i : Fin ps.length =>
    let s := projectionSize i
    ⟨.radials,s*(n-2),(ps.get i).1.count,s,[s,loss s,s*2-2,2]⟩⟩

private theorem directRadialSpec_nominal (ps : List (BlockMultiplicity × Projection))
    (n a c b : ℕ) :
    (directRadialSpec ps n a c b).nominal =
      (∑ z : ProjectionSlots ps, (projectionSize z.1*(n-2))) +
        ordinaryCubicNominal n a c b := by
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,
    directRadialSpec,CubicSpecLiteral.nominal,List.map_ofFn,List.sum_ofFn,Function.comp_apply,
    ordinaryCubicNominal]
  ac_rfl

/-- Check the ordinary radial groups of an actual dual, reverse-labelled cone split. -/
def directRadialPrefixCheck (prefixOK : CubicSpecLiteral → Bool) (s : MixedState) (step : InternalStep) (right : RightSystem)
    (plan : PlanLiteral) : Bool :=
  match s.projections with
  | none => false
  | some ps =>
    let n := 3+s.height
    let a := s.tangents-step.insideTangents
    let c := s.cones-step.insideCones
    let b := step.insideTangents
    let support := ∑ z : ProjectionSlots ps, 2*projectionSize z.1
    let total := ∑ z : ProjectionSlots ps, projectionSize z.1
    let R := (directRadialSpec ps n a c 0).nominal
    prefixOK ⟨n,a+total,c,0,[]⟩ &&
      decide (s.degree = 4 ∧ s.tag = .cone ∧ s.dual = true ∧
      plan.rule = .frozenPrefix ∧ plan.seed = none ∧
      plan.spec = directRadialSpec ps n a c b ∧ plan.H = n ∧ plan.t = a+total ∧ plan.used = R ∧
      (∀ i : Fin ps.length, (ps.get i).1.block = .reverseMulti (projectionSize i) ∧
        3 ≤ projectionSize i ∧ 3*projectionSize i ≤ n) ∧
      10 ≤ n ∧ support+4 ≤ n ∧
      (b = 0 ∨ R+(b-1)*4+(3*n-8)*3 < Nat.fast_choose n 3) ∧
      plan.spec.nominal+step.insideCones = right.nominal)

def directRadialMarkedCheck (s : MixedState) (step : InternalStep) (right : RightSystem)
    (plan : PlanLiteral) : Bool :=
  decide (plan.base = .absorb ∧ plan.child = none) &&
    directRadialPrefixCheck (fun z =>
      decide (10 ≤ z.n ∧ (z.a+z.c)*(3*z.n-8) ≤ Nat.fast_choose z.n 3)) s step right plan

set_option maxHeartbeats 800000 in
theorem direct_radial_prefix_sound {K : Type u} [Field K] [CharZero K]
    {prefixOK : CubicSpecLiteral → Bool}
    (initial : ∀ z, prefixOK z = true → OrdinaryCubicIndependent K z.n z.a z.c 0) {s child : MixedState} {step : InternalStep}
    {right : RightSystem} {plan : PlanLiteral}
    (hs : s.correlatedSupported = true) (checked : step.checkCore s = some (child,right))
    (ok : directRadialPrefixCheck prefixOK s step right plan = true)
    (left : CorrelatedAchieves K child) : CorrelatedAchieves K s := by
  cases hp : s.projections with
  | none => simp [directRadialPrefixCheck,hp] at ok
  | some ps =>
    simp only [directRadialPrefixCheck,hp,Bool.and_eq_true,decide_eq_true_eq,← Nat.choose_eq_fast_choose] at ok
    obtain ⟨hinit,hq,ht,hd,_,_,hspec,_,_,_,labels,large,room,hcut,hbudget⟩ := ok
    obtain ⟨q,h,a,b,bs,t,d,e⟩ := s
    dsimp only at hq ht hd
    subst q t d
    let H := Coord K (3+h)
    have hn : finrank K H = 3+h := finrank_coord K _
    obtain ⟨_,_,_,_,_,_,hh,_,_,_,_,_,_⟩ := step.core_facts checked
    have hh' : 3 ≤ h := hh
    let size (i : Fin ps.length) := projectionSize i
    change 10 ≤ 3+h at large
    have models (i : Fin ps.length) : ∃ M : SplitModel K H _ _
        (correlatedTemplateAt K 4 h .cone true (ps.get i).1.block)
        (correlatedTemplateAt K 4 (h-1) .cone true (ps.get i).1.block)
        (ps.get i).2.right (ps.get i).2.continues,
        ∀ m, 2*size i+m = 3+h → OrbitRelated
          (forwardRadialGroup K (le_trans (by decide : 1 ≤ 3) (labels i).2.1) m) M.right := by
      obtain ⟨hl,hv,hr⟩ := labels i
      have pr := MixedState.projections_mem hp (List.get_mem ps i)
      change localProjection 4 h .cone true (ps.get i).1.block = some (ps.get i).2 at pr
      have room' : 2*size i-2 ≤ h+1 := by change 3*size i ≤ 3+h at hr; omega
      change 3 ≤ size i at hv
      have eq : localProjection 4 h .cone true (.reverseMulti (size i)) =
          some ⟨size i*(h+1),0,size i*(h+1),false⟩ := by
        simp [localProjection,LocalBlock.shape,LocalBlock.valid]
        omega
      have place (l : LocalBlock) (p : Projection) (hel : l = .reverseMulti (size i))
          (hep : localProjection 4 h .cone true l = some p) :
          ∃ M : SplitModel K H _ _
            (correlatedTemplateAt K 4 h .cone true l)
            (correlatedTemplateAt K 4 (h-1) .cone true l) p.right p.continues,
            ∀ m, 2*size i+m = 3+h → OrbitRelated
              (forwardRadialGroup K (le_trans (by decide : 1 ≤ 3) hv) m) M.right := by
        subst l
        rw [eq] at hep
        have hpEq := Option.some.inj hep
        subst p
        exact directReverseRadial_model hv room' hn
      exact place _ _ hl pr
    choose M hM using models
    rw [hspec,directRadialSpec_nominal] at hbudget
    rw [directRadialSpec_nominal] at hcut
    exact sound_direct_cubic_model hs hp checked M hbudget
      (radial_frozen_family_with_prefix (fun z : ProjectionSlots ps => size z.1)
        (fun z => le_trans (by decide : 1 ≤ 3) (labels z.1).2.1) _ hn (by omega)
        (fun z => (labels z.1).2.2) room (fun z => hM z.1) (initial _ hinit) hcut) left

theorem direct_radial_marked_sound {K : Type u} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) {s child : MixedState} {step : InternalStep}
    {right : RightSystem} {plan : PlanLiteral}
    (hs : s.correlatedSupported = true) (checked : step.checkCore s = some (child,right))
    (ok : directRadialMarkedCheck s step right plan = true)
    (left : CorrelatedAchieves K child) : CorrelatedAchieves K s := by
  apply direct_radial_prefix_sound (K := K) _ hs checked (Bool.and_eq_true_iff.mp ok).2 left
  intro z hz
  simp only [decide_eq_true_eq,← Nat.choose_eq_fast_choose] at hz
  exact ordinary_cubic_prefix_of_computations hc hz.1 hz.2 (Or.inl rfl)

/-- Choose between the proved frozen-prefix models for a checked path link. -/
def allMarkedOverride (plans : Array PlanLiteral) : OrdinaryArchive.ExtraOverride :=
  fun s step right link => markedOverride plans s step right link ||
    (!link.paired && (plans[link.plan]?).any
      (fun p => directTangentMarkedCheck s step right p ||
        (directRadialMarkedCheck s step right p || complementaryFourMarkedCheck s step right p)))

theorem all_marked_override_sound {K : Type u} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) (plans : Array PlanLiteral)
    {s child : MixedState} {step : InternalStep} {right : RightSystem} {link : PlanLink}
    (hs : s.correlatedSupported = true) (core : step.checkCore s = some (child,right))
    (ok : allMarkedOverride plans s step right link = true)
    (left : CorrelatedAchieves K child) : CorrelatedAchieves K s := by
  rcases Bool.or_eq_true_iff.mp ok with old | direct
  · exact marked_override_sound hc plans hs core old left
  · have row := (Bool.and_eq_true_iff.mp direct).2
    cases h : plans[link.plan]? with
    | none => simp [h] at row
    | some p =>
      simp only [h,Option.any,Bool.or_eq_true_iff] at row
      rcases row with tangent | radial | complement
      · exact direct_tangent_marked_sound hc hs core tangent left
      · exact direct_radial_marked_sound hc hs core radial left
      · exact complementary_four_marked_sound hc hs core complement left

def linkedFrozenOverride (ps : Array PlanLiteral) (eligible : ℕ → Bool) :
    OrdinaryArchive.ExtraOverride :=
  fun s step right link => !link.paired && (ps[link.plan]?).any fun p =>
    let prefixOK (z : CubicSpecLiteral) :=
      decide (z.b = 0) && OrdinaryArchive.linkedOrdinaryPrefix ps eligible link.plan p z
    directTangentPrefixCheck prefixOK s step right p ||
      directRadialPrefixCheck prefixOK s step right p

theorem linked_frozen_override_sound {K : Type u} [Field K] [CharZero K]
    (ps : Array PlanLiteral) {eligible : ℕ → Bool}
    (plans : ∀ i, eligible i = true → OrdinaryCubicIndependent K ps[i]!.spec.n
      ps[i]!.spec.a ps[i]!.spec.c ps[i]!.spec.b)
    {s child : MixedState} {step : InternalStep} {right : RightSystem} {link : PlanLink}
    (hs : s.correlatedSupported = true) (core : step.checkCore s = some (child,right))
    (ok : linkedFrozenOverride ps eligible s step right link = true)
    (left : CorrelatedAchieves K child) : CorrelatedAchieves K s := by
  have check := (Bool.and_eq_true_iff.mp ok).2
  cases h : ps[link.plan]? with
  | none => simp [h] at check
  | some p =>
    simp only [h,Option.any] at check
    have prefixRank (z : CubicSpecLiteral)
        (hz : (decide (z.b = 0) && OrdinaryArchive.linkedOrdinaryPrefix ps eligible link.plan p z) = true) :
        OrdinaryCubicIndependent K z.n z.a z.c 0 := by
      obtain ⟨hb,hprefix⟩ := Bool.and_eq_true_iff.mp hz
      have := OrdinaryArchive.linked_ordinary_prefix_sound ps plans z hprefix
      rwa [of_decide_eq_true hb] at this
    rcases Bool.or_eq_true_iff.mp check with tangent | radial
    · exact direct_tangent_prefix_sound prefixRank hs core tangent left
    · exact direct_radial_prefix_sound prefixRank hs core radial left

end
end BDD.GeneralDegree.CubicAlternative
