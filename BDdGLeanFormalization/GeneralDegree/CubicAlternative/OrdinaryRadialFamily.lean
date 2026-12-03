module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.InternalOrbitPlan
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.RetainedRadialFamily
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.RadialPeelChain
import Mathlib.Tactic

open Module exteriorPower ExteriorSquare exteriorPower.Hyperplane

namespace BDD.GeneralDegree.CubicAlternative

open Multiway SmallBlocks PacketData UnitTransfer ExteriorOrbit FixedRectangular

@[expose] public section

universe u

private theorem radial_retained {K : Type u} [Field K] {s : ℕ} (hs : 1 ≤ s) (m : ℕ) :
    forwardRadialGroup K hs m =
      retainedCubic (forwardPlanes K) (LinearMap.inl K (Ax s → K) (Fin m → K)) := by
  simp only [forwardRadialGroup,retainedCubic,RankedTuple.withComplement_planes]
  rfl

theorem radial_cubic_dimension {K : Type u} [Field K] {s n : ℕ} (hs : 1 ≤ s) (room : 2*s ≤ n) :
    finrank K (radialCubicSpace K hs room) = s*(n-2) := by
  obtain ⟨e,he⟩ := radialCubicSpace_related (K := K) hs room (show 2*s+(n-2*s) = n by omega)
  rw [← he]
  change finrank K ((forwardRadialGroup K hs (n-2*s)).map (extEquiv 3 e).toLinearMap) = _
  rw [(extEquiv 3 e).finrank_map_eq]
  change finrank K ↥(⨆ i, wedgePiece (((forwardTuple K hs).withComplement (n-2*s)).planes i) 2) = _
  rw [((forwardTuple K hs).withComplement (n-2*s)).cone]
  congr 1
  omega

set_option maxHeartbeats 850000 in
/-- Place several copies of an ordinary radial orbit across a hyperplane,
retaining the cubic and square space of each ordered pair family. -/
theorem radial_family_peel_of_child {K : Type u} [Field K] [Infinite K]
    {J : Type*} [Fintype J] {s n a c b x l : ℕ} (hs : 1 ≤ s) (hn : 5 ≤ n) (room : 2*s ≤ n)
    (child : CubicOrbitRank (fun _ : J => radialCubicSpace K hs room) a c b l)
    (cap : l+x ≤ n.choose 3)
    (square : 3*(a+x)+c+(Fintype.card J)*s ≤ n.choose 2) :
    CubicOrbitRank (fun _ : J => radialCubicSpace K hs (by omega : 2*s ≤ n+1))
      a c (b+x) (l+x+(3*(a+x)+c+(Fintype.card J)*s)) := by
  let m := n-2*s
  let B := Ax s → K
  let H := B × (Fin m → K)
  let V := Fin (n+1) → K
  let f := LinearMap.inl K B (Fin m → K)
  have hn' : 2*s+m = n := by dsimp [m]; omega
  have hd : finrank K H = n := by rw [Module.finrank_prod,finrank_coord,finrank_coord]; omega
  obtain ⟨e,he⟩ := radialCubicSpace_related (K := K) hs room hn'
  have child' : CubicOrbitRank (fun _ : J => retainedCubic (forwardPlanes K) f) a c b l :=
    child.transport_retemplate e.symm (fun _ => ⟨e,(radial_retained (K := K) hs m) ▸ he⟩)
  have packed := retained_radial_family_squares (fun _ : J => s) (a := a+x) (c := c)
    (K := K) (H := H) (by rwa [hd]) (by rw [hd]; simpa using square)
    (fun _ => f) (fun _ => LinearMap.inl_injective)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id] at packed
  have lifted := retained_cubic_orbit_peel (by rw [hd]; omega)
    (fun _ : J => retainedCubic (forwardPlanes K) f)
    (fun _ : J => retainedSquare (forwardPlanes K) f) (by rwa [hd]) child' packed
  let E : (H × K) ≃ₗ[K] V := LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_prod,Module.finrank_self,hd,finrank_coord])
  have rel : OrbitRelated (retainedCubic (forwardPlanes K) (retainInl f))
      (radialCubicSpace K hs (by omega : 2*s ≤ n+1)) := by
    let W := B × (Fin (m+1) → K)
    let g := LinearMap.inl K B (Fin (m+1) → K)
    obtain ⟨d,hform⟩ := radialCubicSpace_related (K := K) hs (by omega)
      (show 2*s+(m+1) = n+1 by omega)
    obtain ⟨u,hu⟩ := extend_embeddings (appendMotion K s m) (retainInl f) g
      (LinearMap.inl_injective.comp LinearMap.inl_injective) LinearMap.inl_injective
    have comp : OrbitRelated (retainedCubic (forwardPlanes K) (retainInl f))
        (retainedCubic (forwardPlanes K) g) := ⟨u,by rw [retainedCubic_map,hu]⟩
    exact comp.trans ⟨d,(radial_retained (K := K) hs (m+1)) ▸ hform⟩
  have joined : ∀ j : J, OrbitRelated (radialCubicSpace K hs (by omega : 2*s ≤ n+1))
      (((retainedCubic (forwardPlanes K) f).prod (retainedSquare (forwardPlanes K) f)).map (join 2)) := by
    intro j
    rw [retained_inside_product]
    exact rel.symm
  exact lifted.transport_retemplate E joined

private def projectionCopies (z : BlockMultiplicity × Projection) :
    ProjectionSlots [z] ≃ Fin z.1.count where
  toFun p := Fin.cast (by rw [single_index_zero z p.1]; rfl) p.2
  invFun j := ⟨0,j⟩
  left_inv p := by
    obtain ⟨i,p⟩ := p
    obtain rfl := single_index_zero z i
    rfl
  right_inv _ := rfl

private theorem cubic_orbits_reindex_const {K H : Type u} [Field K] [AddCommGroup H] [Module K H]
    {J L : Type*} (e : J ≃ L) {Q : Submodule K (⋀[K]^3 H)} {a c b r : ℕ}
    (h : CubicOrbitRank (fun _ : L => Q) a c b r) : CubicOrbitRank (fun _ : J => Q) a c b r := by
  obtain ⟨g,hg⟩ := h
  refine ⟨g ∘ e,?_⟩
  have eq : orbitSum (fun _ : J => Q) (g ∘ e) = orbitSum (fun _ : L => Q) g :=
    e.iSup_comp (g := fun j => moved Q (g j))
  rwa [eq]

def copiedRadialLabel (count n : ℕ) : BlockMultiplicity × Projection :=
  (⟨.four,count⟩,⟨2*(n-2),0,2*(n-2),false⟩)

def copiedRadialChildCheck (z : BlockMultiplicity × Projection) (m a c b : ℕ)
    (q : PlanLiteral) : Bool :=
  let ps := [copiedRadialLabel z.1.count m]
  let r := (directRadialSpec [z] m a c b).nominal
  decide (10 ≤ m ∧ q.rule = .orbitExtension ∧ q.H = m ∧ q.t = a ∧
    q.child = none ∧ q.seed = none ∧ a*(3*m-8) ≤ Nat.fast_choose m 3 ∧
    r ≤ Nat.fast_choose m 3) &&
    (internalPlanOps ps true q.extension).any fun ops =>
      decide (orbitExtensionPlan (internalOrbitDims 4 (m-3) ps) (Nat.fast_choose m 3)
        (Sum.elim (Pi.single .tangent a) (fun _ => 0)) (a*(3*m-8)) ops =
        some (internalOrbitCounts a b c ps,r))

set_option maxHeartbeats 850000 in
theorem copied_radial_child_sound {K : Type u} [Field K] [CharZero K]
    (compute : BDD.Computations.ComputeOK) {z : BlockMultiplicity × Projection}
    {m a c b : ℕ} (hm : 4 ≤ m) {q : PlanLiteral}
    (ok : copiedRadialChildCheck z m a c b q = true) :
    CubicOrbitRank (fun _ : Fin z.1.count => radialCubicSpace K (s := 2) (by decide) hm)
      a c b ((directRadialSpec [z] m a c b).nominal) := by
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  let z' := copiedRadialLabel z.1.count m
  let r := (directRadialSpec [z] m a c b).nominal
  simp only [copiedRadialChildCheck,Bool.and_eq_true,decide_eq_true_eq,← Nat.choose_eq_fast_choose] at ok
  obtain ⟨⟨large,_,_,_,_,_,tangents,cap⟩,ext⟩ := ok
  obtain ⟨h,hm'⟩ : ∃ h : ℕ, m = 3+h := ⟨m-3,by omega⟩
  have room : 3 ≤ h := by omega
  have hm₀ : m-3 = h := by omega
  change (internalPlanOps [z'] true q.extension).any _ = true at ext
  cases ho : internalPlanOps [z'] true q.extension with
  | none => simp [ho] at ext
  | some ops =>
    have plan := ext
    change (internalPlanOps [z'] true q.extension).any _ = true at plan
    rw [ho] at plan
    simp only [Option.any,decide_eq_true_eq,hm₀] at plan
    let V := Fin m → K
    have dn : finrank K V = 3+h := (finrank_coord K _).trans hm'
    let Q := radialCubicSpace K (s := 2) (by decide) hm
    have rank (i : Fin [z'].length) : finrank K Q = ([z'].get i).2.right := by
      obtain rfl := single_index_zero z' i
      exact radial_cubic_dimension (by decide : 1 ≤ 2) hm
    have initial := ordinary_cubic_prefix_of_computations (K := K) compute (a := a) (c := 0) large
      (by simpa only [Nat.add_zero] using tangents) (b := 0) (Or.inl rfl)
    rw [hm'] at initial
    have cap' : r ≤ (3+h).choose 3 := by rw [← hm']; exact cap
    have plan' : orbitExtensionPlan (internalOrbitDims 4 h [z']) (Nat.fast_choose (3+h) 3)
        (Sum.elim (Pi.single .tangent a) (fun _ => 0)) (a*(3*(3+h)-8)) ops =
        some (internalOrbitCounts a b c [z'],r) := by
      rw [← hm']
      simpa only [← Nat.choose_eq_fast_choose] using plan
    have raw := cubic_family_of_orbit_plan dn room [z'] (fun _ => Q) rank initial plan'
    rw [min_eq_right cap'] at raw
    exact cubic_orbits_reindex_const (projectionCopies z').symm raw

def ordinaryRadialCopiesCheck (s : MixedState) (step : InternalStep) (right : RightSystem)
    (p q : PlanLiteral) : Bool :=
  match s.projections with
  | some [z] =>
    let n := 3+s.height
    let A := s.tangents-step.insideTangents
    let C := s.cones-step.insideCones
    let B := step.insideTangents
    decide (s.degree = 4 ∧ s.tag = .cone ∧ s.dual = true ∧ z.1.block = .four ∧
      0 < z.1.count ∧ (directRadialSpec [z] n A C B).nominal+step.insideCones = right.nominal) &&
      retainedChildCheck (fun _ => directRadialSpec [z]) (2*z.1.count) n A C B p q &&
      copiedRadialChildCheck z (n-1) A C (B-p.x) q
  | _ => false

private theorem ordinary_four_copy_model {K : Type u} [Field K] [CharZero K]
    {h n : ℕ} (hn : n = 3+h) (hh : 1 ≤ h) (z : BlockMultiplicity × Projection)
    (label : z.1.block = .four) (pr : localProjection 4 h .cone true z.1.block = some z.2)
    (fit : 4 ≤ n) :
    ∃ M : SplitModel K (Coord K n) _ _
      (correlatedTemplateAt K 4 h .cone true z.1.block)
      (correlatedTemplateAt K 4 (h-1) .cone true z.1.block) z.2.right z.2.continues,
      OrbitRelated (radialCubicSpace K (s := 2) (by decide) fit) M.right := by
  obtain ⟨j,rfl⟩ : ∃ j, h = j+1 := ⟨h-1,by omega⟩
  have hd : finrank K (Coord K n) = 3+(j+1) := (finrank_coord K _).trans hn
  obtain ⟨M,related⟩ := directFourRadial_model (K := K) hd
  rw [label] at pr ⊢
  have hpr : z.2 = ⟨2*(j+1+1),0,2*(j+1+1),false⟩ := by
    symm
    simpa [localProjection,LocalBlock.shape,LocalBlock.valid] using pr
  rw [hpr]
  let m := n-4
  have dm : 4+m = n := by dsimp [m]; omega
  have hrel := radialCubicSpace_related (K := K) (s := 2) (by decide) fit dm
  exact ⟨M,hrel.symm.trans (related m (dm.trans hn))⟩

set_option maxHeartbeats 850000 in
theorem ordinary_radial_copies_sound {K : Type u} [Field K] [CharZero K]
    (compute : BDD.Computations.ComputeOK) {s child : MixedState} {step : InternalStep}
    {right : RightSystem} {p q : PlanLiteral}
    (hs : s.correlatedSupported = true) (core : step.checkCore s = some (child,right))
    (ok : ordinaryRadialCopiesCheck s step right p q = true)
    (left : CorrelatedAchieves K child) : CorrelatedAchieves K s := by
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  cases hp : s.projections with
  | none => simp [ordinaryRadialCopiesCheck,hp] at ok
  | some ps =>
    rcases ps with _ | ⟨z,rest⟩
    · simp [ordinaryRadialCopiesCheck,hp] at ok
    cases rest with
    | cons => simp [ordinaryRadialCopiesCheck,hp] at ok
    | nil =>
      simp only [ordinaryRadialCopiesCheck,hp,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨⟨⟨hq,ht,hd,label,hcopies,budget⟩,peel⟩,checkedChild⟩ := ok
      obtain ⟨degree,h,a,b,bs,t,d,e⟩ := s
      dsimp only at hq ht hd
      subst degree t d
      let n := 3+h
      let A := a-step.insideTangents
      let C := b-step.insideCones
      let B := step.insideTangents
      have pn : p.spec = directRadialSpec [z] n A C B := by
        exact (of_decide_eq_true peel).1
      simp only [retainedChildCheck,decide_eq_true_eq,← Nat.choose_eq_fast_choose] at peel
      obtain ⟨_,_,_,_,_,hx,hroom,_,_,_,cap,sqr,total⟩ := peel
      let count := z.1.count
      have fieldRoom : 5 ≤ n-1 := by
        change 0 < count at hcopies
        change 3*(2*count)+4 ≤ n-1 at hroom
        omega
      have initial := copied_radial_child_sound (K := K) compute (by omega : 4 ≤ n-1) checkedChild
      have w := radial_family_peel_of_child (J := Fin count) (n := n-1) (s := 2) (by decide)
        fieldRoom (by omega) initial cap
        (by simpa only [Fintype.card_fin,Nat.mul_comm count] using sqr)
      rw [Fintype.card_fin,Nat.sub_add_cancel hx] at w
      have er : (directRadialSpec [z] (n-1) A C (B-p.x)).nominal+p.x+
          (3*(A+p.x)+C+count*2) = (directRadialSpec [z] n A C B).nominal := by
        rw [← pn,← total,Nat.mul_comm count]
      rw [er] at w
      have resize (m : ℕ) (em : m = n) (fit : 4 ≤ m)
          (rank : CubicOrbitRank (fun _ : Fin count => radialCubicSpace K (s := 2) (by decide) fit)
            A C B ((directRadialSpec [z] n A C B).nominal)) :
          CubicOrbitRank (fun _ : Fin count => radialCubicSpace K (s := 2) (by decide) (by omega : 4 ≤ n))
            A C B ((directRadialSpec [z] n A C B).nominal) := by
        subst m
        exact rank
      have current := resize (n-1+1) (by omega) (by omega) w
      have fam := cubic_orbits_reindex_const (projectionCopies z) current
      obtain ⟨_,_,_,_,_,_,hh,_,_,_,_,_,_⟩ := step.core_facts core
      have hh' : 3 ≤ h := hh
      have pr := MixedState.projections_mem hp (List.mem_singleton_self z)
      obtain ⟨M,model⟩ := ordinary_four_copy_model (K := K) (n := n) rfl (by omega) z label pr (by omega)
      have adopt (i : Fin [z].length) : ∃ M' : SplitModel K (Coord K n) _ _
          (correlatedTemplateAt K 4 h .cone true ([z].get i).1.block)
          (correlatedTemplateAt K 4 (h-1) .cone true ([z].get i).1.block)
          ([z].get i).2.right ([z].get i).2.continues,
          OrbitRelated M'.right (radialCubicSpace K (s := 2) (by decide) (by omega : 4 ≤ n)) := by
        obtain rfl := single_index_zero z i
        exact ⟨M,model.symm⟩
      choose M' hM' using adopt
      exact sound_direct_cubic_model hs hp core M' budget
        (CubicOrbitRank.of_related (fun j : ProjectionSlots [z] => hM' j.1) fam) left

def ordinaryRadialCopiesOverride (plans : Array PlanLiteral) : OrdinaryArchive.ExtraOverride :=
  fun s step right link =>
    !link.paired && (plans[link.plan]?).any fun p =>
      p.child.any fun i => i < link.plan && (plans[i]?).any (ordinaryRadialCopiesCheck s step right p)

theorem ordinary_radial_copies_override_sound {K : Type u} [Field K] [CharZero K]
    (compute : BDD.Computations.ComputeOK) (plans : Array PlanLiteral)
    {s child : MixedState} {step : InternalStep} {right : RightSystem} {link : PlanLink}
    (hs : s.correlatedSupported = true) (core : step.checkCore s = some (child,right))
    (ok : ordinaryRadialCopiesOverride plans s step right link = true)
    (left : CorrelatedAchieves K child) : CorrelatedAchieves K s := by
  have checked := (Bool.and_eq_true_iff.mp ok).2
  cases hp : plans[link.plan]? with
  | none => simp [hp] at checked
  | some p =>
    cases hc : p.child with
    | none => simp [hp,hc] at checked
    | some i =>
      cases hq : plans[i]? with
      | none => simp [hp,hc,hq] at checked
      | some q =>
        simp only [hp,hc,hq,Option.any,Bool.and_eq_true] at checked
        exact ordinary_radial_copies_sound compute hs core checked.2 left

end
end BDD.GeneralDegree.CubicAlternative
