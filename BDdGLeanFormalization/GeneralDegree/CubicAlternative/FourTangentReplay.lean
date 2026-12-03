module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.TangentFrozenFamily
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.RadialSeedPrefix
import Mathlib.Tactic

open Module exteriorPower exteriorPower.Hyperplane ExteriorSquare

namespace BDD.GeneralDegree.CubicAlternative

open Multiway SmallBlocks UnitTransfer FixedRectangular PacketData

@[expose] public section

universe u

theorem fourPlanes_forward (K : Type u) [Field K] (i : Fin 2) :
    Four.planes K i = forwardPlanes K i := by
  have axes : Four.axes i = pairAxes i := by fin_cases i <;> decide
  simp only [Four.planes,forwardPlanes,axes]

private theorem four_pair_compl (i : Fin 2) :
    (↑(pairAxes i) : Set (Ax 2))ᶜ = ↑(pairAxes (Equiv.swap 0 1 i)) := by
  ext j
  fin_cases i <;> fin_cases j <;> decide

/-- Pair the other coordinate plane with each FOUR annihilator, exchanging
any additional common coordinates for zero dual coordinates. -/
noncomputable def fourCommonPairing (K : Type u) [Field K] :
    (a : ℕ) → Coordinates K (Ax 2 → K) a ≃ₗ[K] Dual K (Coordinates K (Ax 2 → K) a)
  | 0 => (dualCoordinates K 2).symm
  | a+1 => dualExtend (fourCommonPairing K a)

private def fourComplementIncl (K : Type u) [Field K] :
    (a : ℕ) → (Ax 2 → K) →ₗ[K] Coordinates K (Ax 2 → K) a
  | 0 => LinearMap.id
  | a+1 => (LinearMap.inl K _ K).comp (fourComplementIncl K a)

private theorem fourComplementIncl_injective (K : Type u) [Field K] (a : ℕ) :
    Function.Injective (fourComplementIncl K a) := by
  induction a with
  | zero => exact fun _ _ h => h
  | succ a ih => exact LinearMap.inl_injective.comp ih

private theorem fourCommonPairing_planes (K : Type u) [Field K] (a : ℕ) (i : Fin 2) :
    ((Four.planes K (Equiv.swap 0 1 i)).map (fourComplementIncl K a)).map
      (fourCommonPairing K a).toLinearMap = (((four K).common a).planes i).dualAnnihilator := by
  induction a with
  | zero =>
    change ((Four.planes K (Equiv.swap 0 1 i)).map (LinearMap.id : (Ax 2 → K) →ₗ[K] _)).map (dualCoordinates K 2).symm.toLinearMap =
      (Four.planes K i).dualAnnihilator
    rw [Submodule.map_id]
    apply (Submodule.map_symm_eq_iff (dualCoordinates K 2)).mpr
    rw [fourPlanes_forward,fourPlanes_forward]
    unfold forwardPlanes
    rw [coordinateAnnihilator_map]
    exact congrArg (coordinateSpan (Pi.basisFun K (Ax 2))) (four_pair_compl i)
  | succ a ih =>
    let W := (Four.planes K (Equiv.swap 0 1 i)).map (fourComplementIncl K a)
    change ((Four.planes K (Equiv.swap 0 1 i)).map
      ((LinearMap.inl K _ K).comp (fourComplementIncl K a))).map
      (dualExtend (fourCommonPairing K a)).toLinearMap = _
    rw [Submodule.map_comp]
    exact dualExtend_common (fourCommonPairing K a) _ W ih

private theorem fourDualConeOrbit (K : Type u) [Field K] (a : ℕ) :
    OrbitRelated (forwardRadialGroup K (s := 2) (by decide) a)
      (⨆ i : Fin 2, wedgePiece (((four K).common a).planes i).dualAnnihilator 2) := by
  let B := Ax 2 → K
  let U := Coordinates K B a
  let f := LinearMap.inl K B (Fin a → K)
  let g := fourComplementIncl K a
  let P := forwardPlanes K (s := 2)
  let d : (B × (Fin a → K)) ≃ₗ[K] U :=
    LinearEquiv.ofFinrankEq _ _ (by
      have n := ((four K).common a).ambient
      change finrank K U = _ at n
      rw [Module.finrank_prod,finrank_coord,finrank_coord,n]
      omega)
  simp only [forwardRadialGroup,RankedTuple.withComplement_planes]
  change OrbitRelated (V := Dual K U) (⨆ i, wedgePiece ((P i).map f) 2)
    (⨆ i : Fin 2, wedgePiece (((four K).common a).planes i).dualAnnihilator 2)
  apply (embedded_wedge_orbits d f g LinearMap.inl_injective
    (fourComplementIncl_injective K a) P 2).trans
  refine ⟨fourCommonPairing K a,?_⟩
  rw [Submodule.map_iSup]
  let E (i : Fin 2) := (wedgePiece ((P i).map g) 2).map
    (exteriorPower.map 3 (fourCommonPairing K a).toLinearMap)
  change (⨆ i, E i) = _
  rw [← (Equiv.swap (0 : Fin 2) 1).iSup_comp (g := E)]
  apply iSup_congr
  intro i
  dsimp only [E,P]
  rw [RankCertificate.map_wedgePiece_equiv,← fourPlanes_forward]
  exact congrArg (fun W => wedgePiece W 2) (fourCommonPairing_planes K a i)

private theorem fourDualConeRight (K : Type u) [Field K] (a : ℕ) :
    ((four K).dualCone_split (W := Coord K (4+a)) a 0).right =
      (⨆ i : Fin 2, wedgePiece (((four K).common a).planes i).dualAnnihilator 2) := by
  change (⨆ i : Fin 2, wedgePiece (((four K).extended a 0).planes i).dualAnnihilator 2) = _
  simp only [Configuration.extended,cast_config_planes]

private theorem fourDualConeParent (K : Type u) [Field K] [CharZero K] (a : ℕ) :
    (four K).dualConeTemplate (q := 4) (h := a+1) (by decide) (by omega) =
      correlatedTemplateAt K 4 (a+1) .cone true .four := by
  simp [correlatedTemplateAt,fixedTemplateAt,Configuration.template]

set_option maxHeartbeats 500000 in
/-- The actual complementary pair of a FOUR cone is the ordinary radial
group on the two coordinate pairs. -/
theorem directFourRadial_model {K H : Type u} [Field K] [CharZero K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H] {a : ℕ}
    (hn : finrank K H = 3+(a+1)) :
    ∃ M : SplitModel K H _ _
      (correlatedTemplateAt K 4 (a+1) .cone true .four)
      (correlatedTemplateAt K 4 a .cone true .four)
      (2*(a+1+1)) false,
      ∀ m, 4+m = 3+(a+1) → OrbitRelated
        (forwardRadialGroup K (s := 2) (by decide) m) M.right := by
  let U := Coordinates K (Ax 2 → K) a
  have hd : finrank K U = 3+(a+1) := by
    have d := ((four K).common a).ambient
    change finrank K U = _ at d
    omega
  let e : Dual K U ≃ₗ[K] H :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Subspace.dual_finrank_eq,hd,hn])
  let N := (four K).dualCone_split (W := Coord K (4+a)) a 0
  let B := N.place e
  have adopt (h rank : ℕ) (eh : h = a+1) (er : rank = 2*(a+1+1))
      (T : SplitModel K H (Coord K (4+h)) (Coord K (4+a))
        ((four K).dualConeTemplate (q := 4) (h := h) (by decide) (by omega)) ⊥ rank false) :
      ∃ M : SplitModel K H _ _ (correlatedTemplateAt K 4 (a+1) .cone true .four)
        (correlatedTemplateAt K 4 a .cone true .four) (2*(a+1+1)) false,
        M.right = T.right := by
    subst h rank
    exact ⟨⟨T.left,T.right,fourDualConeParent K a ▸ T.parentOrbit,T.right_dim,by simp⟩,rfl⟩
  obtain ⟨M,hright⟩ := adopt (0+a+1) (2*(0+a+2)) (by omega) (by omega) B
  refine ⟨M,fun m hm => ?_⟩
  have em : m = a := by omega
  subst m
  have base : OrbitRelated (forwardRadialGroup K (s := 2) (by decide) a) N.right := by
    change OrbitRelated _ (((four K).dualCone_split (W := Coord K (4+a)) a 0).right)
    rw [fourDualConeRight]
    exact fourDualConeOrbit K a
  have placed : OrbitRelated N.right M.right := by rw [hright]; exact ⟨e,rfl⟩
  exact base.trans placed

set_option maxHeartbeats 1500000 in
/-- The actual dual degree-four FOUR split has the cubic orbit of the two
forward planes with a shared line. -/
theorem directFourTangent_model {K H : Type u} [Field K] [CharZero K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H] {a : ℕ}
    (hn : finrank K H = 3+(a+2)) :
    ∃ M : SplitModel K H _ _
      (correlatedTemplateAt K 4 (a+2) .tangent true .four)
      (correlatedTemplateAt K 4 (a+2-1) .cone true .four)
      (2*(3*(a+2)+1)-4) true,
      ∀ m, 5+m = 3+(a+2) → OrbitRelated
        (cubicGroup (H := Fin m → K) (markedTangentPlanes K (s := 2) (by decide)))
        M.right := by
  let S := four K
  let U := Coordinates K (Ax 2 → K) (a+1)
  let N := S.dualTangent_split a 0
  have hdim : finrank K U = 3+(a+2) := by
    have dim := (S.extended a 1).ambient
    change finrank K U = _ at dim
    omega
  let e : Dual K U ≃ₗ[K] H :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Subspace.dual_finrank_eq,hdim,hn])
  let M := N.place e
  have adopt (b h' : ℕ) (hb : b = a) (eq : b+1 = h')
      (T : SplitModel K H _ _
        (S.dualTangentTemplate (q := 4) (h := b+2) (by decide) (by omega))
        (S.dualConeTemplate (q := 4) (h := b+1) (by decide) (by omega))
        (2*(3*(b+2)+1)-4) true) :
      ∃ M' : SplitModel K H _ _
        (correlatedTemplateAt K 4 (a+2) .tangent true .four)
        (correlatedTemplateAt K 4 h' .cone true .four) (2*(3*(a+2)+1)-4) true,
        M'.right = T.right := by
    subst b h'
    have hP : S.dualTangentTemplate (q := 4) (h := a+2) (by decide) (by omega) =
        correlatedTemplateAt K 4 (a+2) .tangent true .four := by
      simp [correlatedTemplateAt,fixedTemplateAt,Configuration.template,S]
    have hC : S.dualConeTemplate (q := 4) (h := a+1) (by decide) (by omega) =
        correlatedTemplateAt K 4 (a+1) .cone true .four := by
      simp [correlatedTemplateAt,fixedTemplateAt,Configuration.template,S]
    exact ⟨⟨T.left,T.right,hP ▸ T.parentOrbit,T.right_dim,
      fun hkeep => hC ▸ T.childOrbit hkeep⟩,rfl⟩
  obtain ⟨M',hright⟩ := adopt (0+a) (a+2-1) (by omega) (by omega) M
  refine ⟨M',fun m hm => ?_⟩
  have em : m = a := by omega
  subst m
  rw [hright]
  let V := TangentSupport K 2
  let f := LinearMap.inl K V (Fin a → K)
  let g := LinearMap.prodMap (fourComplementIncl K a) (LinearMap.id : K →ₗ[K] K)
  let d : (V × (Fin a → K)) ≃ₗ[K] U :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_prod,tangentSupport_dim,finrank_coord,hdim]; omega)
  have hg : Function.Injective g := fun x y h => Prod.ext
    (fourComplementIncl_injective K a (congrArg Prod.fst h)) (show x.2 = y.2 from congrArg (fun z : Coordinates K (Ax 2 → K) a × K => z.2) h)
  let P := markedTangentPlanes K (s := 2) (by decide)
  have link (i : Fin 2) : ((P (Equiv.swap 0 1 i)).map g).map
      (dualExtend (fourCommonPairing K a)).toLinearMap =
      ((S.extended a 1).planes i).dualAnnihilator := by
    have eq : (P (Equiv.swap 0 1 i)).map g =
        outside ((Four.planes K (Equiv.swap 0 1 i)).map (fourComplementIncl K a)) 0 := by
      have placement (W : Submodule K (Ax 2 → K)) :
          (outside W 0).map g = outside (W.map (fourComplementIncl K a)) 0 := by
        ext x
        rw [mem_commonLine]
        constructor
        · rintro ⟨y,hy,rfl⟩
          exact Submodule.mem_map_of_mem ((mem_commonLine _ _).mp hy)
        · rintro ⟨y,hy,hyx⟩
          exact ⟨(y,x.2),(mem_commonLine _ _).mpr hy,Prod.ext hyx rfl⟩
      change (outside (forwardPlanes K (Equiv.swap 0 1 i)) 0).map _ = _
      rw [← fourPlanes_forward]
      exact placement _
    rw [eq]
    have pl : (S.extended a 0).planes i = (S.common a).planes i := by
      simp only [Configuration.extended,cast_config_planes]
    refine dualExtend_complement (fourCommonPairing K a) _ _ ?_
    rw [pl]
    exact fourCommonPairing_planes K a i
  have hsum : (⨆ i, wedgePiece ((P i).map g) 2).map
      (exteriorPower.map 3 (dualExtend (fourCommonPairing K a)).toLinearMap) = N.right := by
    rw [Submodule.map_iSup]
    have nr : N.right = (⨆ i : Fin 2, wedgePiece ((S.extended a 1).planes i).dualAnnihilator 2) := rfl
    rw [nr]
    let D (i : Fin 2) := (wedgePiece ((P i).map g) 2).map
      (exteriorPower.map 3 (dualExtend (fourCommonPairing K a)).toLinearMap)
    have reindex := (Equiv.swap (0 : Fin 2) 1).iSup_comp (g := D)
    change (⨆ i, D i) = _
    rw [← reindex]
    apply iSup_congr
    intro i
    dsimp only [D]
    exact (RankCertificate.map_wedgePiece_equiv _ _ _).trans
      (congrArg (fun W => wedgePiece W 2) (link i))
  change OrbitRelated (⨆ i, wedgePiece ((P i).map f) 2) M.right
  exact (embedded_wedge_orbits d f g LinearMap.inl_injective hg P 2).trans
    (show OrbitRelated (⨆ i, wedgePiece ((P i).map g) 2) M.right from
      (show OrbitRelated _ N.right from ⟨dualExtend (fourCommonPairing K a),hsum⟩).trans ⟨e,rfl⟩)

set_option maxHeartbeats 1200000 in
/-- At height three the complementary cubic orbit of the actual FOUR
right factor comes from the original primal common-line pair. -/
theorem complementaryFourTangent_model {K H : Type u} [Field K] [CharZero K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H] {b : ℕ}
    (hn : finrank K H = (2+b)+4) :
    ∃ (M : SplitModel K H _ _
      (correlatedTemplateAt K ((2+b)+2) 3 .tangent true .four)
      (correlatedTemplateAt K ((2+b)+2) 2 .cone true .four)
      (2*(((2+b)+1)*3+1)-4) true)
      (W : Fin 2 → Submodule K H),
      (∀ i, finrank K (W i) = (2+b)+1) ∧ M.right = (⨆ i, wedgePiece (W i) (2+b)) ∧
      ∀ m, 5+m = (2+b)+4 →
        OrbitRelated (cubicGroup (H := Fin m → K) (markedTangentPlanes K (s := 2) (by decide)))
          (⨆ i, wedgePiece (W i).dualAnnihilator 2) := by
  let S := four K
  let U := Coordinates K (Ax 2 → K) (1+(b+1))
  let E := S.extended 1 (b+1)
  have hdim : finrank K U = (2+b)+4 := by
    have d := E.ambient
    change finrank K U = _ at d
    omega
  let N := S.dualTangent_split 1 b
  let f : Dual K U ≃ₗ[K] H :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Subspace.dual_finrank_eq,hdim,hn])
  let B := N.place f
  have hp : S.dualTangentTemplate (q := (2+b)+2) (h := 3) (by omega) (by decide) =
      correlatedTemplateAt K ((2+b)+2) 3 .tangent true .four := by
    simp [correlatedTemplateAt,fixedTemplateAt,Configuration.template,S,
      show 3 ≤ 2+b+2 by omega]
  have hc : S.dualConeTemplate (q := (2+b)+2) (h := 2) (by omega) (by decide) =
      correlatedTemplateAt K ((2+b)+2) 2 .cone true .four := by
    simp [correlatedTemplateAt,fixedTemplateAt,Configuration.template,S,
      show 4 ≤ 2+b+2 by omega]
  let M : SplitModel K H _ _ (correlatedTemplateAt K ((2+b)+2) 3 .tangent true .four)
      (correlatedTemplateAt K ((2+b)+2) 2 .cone true .four) (2*(((2+b)+1)*3+1)-4) true :=
    ⟨B.left,B.right,hp ▸ B.parentOrbit,B.right_dim,fun yes => hc ▸ B.childOrbit yes⟩
  let W (i : Fin 2) := ((E.planes i).dualAnnihilator).map f.toLinearMap
  have wd (i : Fin 2) : finrank K (W i) = (2+b)+1 := by
    have d := Subspace.finrank_add_finrank_dualAnnihilator_eq (E.planes i)
    change _ + _ = finrank K U at d
    rw [hdim,E.plane_dim] at d
    change 3 + finrank K (E.planes i).dualAnnihilator = (2+b)+4 at d
    have he : finrank K (E.planes i).dualAnnihilator = (2+b)+1 := by omega
    exact (f.finrank_map_eq _).trans he
  have wright : M.right = (⨆ i, wedgePiece (W i) (2+b)) := by
    change (⨆ i : Fin 2, wedgePiece (E.planes i).dualAnnihilator (2+b)).map _ = _
    rw [Submodule.map_iSup]
    exact iSup_congr fun i => RankCertificate.map_wedgePiece_equiv _ _ _
  refine ⟨M,W,wd,wright,fun m hm => ?_⟩
  have he : m = b+1 := by omega
  subst m
  let V := TangentSupport K 2
  let P := markedTangentPlanes K (s := 2) (by decide)
  let g := complementIncl (K := K) (H := Ax 2 → K) 1 (b+1)
  let e : (V × (Fin (b+1) → K)) ≃ₗ[K] U :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_prod,tangentSupport_dim,finrank_coord,hdim]; omega)
  have p (i : Fin 2) : (P i).map g = E.planes i := by
    rw [Configuration.extended_planes_map S 1 (b+1)]
    congr 1
    change outside (forwardPlanes K i) 0 = outside (Four.planes K i) 0
    rw [fourPlanes_forward]
  let pairing := (Module.evalEquiv K U).trans f.symm.dualMap
  have hpairs (i : Fin 2) : (E.planes i).map pairing.toLinearMap = (W i).dualAnnihilator := by
    rw [annihilator_map_between, Subspace.dualAnnihilator_dualAnnihilator_eq]
    exact Submodule.map_comp _ _ _
  have final : OrbitRelated (⨆ i, wedgePiece ((P i).map g) 2)
      (⨆ i, wedgePiece (W i).dualAnnihilator 2) := by
    refine ⟨pairing,?_⟩
    rw [Submodule.map_iSup]
    exact iSup_congr fun i => (RankCertificate.map_wedgePiece_equiv _ _ _).trans
      (congrArg (fun Q => wedgePiece Q 2) (by rw [p,hpairs]))
  exact (embedded_wedge_orbits e (LinearMap.inl K V _) g LinearMap.inl_injective
    (complementIncl_injective 1 (b+1)) P 2).trans final

theorem complementary_four_model_of_projection {K H : Type u} [Field K] [CharZero K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H] {k : ℕ}
    (hn : finrank K H = k+4) (hk : 2 ≤ k) (l : LocalBlock) (p : Projection) (hel : l = .four)
    (hep : localProjection (k+2) 3 .tangent true l = some p)
    (u : ℕ) (hu : u = 2) (pos : 1 ≤ u) :
    ∃ (M : SplitModel K H _ _
      (correlatedTemplateAt K (k+2) 3 .tangent true l)
      (correlatedTemplateAt K (k+2) 2 .cone true l) p.right p.continues)
      (W : Fin u → Submodule K H),
      (∀ j, finrank K (W j) = k+1) ∧ M.right = (⨆ j, wedgePiece (W j) k) ∧
      ∀ m, 2*u+1+m = k+4 → OrbitRelated
        (cubicGroup (H := Fin m → K) (markedTangentPlanes K pos))
        (⨆ j, wedgePiece (W j).dualAnnihilator 2) := by
  subst l u
  have eq : localProjection (k+2) 3 .tangent true .four =
      some ⟨2*((k+2)*3+1)-4,6,2*((k+1)*3+1)-4,true⟩ := by
    simp [localProjection,LocalBlock.shape,LocalBlock.valid,tangentSize]
    omega
  rw [eq] at hep
  have hpEq := Option.some.inj hep
  subst p
  obtain ⟨j,hj⟩ : ∃ j, k = 2+j := ⟨k-2,by omega⟩
  subst k
  exact complementaryFourTangent_model hn

def complementaryFourMarkedCheck (s : MixedState) (step : InternalStep) (right : RightSystem)
    (plan : PlanLiteral) : Bool :=
  match s.projections with
  | none => false
  | some ps =>
    let n := s.degree+2
    let a := s.tangents-step.insideTangents
    let c := step.insideTangents
    let b := s.cones-step.insideCones
    let D := 3*n-8
    let support := ∑ z : ProjectionSlots ps, (2*projectionSize z.1+1)
    let m := n-support
    let R := (reverseTangentSpec ps n a c 0).nominal
    decide (4 ≤ s.degree ∧ s.height = 3 ∧ s.tag = .tangent ∧ s.dual = true ∧
      plan.rule = .frozenPrefix ∧ plan.base = .absorb ∧ plan.seed = none ∧ plan.child = none ∧
      plan.spec = reverseTangentSpec ps n a c b ∧ plan.H = m ∧ plan.t = a ∧ plan.used = R ∧
      (∀ i : Fin ps.length, (ps.get i).1.block = .four) ∧
      support+10 ≤ n ∧ (a+c)*(3*m-8) ≤ Nat.fast_choose m 3 ∧
      (b = 0 ∨ R+(b-1)*4+D*3 < Nat.fast_choose n 3) ∧
      plan.spec.nominal+step.insideCones = right.nominal)

theorem complementary_four_marked_sound {K : Type*} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) {s child : MixedState} {step : InternalStep}
    {right : RightSystem} {plan : PlanLiteral}
    (hs : s.correlatedSupported = true) (core : step.checkCore s = some (child,right))
    (ok : complementaryFourMarkedCheck s step right plan = true)
    (left : CorrelatedAchieves K child) : CorrelatedAchieves K s := by
  cases hp : s.projections with
  | none => simp [complementaryFourMarkedCheck,hp] at ok
  | some ps =>
    simp only [complementaryFourMarkedCheck,hp,decide_eq_true_eq,← Nat.choose_eq_fast_choose] at ok
    obtain ⟨hq,hh,ht,hd,_,_,_,_,hspec,_,_,_,labels,room,hinit,hcut,hbudget⟩ := ok
    obtain ⟨q,h,a,b,bs,t,d,e⟩ := s
    dsimp only at hq hh ht hd
    subst h t d
    obtain ⟨k,rfl⟩ : ∃ k, q = k+2 := ⟨q-2,by omega⟩
    rw [hspec,reverseTangentSpec_nominal] at hbudget
    rw [reverseTangentSpec_nominal] at hcut
    let H := Coord K (k+4)
    have hn : finrank K H = k+4 := finrank_coord K _
    have positive (i : Fin ps.length) : 1 ≤ projectionSize i := by
      change 1 ≤ (ps.get i).1.block.shape.planes
      rw [labels i]
      decide
    have models (i : Fin ps.length) : ∃ (M : SplitModel K H _ _
        (correlatedTemplateAt K (k+2) 3 .tangent true (ps.get i).1.block)
        (correlatedTemplateAt K (k+2) 2 .cone true (ps.get i).1.block)
        (ps.get i).2.right (ps.get i).2.continues)
        (W : Fin (projectionSize i) → Submodule K H),
        (∀ j, finrank K (W j) = k+1) ∧ M.right = (⨆ j, wedgePiece (W j) k) ∧
        ∀ m, 2*projectionSize i+1+m = k+4 → OrbitRelated
          (cubicGroup (H := Fin m → K) (markedTangentPlanes K (positive i)))
          (⨆ j, wedgePiece (W j).dualAnnihilator 2) := by
      have pr := MixedState.projections_mem hp (List.get_mem ps i)
      change localProjection (k+2) 3 .tangent true (ps.get i).1.block = some (ps.get i).2 at pr
      have size_eq : projectionSize i = 2 := by
        change (ps.get i).1.block.shape.planes = 2
        rw [labels i]
        rfl
      exact complementary_four_model_of_projection hn (by omega) _ _ (labels i) pr _ size_eq (positive i)
    exact sound_complementary_tangent_frozen hc hs hp core projectionSize
      positive room hinit hcut hbudget models left

end
end BDD.GeneralDegree.CubicAlternative
