module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.Gr43Retained
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.FourTangentReplay
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.ForwardPeelDispatch
import Mathlib.Tactic

open Module Set exteriorPower exteriorPower.Hyperplane ExteriorSquare

namespace BDD.GeneralDegree.CubicAlternative

open Multiway SmallBlocks PacketData UnitTransfer FixedRectangular ExteriorOrbit

@[expose] public section

universe u

/-- Apply the exact common-line split with a certified ordinary child. -/
theorem coordinate_common_line_of_child {K : Type u} [Field K] [Infinite K]
    {m s a c b x : ℕ} (hm : 6 ≤ m) (hs : 2*s ≤ m)
    (hq : 3 ≤ m-2*s) (hne : m-2*s ≠ 4)
    (square : 3*(a+x)+c ≤ (m-2*s).choose 2)
    (cap : ordinaryCubicNominal m a (s+c) b+x ≤ m.choose 3)
    (child : OrdinaryCubicIndependent K m a (s+c) b) :
    CubicMixedRank (transverseTangentGroup (coordinatePairPlanes K hs)) a c (b+x)
      (ordinaryCubicNominal m a (s+c) b+x+
        (m.choose 2-(m-2*s).choose 2+(3*(a+x)+c))) := by
  let X := coordinatePairPlanes K hs
  obtain ⟨hX,hspan⟩ := coordinatePairPlanes_dims K hs
  have hgroup : finrank K ↥(⨆ i, wedgePiece (X i) 1) = m.choose 2-(m-2*s).choose 2 := by
    change finrank K ↥(⨆ i, wedgePiece (coordinatePairPlanes K hs i) 1) = _
    rw [iSup_square_wedge,← square_projection_ker]
    let U := ⨆ i, coordinatePairPlanes K hs i
    have d := (exteriorPower.map 2 U.mkQ).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (exteriorPower.map_surjective U.mkQ_surjective),
      finrank_top,exteriorPower.finrank_eq,exteriorPower.finrank_eq,finrank_coord] at d
    have hdim := U.finrank_quotient_add_finrank
    rw [finrank_coord] at hdim
    change finrank K U = 2*s at hspan
    have eq : finrank K ((Fin m → K) ⧸ U) = m-2*s := by omega
    rw [eq] at d
    change (m-2*s).choose 2 + finrank K ↥(exteriorPower.map 2 (⨆ i, coordinatePairPlanes K hs i).mkQ).ker = m.choose 2 at d
    exact (Nat.eq_sub_of_add_eq (Nat.add_comm _ _ |>.trans d))
  obtain ⟨A,W,hA,hW,hw⟩ := commonLine_right_rank X (a+x) c
    (by rwa [finrank_coord,hspan]) (by rwa [finrank_coord,hspan])
    (by rwa [finrank_coord,hspan])
  rw [hgroup] at hw
  obtain ⟨f,hf⟩ := CommonLine.right_witness (a := a) (x := x) (b := b) X hX W hW A hA hw
  exact single_common_line_peel hm hs X hX (by rw [hspan]) child rfl cap ⟨f,hf.ge⟩

set_option maxHeartbeats 850000 in
/-- The placed coordinate pair planes and the canonical marked tangent
group describe the same whole orbit. -/
theorem transverse_common_orbit {K : Type u} [Field K] {s m d : ℕ}
    (hs : 1 ≤ s) (hm : 2*s ≤ m) (hd : 2*s+d = m) :
    OrbitRelated (transverseTangentGroup (coordinatePairPlanes K hm))
      (cubicGroup (H := Fin d → K) (markedTangentPlanes K hs)) := by
  let A := (Fin m → K) × K
  let B := TangentSupport K s
  let C := B × (Fin d → K)
  let f : B →ₗ[K] A := (coordinatePairMap (K := K) hm).prodMap LinearMap.id
  have hf : Function.Injective f := by
    intro x y he
    exact Prod.ext (coordinatePairMap_injective hm (congrArg Prod.fst he))
      (show x.2 = y.2 from congrArg (fun z : A => z.2) he)
  have ha : finrank K A = m+1 := by rw [Module.finrank_prod,finrank_coord,Module.finrank_self]
  have hc : finrank K C = m+1 := by rw [Module.finrank_prod,tangentSupport_dim,finrank_coord]; omega
  have he : transverseTangentGroup (coordinatePairPlanes K hm) =
      ⨆ i, wedgePiece ((markedTangentPlanes K hs i).map f) 2 := by
    apply iSup_congr
    intro i
    change wedgePiece (outside (coordinatePairPlanes K hm i) 0) 2 =
      wedgePiece ((outside (forwardPlanes K i) 0).map f) 2
    congr 1
    symm
    show ((outside (forwardPlanes K i) 0).map
        ((coordinatePairMap (K := K) hm).prodMap LinearMap.id)) = _
    rw [outside_map_pairPlacement, coordinatePairMap_planes]
  rw [he]
  exact embedded_wedge_orbits (LinearEquiv.ofFinrankEq A C (ha.trans hc.symm)) f
    (LinearMap.inl K B _) hf LinearMap.inl_injective _ 2

def singleCommonSpec (s n a c b : ℕ) (direct : Bool) : CubicSpecLiteral :=
  ⟨n,a,c,b,[⟨.tangentGroup,s*(3*n-8)-loss s,1,2*s+1,
    if direct then [s,loss s,s*2-2,2] else [s,loss s,2,s*2-2]⟩]⟩

theorem singleCommonSpec_nominal (s n a c b : ℕ) (direct : Bool) :
    (singleCommonSpec s n a c b direct).nominal =
      s*(3*n-8)-loss s+ordinaryCubicNominal n a c b := by
  simp [singleCommonSpec,CubicSpecLiteral.nominal,ordinaryCubicNominal]
  ac_rfl

/-- Scalar and literal checks for one common-line removal. -/
def singleCommonPlanCheck (p q : PlanLiteral) (s m a c b : ℕ) (direct : Bool) : Bool :=
  let v := m-2*s
  let L := ordinaryCubicNominal m a (s+c) (b-p.x)+p.x
  let R := Nat.fast_choose m 2-Nat.fast_choose v 2+(3*(a+p.x)+c)
  decide (p.rule = .commonLine ∧ p.seed = none ∧ p.group = some 0 ∧ p.removed = s ∧
    p.allocation = [] ∧ 0 < p.x ∧ p.x ≤ b ∧ 6 ≤ m ∧ 2*s ≤ m ∧ 3 ≤ v ∧ v ≠ 4 ∧
    p.spec = singleCommonSpec s (m+1) a c b direct ∧
    q.spec = ⟨m,a,s+c,b-p.x,[]⟩ ∧ p.quotient = v ∧
    p.leftRank = L ∧ p.rightRank = R ∧
    L ≤ Nat.fast_choose m 3 ∧ 3*(a+p.x)+c ≤ Nat.fast_choose v 2 ∧ L+R = p.spec.nominal)

theorem single_common_plan_sound {K : Type u} [Field K] [CharZero K]
    {p q : PlanLiteral} {s m a c b : ℕ} {direct : Bool} (hs : 1 ≤ s)
    (ok : singleCommonPlanCheck p q s m a c b direct = true)
    (initial : OrdinaryCubicIndependent K q.spec.n q.spec.a q.spec.c q.spec.b)
    {V : Type u} [AddCommGroup V] [Module K V]
    (Q : Submodule K (⋀[K]^3 V))
    (model : ∀ d, 2*s+1+d = m+1 → OrbitRelated
      (cubicGroup (H := Fin d → K) (markedTangentPlanes K hs)) Q) :
    CubicMixedRank Q a c b p.spec.nominal := by
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  simp only [singleCommonPlanCheck,decide_eq_true_eq,← Nat.choose_eq_fast_choose] at ok
  obtain ⟨_,_,_,_,_,_,hx,hm,hspan,hq,hne,_,eq,_,_,_,cap,square,rank⟩ := ok
  rw [eq] at initial
  have result := coordinate_common_line_of_child (K := K) hm hspan hq hne square cap initial
  rw [Nat.sub_add_cancel hx,rank] at result
  have rel := (transverse_common_orbit (K := K) hs hspan (d := m-2*s) (by omega)).trans
    (model (m-2*s) (by omega))
  obtain ⟨e,he⟩ := rel
  have moved := result.map_equiv e
  rwa [he] at moved

abbrev SingleCopies (z : BlockMultiplicity × Projection) := ProjectionSlots [z]

theorem single_copy_nonempty (z : BlockMultiplicity × Projection) (h : z.1.count = 1) :
    Nonempty (SingleCopies z) :=
  ⟨⟨0,⟨0,by change 0 < z.1.count; omega⟩⟩⟩

theorem single_index_zero {A : Type*} (z : A) (i : Fin [z].length) : i = 0 := by
  apply Fin.ext
  have h := i.isLt
  change i.val < 1 at h
  change i.val = 0
  omega

theorem single_copies_sum (z : BlockMultiplicity × Projection) (h : z.1.count = 1)
    (f : SingleCopies z → ℕ) (r : ℕ) (eq : ∀ i, f i = r) : (∑ i, f i) = r := by
  simp_rw [eq]
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  have e (i : Fin [z].length) : ([z].get i).1.count = 1 := by rw [single_index_zero z i]; exact h
  simp only [e,Nat.one_mul]
  change (∑ _ : Fin 1, r) = r
  simp

theorem single_copies_subsingleton (z : BlockMultiplicity × Projection)
    (h : z.1.count = 1) : Subsingleton (SingleCopies z) := by
  constructor
  intro i j
  rcases i with ⟨i,ii⟩
  rcases j with ⟨j,jj⟩
  obtain rfl := single_index_zero z i
  obtain rfl := single_index_zero z j
  congr 1
  apply Fin.ext
  have hi := ii.isLt
  have hj := jj.isLt
  change ii.val < z.1.count at hi
  change jj.val < z.1.count at hj
  omega

def complementaryCommonCheck (s : MixedState) (step : InternalStep)
    (right : RightSystem) (p q : PlanLiteral) : Bool :=
  match s.projections with
  | some [z] =>
    let u := z.1.block.shape.planes
    let m := s.degree+1
    let a := s.tangents-step.insideTangents
    let c := step.insideTangents
    let b := s.cones-step.insideCones
    decide (2 ≤ s.degree ∧ s.height = 3 ∧ s.tag = .tangent ∧ s.dual = true ∧
      (z.1.block = .four ∧ 4 ≤ s.degree ∨ z.1.block = .multi u ∧ 3 ≤ u) ∧ z.1.count = 1) &&
      singleCommonPlanCheck p q u m a c b false &&
      decide (p.spec.nominal+step.insideCones = right.nominal)
  | _ => false

set_option maxHeartbeats 1300000 in
theorem complementary_common_sound {K : Type u} [Field K] [CharZero K]
    {s child : MixedState} {step : InternalStep} {right : RightSystem} {p q : PlanLiteral}
    (hs : s.correlatedSupported = true) (core : step.checkCore s = some (child,right))
    (ok : complementaryCommonCheck s step right p q = true)
    (initial : OrdinaryCubicIndependent K q.spec.n q.spec.a q.spec.c q.spec.b)
    (left : CorrelatedAchieves K child) : CorrelatedAchieves K s := by
  cases hp : s.projections with
  | none => simp [complementaryCommonCheck,hp] at ok
  | some ps =>
    rcases ps with _ | ⟨z,rest⟩
    · simp [complementaryCommonCheck,hp] at ok
    cases rest with
    | cons => simp [complementaryCommonCheck,hp] at ok
    | nil =>
      simp only [complementaryCommonCheck,hp,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨⟨⟨hq,hh,ht,hd,hl,hcount⟩,check⟩,budget⟩ := ok
      obtain ⟨degree,height,a,b,bs,t,d,e⟩ := s
      dsimp only at hq hh ht hd
      subst height t d
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hq
      simp only [Nat.add_comm 2 k] at hs hp core ⊢
      let u := z.1.block.shape.planes
      change singleCommonPlanCheck p q u ((2+k)+1)
        (a-step.insideTangents) step.insideTangents (b-step.insideCones) false = true at check
      rw [show (2+k)+1 = k+3 by omega] at check
      have details := check
      simp only [singleCommonPlanCheck,decide_eq_true_eq] at details
      obtain ⟨_,_,_,_,_,_,_,_,span,room,_,spec,_,_,_,_,_,_,_⟩ := details
      have nominal : p.spec.nominal = u*(3*(k+4)-8)-loss u+
          ordinaryCubicNominal (k+4) (a-step.insideTangents) step.insideTangents (b-step.insideCones) := by
        rw [spec,singleCommonSpec_nominal]
      have hsum : (∑ _ : SingleCopies z, (u*(3*(k+4)-8)-loss u)) = u*(3*(k+4)-8)-loss u :=
        single_copies_sum z hcount _ _ fun _ => rfl
      have positive : 1 ≤ u := by
        rcases hl with ⟨four,_⟩ | ⟨_,hv⟩
        · change 1 ≤ z.1.block.shape.planes
          rw [four]
          decide
        · exact le_trans (by decide : 1 ≤ 3) hv
      rcases hl with ⟨four,hdegree⟩ | ⟨multi,hv⟩
      · have size_eq : u = 2 := by change z.1.block.shape.planes = 2; rw [four]; rfl
        apply sound_complementary_tangent_with hs hp core (fun _ => u)
          (fun _ => positive) _ _ _ left
        · rw [hsum,← nominal]
          exact budget
        · intro i
          obtain rfl := single_index_zero z i
          change 4 ≤ 2+k at hdegree
          exact complementary_four_model_of_projection (finrank_coord K _) (by omega) _ _ four
            (MixedState.projections_mem hp (by simp)) u size_eq positive
        · intro Q model
          let := single_copies_subsingleton z hcount
          let := single_copy_nonempty z hcount
          let j : SingleCopies z := Classical.choice inferInstance
          have actual := single_common_plan_sound positive check initial (Q j) (model j)
          refine ⟨fun _ => LinearEquiv.refl K _, ?_⟩
          rw [hsum,← nominal]
          have eq : orbitSum Q (fun _ => LinearEquiv.refl K _) = Q j := by
            simp only [orbitSum,LinearEquiv.refl_toLinearMap,exteriorPower.map_id,Submodule.map_id]
            simp_rw [show ∀ i, Q i = Q j from fun i => congrArg Q (Subsingleton.elim i j),iSup_const]
          rwa [eq]
      · apply sound_reverse_tangent_with hs hp core (fun _ => u)
          (fun i => by rw [single_index_zero z i]; exact multi)
          (fun _ => hv) (fun _ => by omega) _ _ left
        · rw [hsum,← nominal]
          exact budget
        · intro Q model
          let := single_copies_subsingleton z hcount
          let := single_copy_nonempty z hcount
          let j : SingleCopies z := Classical.choice inferInstance
          have actual := single_common_plan_sound (le_trans (by decide : 1 ≤ 3) hv) check initial
            (Q j) (model j)
          refine ⟨fun _ => LinearEquiv.refl K _, ?_⟩
          rw [hsum,← nominal]
          have eq : orbitSum Q (fun _ => LinearEquiv.refl K _) = Q j := by
            simp only [orbitSum,LinearEquiv.refl_toLinearMap,exteriorPower.map_id,Submodule.map_id]
            simp_rw [show ∀ i, Q i = Q j from fun i => congrArg Q (Subsingleton.elim i j),iSup_const]
          rwa [eq]

def directCommonCheck (s : MixedState) (step : InternalStep)
    (right : RightSystem) (p q : PlanLiteral) : Bool :=
  match s.projections with
  | some [z] =>
    let u := z.1.block.shape.planes
    let m := 2+s.height
    let a := s.tangents-step.insideTangents
    let c := s.cones-step.insideCones
    let b := step.insideTangents
    decide (s.degree = 4 ∧ s.tag = .tangent ∧ s.dual = true ∧
      z.1.block = .reverseMulti u ∧ z.1.count = 1 ∧ 3 ≤ u ∧ 2*u-2 ≤ s.height) &&
      singleCommonPlanCheck p q u m a c b true &&
      decide (p.spec.nominal+step.insideCones = right.nominal)
  | _ => false

set_option maxHeartbeats 1300000 in
theorem direct_common_sound {K : Type u} [Field K] [CharZero K]
    {s child : MixedState} {step : InternalStep} {right : RightSystem} {p q : PlanLiteral}
    (hs : s.correlatedSupported = true) (core : step.checkCore s = some (child,right))
    (ok : directCommonCheck s step right p q = true)
    (initial : OrdinaryCubicIndependent K q.spec.n q.spec.a q.spec.c q.spec.b)
    (left : CorrelatedAchieves K child) : CorrelatedAchieves K s := by
  cases hp : s.projections with
  | none => simp [directCommonCheck,hp] at ok
  | some ps =>
    rcases ps with _ | ⟨z,rest⟩
    · simp [directCommonCheck,hp] at ok
    cases rest with
    | cons => simp [directCommonCheck,hp] at ok
    | nil =>
      simp only [directCommonCheck,hp,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨⟨⟨hq,ht,hd,hl,hcount,hv,room⟩,check⟩,budget⟩ := ok
      obtain ⟨degree,h,a,b,bs,t,d,e⟩ := s
      dsimp only at hq ht hd
      subst degree t d
      let H := Coord K (3+h)
      let u := z.1.block.shape.planes
      change 3 ≤ u at hv
      change 2*u-2 ≤ h at room
      have hv' : 1 ≤ u := le_trans (by decide : 1 ≤ 3) hv
      have hn : finrank K H = 3+h := finrank_coord K _
      obtain ⟨_,_,_,_,_,_,hh,_,_,_,_,_,_⟩ := step.core_facts core
      have hh' : 3 ≤ h := hh
      have loss_le : loss u ≤ u*(3*h+1) := by
        unfold loss
        rw [Nat.mul_assoc,Nat.mul_left_comm 2]
        apply Nat.mul_le_mul_left
        omega
      have eq : localProjection 4 h .tangent true (.reverseMulti u) =
          some ⟨u*(4*h+1)-loss u,u*h,u*(3*h+1)-loss u,true⟩ := by
        simp [localProjection,LocalBlock.shape,LocalBlock.valid,tangentSize,loss]
        exact ⟨⟨by omega,by omega⟩,⟨by omega,loss_le⟩⟩
      have model (l : LocalBlock) (r : Projection) (hel : l = .reverseMulti u)
          (hep : localProjection 4 h .tangent true l = some r) :
          ∃ M : SplitModel K H _ _
            (correlatedTemplateAt K 4 h .tangent true l)
            (correlatedTemplateAt K 4 (h-1) .cone true l) r.right r.continues,
            ∀ m, 2*u+1+m = 3+h → OrbitRelated
              (cubicGroup (H := Fin m → K) (markedTangentPlanes K hv')) M.right := by
        subst l
        rw [eq] at hep
        obtain rfl := Option.some.inj hep
        exact directReverseTangent_model hv room (by omega) hn
      have models (i : Fin [z].length) := by
        suffices r : ∃ M : SplitModel K H _ _
            (correlatedTemplateAt K 4 h .tangent true ([z].get i).1.block)
            (correlatedTemplateAt K 4 (h-1) .cone true ([z].get i).1.block)
            ([z].get i).2.right ([z].get i).2.continues,
            ∀ m, 2*u+1+m = 3+h → OrbitRelated
              (cubicGroup (H := Fin m → K) (markedTangentPlanes K hv')) M.right from r
        obtain rfl := single_index_zero z i
        exact model z.1.block z.2 hl (MixedState.projections_mem hp (by simp))
      choose M hM using models
      apply sound_direct_cubic_model hs hp core M budget _ left
      let := single_copies_subsingleton z hcount
      let := single_copy_nonempty z hcount
      let j : SingleCopies z := Classical.choice inferInstance
      let Q (i : SingleCopies z) := (M i.1).right
      have result := single_common_plan_sound hv' check initial (Q j)
        (fun m hm => hM j.1 m (by change 2*u+1+m = 2+h+1 at hm; omega))
      refine ⟨fun _ => LinearEquiv.refl K _, ?_⟩
      change CubicMixedRank (orbitSum Q _) _ _ _ _
      have eq : orbitSum Q (fun _ => LinearEquiv.refl K _) = Q j := by
        simp only [orbitSum,LinearEquiv.refl_toLinearMap,exteriorPower.map_id,Submodule.map_id]
        simp_rw [show ∀ i, Q i = Q j from fun i => congrArg Q (Subsingleton.elim i j),iSup_const]
      rwa [eq]

/-- Reclassify the sole marked transverse tangent as an ordinary tangent. -/
theorem forget_single_common_mark {K : Type u} [Field K]
    {m a c b r : ℕ} (hm : 2 ≤ m)
    (w : CubicMixedRank (transverseTangentGroup (coordinatePairPlanes K (s := 1) hm))
      a c b r) :
    CubicMixedRank (⊥ : Submodule K (⋀[K]^3 (Fin (m+1) → K))) (a+1) c b r := by
  let H := (Fin m → K) × K
  let P := outside (coordinatePairPlanes K (s := 1) hm 0) 0
  have hp : finrank K P = 3 := by
    change finrank K (outside (coordinatePairPlanes K (s := 1) hm 0) 0) = 3
    rw [finrank_outside,(coordinatePairPlanes_dims K hm).1]
  have marked : transverseTangentGroup (coordinatePairPlanes K (s := 1) hm) = wedgePiece P 2 := by
    simp [transverseTangentGroup,P]
  rw [marked] at w
  obtain ⟨T,C,B,hT,hC,hB,hr⟩ := (cubicMixedRank_iff_planes_with_background _).mp w
  let T' : Fin (a+1) → Submodule K H := Fin.addCases T (fun _ => P)
  have he : (⨆ i, wedgePiece (T' i) 2) = (⨆ i, wedgePiece (T i) 2) ⊔ wedgePiece P 2 := by
    apply le_antisymm
    · apply iSup_le
      intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa [T'] using (le_sup_of_le_left (le_iSup (fun j => wedgePiece (T j) 2) j))
      · simp [T']
    · apply sup_le
      · apply iSup_le
        intro i
        simpa [T'] using (le_iSup (fun j => wedgePiece (T' j) 2) (i.castAdd 1))
      · simpa [T'] using (le_iSup (fun j => wedgePiece (T' j) 2) ((0 : Fin 1).natAdd a))
  have w' : CubicMixedRank (⊥ : Submodule K (⋀[K]^3 H)) (a+1) c b r := by
    refine (cubicMixedRank_iff_planes).mpr ⟨T',C,B,?_,hC,hB,?_⟩
    · intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [show T' (j.castAdd 1) = T j from Fin.addCases_left ..]
        exact hT j
      · rw [show T' (j.natAdd a) = P from Fin.addCases_right ..]
        exact hp
    · rw [he]
      have reorder (X Y Z W : Submodule K (⋀[K]^3 H)) :
          ((X ⊔ Y) ⊔ Z) ⊔ W = Y ⊔ ((X ⊔ Z) ⊔ W) := by ac_rfl
      rwa [reorder]
  let e : H ≃ₗ[K] (Fin (m+1) → K) := LinearEquiv.ofFinrankEq _ _
    (by rw [Module.finrank_prod,finrank_coord,Module.finrank_self,finrank_coord])
  simpa only [Submodule.map_bot] using w'.map_equiv e

def virtualCommonPlanCheck (p q : PlanLiteral) (m a c b : ℕ) : Bool :=
  let v := m-2
  let L := ordinaryCubicNominal m a (1+c) (b-p.x)+p.x
  let R := Nat.fast_choose m 2-Nat.fast_choose v 2+(3*(a+p.x)+c)
  decide (p.rule = .virtual ∧ p.seed = none ∧ p.removed = 1 ∧ p.allocation = [] ∧
    0 < p.x ∧ p.x ≤ b ∧ 6 ≤ m ∧ 3 ≤ v ∧ v ≠ 4 ∧
    p.spec = ⟨m+1,a+1,c,b,[]⟩ ∧ q.spec = ⟨m,a,1+c,b-p.x,[]⟩ ∧
    p.quotient = v ∧ p.leftRank = L ∧ p.rightRank = R ∧
    L ≤ Nat.fast_choose m 3 ∧ 3*(a+p.x)+c ≤ Nat.fast_choose v 2 ∧
    L+R = ordinaryCubicNominal (m+1) (a+1) c b)

theorem virtual_common_plan_sound {K : Type u} [Field K] [CharZero K]
    {p q : PlanLiteral} {m a c b : ℕ}
    (ok : virtualCommonPlanCheck p q m a c b = true)
    (initial : OrdinaryCubicIndependent K q.spec.n q.spec.a q.spec.c q.spec.b) :
    OrdinaryCubicIndependent K (m+1) (a+1) c b := by
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  simp only [virtualCommonPlanCheck,decide_eq_true_eq,← Nat.choose_eq_fast_choose] at ok
  obtain ⟨_,_,_,_,_,hx,hm,hq,hne,_,eq,_,_,_,cap,square,rank⟩ := ok
  rw [eq] at initial
  have result := coordinate_common_line_of_child (K := K) (s := 1) hm
    (by omega) hq hne square cap initial
  rw [Nat.sub_add_cancel hx,rank] at result
  exact forget_single_common_mark (by omega) result

def virtualCommonCheck (s : MixedState) (step : InternalStep)
    (right : RightSystem) (p q : PlanLiteral) : Bool :=
  match internalCubicSpec s step with
  | none => false
  | some spec =>
    decide (s.blocks = [] ∧ (s.degree = 4 ∨ s.height = 3) ∧
      0 < spec.n ∧ 0 < spec.a ∧ p.spec = spec ∧
      ordinaryCubicNominal spec.n spec.a spec.c spec.b+step.insideCones = right.nominal) &&
      virtualCommonPlanCheck p q (spec.n-1) (spec.a-1) spec.c spec.b

theorem virtual_common_sound {K : Type u} [Field K] [CharZero K]
    {s child : MixedState} {step : InternalStep} {right : RightSystem} {p q : PlanLiteral}
    (core : step.checkCore s = some (child,right))
    (ok : virtualCommonCheck s step right p q = true)
    (initial : OrdinaryCubicIndependent K q.spec.n q.spec.a q.spec.c q.spec.b)
    (left : CorrelatedAchieves K child) : CorrelatedAchieves K s := by
  cases hspec : internalCubicSpec s step with
  | none => simp [virtualCommonCheck,hspec] at ok
  | some spec =>
    simp only [virtualCommonCheck,hspec,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨hb,hscope,hn,ha,_,budget⟩,ok⟩ := ok
    have result := virtual_common_plan_sound ok initial
    rw [Nat.sub_add_cancel (by omega : 1 ≤ spec.n),Nat.sub_add_cancel (by omega : 1 ≤ spec.a)] at result
    by_cases hd : s.degree = 4
    · have eq := Option.some.inj (by simpa [internalCubicSpec,hb,hd] using hspec :
        some (⟨s.degree+s.height-1,s.tangents-step.insideTangents,
          s.cones-step.insideCones,step.insideTangents,[]⟩ : CubicSpecLiteral) = some spec)
      rw [← eq] at result budget
      exact ordinary_core_of_cubic hb core (Or.inl hd) budget (by rw [ite_eq_left hd]; exact result) left
    · have hh := hscope.resolve_left hd
      have eq := Option.some.inj (by simpa [internalCubicSpec,hb,hd,hh] using hspec :
        some (⟨s.degree+s.height-1,s.tangents-step.insideTangents,
          step.insideTangents,s.cones-step.insideCones,[]⟩ : CubicSpecLiteral) = some spec)
      rw [← eq] at result budget
      exact ordinary_core_of_cubic hb core (Or.inr hh) budget (by rw [ite_eq_right hd]; exact result) left

def singleCommonOverride (ps : Array PlanLiteral) (eligible : ℕ → Bool) :
    OrdinaryArchive.ExtraOverride :=
  fun s step right link => !link.paired && (ps[link.plan]?).any fun p =>
    p.child.any fun i => i < link.plan && eligible i &&
      (ps[i]?).any (fun q => (complementaryCommonCheck s step right p q || directCommonCheck s step right p q) ||
        virtualCommonCheck s step right p q)

theorem single_common_override_sound {K : Type u} [Field K] [CharZero K]
    (ps : Array PlanLiteral) {eligible : ℕ → Bool}
    (plans : ∀ i, eligible i = true → OrdinaryCubicIndependent K ps[i]!.spec.n
      ps[i]!.spec.a ps[i]!.spec.c ps[i]!.spec.b)
    {s child : MixedState} {step : InternalStep} {right : RightSystem} {link : PlanLink}
    (hs : s.correlatedSupported = true) (core : step.checkCore s = some (child,right))
    (ok : singleCommonOverride ps eligible s step right link = true)
    (left : CorrelatedAchieves K child) : CorrelatedAchieves K s := by
  have check := (Bool.and_eq_true_iff.mp ok).2
  cases hp : ps[link.plan]? with
  | none => simp [hp] at check
  | some p =>
    cases hi : p.child with
    | none => simp [hp,hi] at check
    | some i =>
      cases hq : ps[i]? with
      | none => simp [hp,hi,hq] at check
      | some q =>
        simp only [hp,hi,hq,Option.any,Bool.and_eq_true] at check
        have eq : ps[i]! = q := by simp [getElem!_def,hq]
        have initial := plans i check.1.2
        rw [eq] at initial
        rcases Bool.or_eq_true_iff.mp check.2 with hel | hel
        · rcases Bool.or_eq_true_iff.mp hel with comp | direct
          · exact complementary_common_sound hs core comp initial left
          · exact direct_common_sound hs core direct initial left
        · exact virtual_common_sound core hel initial left

end
end BDD.GeneralDegree.CubicAlternative
