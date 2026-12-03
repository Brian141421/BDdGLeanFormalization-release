module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.RetainedPeel
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.InternalOrbitPlan
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.SingleCommonReplay
import BDdGLeanFormalization.GeneralDegree.CubicAlternative.MarkedRight
import Mathlib.Tactic

open PolynomialRank.Families Module exteriorPower exteriorPower.Hyperplane ExteriorSquare

namespace BDD.GeneralDegree.CubicAlternative

open ExteriorOrbit UnitTransfer SmallBlocks PacketData FixedRectangular Multiway

@[expose] public section

universe u

/-- Put a supported cubic block in a hyperplane while retaining its full rank.
The induced block is the comap through the injective exterior inclusion. -/
theorem supported_local_hyperplane {K H V : Type u} [Field K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (dim : finrank K V = finrank K H + 1)
    (Q : Submodule K (⋀[K]^3 V)) (S : Submodule K V)
    (room : finrank K S ≤ finrank K H) (support : Q ≤ powerPiece S 3) :
    ∃ P : Submodule K (⋀[K]^3 H), finrank K P = finrank K Q ∧
      OrbitRelated Q ((P.prod (⊥ : Submodule K (⋀[K]^2 H))).map (join 2)) := by
  let f := LinearMap.inl K H K
  let e : V ≃ₗ[K] (H × K) := LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_prod,Module.finrank_self,dim])
  obtain ⟨W,hW⟩ := plane_of_dimension (K := K) (H := H) (finrank K S) room
  have dimension : finrank K (S.map e.toLinearMap) = finrank K (W.map f) := by
    rw [e.finrank_map_eq,← (Submodule.equivMapOfInjective f LinearMap.inl_injective W).finrank_eq,hW]
  obtain ⟨g,hg⟩ := exists_equiv_map_plane (S.map e.toLinearMap) (W.map f) dimension
  let d := e.trans g
  let R := Q.map (exteriorPower.map 3 d.toLinearMap)
  have incl : R ≤ (exteriorPower.map 3 f).range := by
    have le := Submodule.map_mono (f := exteriorPower.map 3 d.toLinearMap) support
    rw [powerPiece_map_linear,show S.map d.toLinearMap = W.map f from by
      rw [← Submodule.map_comp] at hg
      exact hg,← powerPiece_map_linear] at le
    exact le.trans (fun _ hx => Submodule.mem_map.mp hx |>.imp fun _ h => h.2)
  let P := R.comap (exteriorPower.map 3 f)
  have image : P.map (exteriorPower.map 3 f) = R := by
    rw [Submodule.map_comap_eq,inf_eq_right.mpr incl]
  have hf : Function.Injective (exteriorPower.map 3 f) :=
    exteriorPower.map_injective (f := f) (LinearMap.fst K H K) (by ext x; rfl)
  have rank : finrank K P = finrank K Q := by
    rw [(Submodule.equivMapOfInjective _ hf P).finrank_eq,
      image,show finrank K R = finrank K Q from (extEquiv 3 d).finrank_map_eq Q]
  refine ⟨P,rank,d,?_⟩
  have hjoin : (join (H := H) 2).comp (LinearMap.inl K (⋀[K]^3 H) (⋀[K]^2 H)) =
      exteriorPower.map 3 f := by simp [join,f]
  change R = _
  rw [← Submodule.map_inl,← Submodule.map_comp,hjoin,image]

/-- A supported marked block has zero square trace in the retained peel. -/
theorem supported_local_peel {K H V : Type u} [Field K] [Infinite K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {a c b x l : ℕ} (hm : 5 ≤ finrank K H)
    (Q : Submodule K (⋀[K]^3 V)) (P : Submodule K (⋀[K]^3 H))
    (hQ : OrbitRelated Q ((P.prod (⊥ : Submodule K (⋀[K]^2 H))).map (join 2)))
    (hL : l+x ≤ (finrank K H).choose 3)
    (hR : 3*(a+x)+c ≤ (finrank K H).choose 2)
    (child : CubicMixedRank P a c b l) :
    CubicMixedRank Q a c (b+x) (l+x+(3*(a+x)+c)) := by
  obtain ⟨T,C,dim,rank⟩ := square_planes_with_radials (K := K) hm hR
  have w := retained_cubic_peel (r := 3*(a+x)+c) (by omega) P ⊥ hL child
    ⟨T,C,LinearEquiv.refl K H,dim,by
      rw [show moved (⊥ : Submodule K (⋀[K]^2 H)) (LinearEquiv.refl K H) = ⊥ from Submodule.map_bot _,sup_bot_eq]
      exact rank⟩
  obtain ⟨e,he⟩ := hQ.symm
  have w' := w.map_equiv e
  rwa [he] at w'

open PolynomialRank.Families in
set_option maxHeartbeats 600000 in
/-- Interpret a checked direct cubic plan with one actual marked subspace.
The type of the subspace carries no coordinate or orbit assumption. -/
theorem cubic_background_of_orbit_plan {K H : Type u} [Field K] [Infinite K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H] {h t c b r : ℕ}
    (hn : finrank K H = 3+h) (hh : 3 ≤ h)
    (Q : Submodule K (⋀[K]^3 H)) (z : BlockMultiplicity × Projection)
    (copies : z.1.count = 1) (rank : finrank K Q = z.2.right)
    (initial : OrdinaryCubicIndependent K (3+h) t 0 0)
    {ops : List (InternalOrbitLabel [z] × ℕ)}
    (plan : orbitExtensionPlan (internalOrbitDims 4 h [z]) (Nat.fast_choose (3+h) 3)
      (Sum.elim (Pi.single .tangent t) (fun _ => 0)) (t*(3*(3+h)-8)) ops =
      some (internalOrbitCounts t b c [z],r)) :
    CubicMixedRank Q t c b (min ((3+h).choose 3) r) := by
  have family := cubic_family_of_orbit_plan hn hh [z] (fun _ => Q)
    (fun i => by obtain rfl := single_index_zero z i; exact rank) initial plan
  obtain ⟨g,hg⟩ := family
  let G := Σ i : Fin [z].length, Fin ([z].get i).1.count
  let _ := single_copy_nonempty z copies
  let _ := single_copies_subsingleton z copies
  let j : G := Classical.choice inferInstance
  have he : orbitSum (fun _ : G => Q) g = moved Q (g j) := by
    unfold orbitSum
    simp_rw [show ∀ i : G, i = j from fun _ => Subsingleton.elim _ _,iSup_const]
  rw [he] at hg
  have result := hg.map_equiv (g j).symm
  have eq : (moved Q (g j)).map (exteriorPower.map 3 (g j).symm.toLinearMap) = Q := by
    rw [moved,← Submodule.map_comp,← exteriorPower.map_comp,LinearEquiv.symm_comp,
      exteriorPower.map_id,Submodule.map_id]
  rwa [eq] at result

private theorem powerPiece_mono {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    {A S : Submodule K V} (h : A ≤ S) (p : ℕ) : powerPiece A p ≤ powerPiece S p := by
  rw [powerPiece_eq_range,powerPiece_eq_range]
  let inc : ↥A →ₗ[K] ↥S := Submodule.inclusion h
  have eq : exteriorPower.map p A.subtype =
      (exteriorPower.map p S.subtype).comp (exteriorPower.map (R := K) p inc) :=
    exteriorPower.map_comp (n := p) inc S.subtype
  rw [eq]
  exact LinearMap.range_comp_le_range _ _

set_option maxHeartbeats 600000 in
/-- Dualize the actual cone sum and bound the dimension of the support
by the total dimension of its annihilator planes. -/
theorem dual_cone_cube_support {K H : Type u} [Field K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H] {k s : ℕ}
    (vol : (⋀[K]^(finrank K H) H) ≃ₗ[K] K) (hn : (k+1)+3 = finrank K H)
    (W : Fin s → Submodule K H) (wd : ∀ i, finrank K (W i) = k) :
    ∃ S : Submodule K (Dual K H), finrank K S ≤ 4*s ∧
      (⨆ i, wedgePiece (W i) k).map (complementDuality vol hn).toLinearMap ≤ powerPiece S 3 := by
  let A (i : Fin s) := (W i).dualAnnihilator
  let S := ⨆ i, A i
  have dimension (i : Fin s) : finrank K (A i) = 4 := by
    have d := Subspace.finrank_add_finrank_dualAnnihilator_eq (W i)
    rw [wd] at d
    change k + finrank K (A i) = _ at d
    omega
  refine ⟨S,by simpa only [Nat.mul_comm s 4] using finrank_fin_iSup_le A (fun i => (dimension i).le),?_⟩
  rw [Submodule.map_iSup]
  simp_rw [fun i => map_cone_complementDuality vol hn (W i) (wd i)]
  exact iSup_le fun i => powerPiece_mono (le_iSup A i) 3

set_option maxHeartbeats 850000 in
/-- The actual complementary FOUR cone has a supported local cubic right
space, computed with both annihilator planes of its split model. -/
theorem complementary_four_cone_model {K H : Type u} [Field K] [CharZero K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H] {b : ℕ}
    (hn : finrank K H = (2+b)+4) :
    ∃ (M : SplitModel K H _ _
      (correlatedTemplateAt K ((2+b)+2) 3 .cone true .four)
      (correlatedTemplateAt K ((2+b)+2) 2 .cone true .four) 8 false)
      (W : Fin 2 → Submodule K H),
      (∀ i, finrank K (W i) = 2+b) ∧ M.right = (⨆ i, wedgePiece (W i) (2+b)) := by
  let S := four K
  let U := Coordinates K (Ax 2 → K) (2+b)
  let E := S.extended 2 b
  let N := S.dualCone_split (W := Coord K ((2+b)+2+2)) 2 b
  have hd : finrank K U = (2+b)+4 := by
    have d := E.ambient
    change finrank K U = _ at d
    omega
  let e : Dual K U ≃ₗ[K] H :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Subspace.dual_finrank_eq,hd,hn])
  let B := N.place e
  have parent : S.dualConeTemplate (q := (2+b)+2) (h := 3) (by omega) (by decide) =
      correlatedTemplateAt K ((2+b)+2) 3 .cone true .four := by
    simp [correlatedTemplateAt,fixedTemplateAt,Configuration.template,S,
      show 4 ≤ (2+b)+2 by omega]
  let M : SplitModel K H _ _ (correlatedTemplateAt K ((2+b)+2) 3 .cone true .four)
      (correlatedTemplateAt K ((2+b)+2) 2 .cone true .four) 8 false :=
    ⟨B.left,B.right,parent ▸ B.parentOrbit,B.right_dim,by simp⟩
  let W (i : Fin 2) := (E.planes i).dualAnnihilator.map e.toLinearMap
  have wd (i : Fin 2) : finrank K (W i) = 2+b := by
    have d := Subspace.finrank_add_finrank_dualAnnihilator_eq (E.planes i)
    change _ + _ = finrank K U at d
    rw [hd,E.plane_dim i] at d
    have dk : finrank K (E.planes i).dualAnnihilator = 2+b := by omega
    exact (e.finrank_map_eq _).trans dk
  refine ⟨M,W,wd,?_⟩
  change (⨆ i : Fin 2, wedgePiece (E.planes i).dualAnnihilator (2+b)).map _ = _
  rw [Submodule.map_iSup]
  exact iSup_congr fun i => RankCertificate.map_wedgePiece_equiv _ _ _

set_option maxHeartbeats 600000 in
theorem complementary_multi_cone_model {K H : Type u} [Field K] [CharZero K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H] {s k : ℕ}
    (hs : 3 ≤ s) (room : 2*s-2 ≤ k) (hn : finrank K H = k+4) :
    ∃ (M : SplitModel K H _ _
      (correlatedTemplateAt K (k+2) 3 .cone true (.multi s))
      (correlatedTemplateAt K (k+2) 2 .cone true (.multi s)) (s*4) false)
      (W : Fin s → Submodule K H),
      (∀ i, finrank K (W i) = k) ∧ M.right = (⨆ i, wedgePiece (W i) k) := by
  let t := s*2-3
  obtain ⟨a,ha⟩ : ∃ a, k = t+a+1 := ⟨k-(t+1),by dsimp [t]; omega⟩
  subst k
  let R := reverseTuple K (by omega : 2 ≤ s)
  let E := (R.common a).withComplement 2
  let N := R.coneSplit (W := Coord K ((t+a+1)+2+2)) a 2 3 rfl
  let f : _ ≃ₗ[K] H :=
    LinearEquiv.ofFinrankEq _ _ (by rw [E.ambient,hn])
  let B := N.place f
  have parent : R.coneTemplate (q := (t+a+1)+2) (h := 3) (by omega) (by decide) =
      correlatedTemplateAt K ((t+a+1)+2) 3 .cone true (.multi s) := by
    have ht : t+2 ≤ t+a+1+2 := by omega
    simp [correlatedTemplateAt,reverseTemplateAt,hs,ht,R,t]
  let M : SplitModel K H _ _ (correlatedTemplateAt K ((t+a+1)+2) 3 .cone true (.multi s))
      (correlatedTemplateAt K ((t+a+1)+2) 2 .cone true (.multi s)) (s*4) false :=
    ⟨B.left,B.right,parent ▸ B.parentOrbit,B.right_dim,by simp⟩
  let W (i : Fin s) := (E.planes i).map f.toLinearMap
  have wd (i : Fin s) : finrank K (W i) = t+a+1 := (f.finrank_map_eq _).trans (E.plane_dim i)
  refine ⟨M,W,wd,?_⟩
  change (⨆ i : Fin s, wedgePiece (E.planes i) (t+a+1)).map _ = _
  rw [Submodule.map_iSup]
  exact iSup_congr fun i => RankCertificate.map_wedgePiece_equiv _ _ _

def supportedLocalPlanCheck (s : MixedState) (step : InternalStep)
    (right : RightSystem) (p q : PlanLiteral) (z : BlockMultiplicity × Projection) : Bool :=
  let n := s.degree+2
  let m := n-1
  let a := s.tangents-step.insideTangents
  let c := step.insideTangents
  let b := s.cones-step.insideCones
  let L := q.spec.nominal+p.x
  let R := 3*(a+p.x)+c
  let u := z.1.block.shape.planes
  decide (s.height = 3 ∧ s.tag = .cone ∧ s.dual = true ∧
    (z.1.block = .four ∨ z.1.block = .multi u ∧ 3 ≤ u ∧ 2*u ≤ s.degree) ∧
    z.1.count = 1 ∧ z.2.right = 4*u ∧ 4*u ≤ m ∧ 10 ≤ m ∧
    internalCubicSpec s step = some p.spec ∧ p.rule = .peel ∧ p.seed = none ∧
    p.allocation = [] ∧ 0 < p.x ∧ p.x ≤ b ∧
    q.spec = ⟨m,a,c,b-p.x,p.spec.groups⟩ ∧ q.rule = .orbitExtension ∧
    q.seed = none ∧ q.child = none ∧ q.H = m ∧ q.t = a ∧
    a*(3*m-8) ≤ Nat.fast_choose m 3 ∧ p.leftRank = L ∧ p.rightRank = R ∧
    L ≤ Nat.fast_choose m 3 ∧ R ≤ Nat.fast_choose m 2 ∧ L+R = p.spec.nominal ∧
    p.spec.nominal+step.insideCones = right.nominal) &&
    (internalPlanOps [z] true q.extension).any fun ops =>
      decide (orbitExtensionPlan (internalOrbitDims 4 (m-3) [z]) (Nat.fast_choose m 3)
        (Sum.elim (Pi.single .tangent a) (fun _ => 0)) (a*(3*m-8)) ops =
        some (internalOrbitCounts a (b-p.x) c [z],q.spec.nominal))

set_option maxHeartbeats 1300000 in
theorem supported_local_plan_sound {K : Type u} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) {s child : MixedState} {step : InternalStep}
    {right : RightSystem} {p q : PlanLiteral} {z : BlockMultiplicity × Projection}
    (hs : s.correlatedSupported = true) (hp : s.projections = some [z])
    (core : step.checkCore s = some (child,right))
    (ok : supportedLocalPlanCheck s step right p q z = true)
    (left : CorrelatedAchieves K child) : CorrelatedAchieves K s := by
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  cases ho : internalPlanOps [z] true q.extension with
  | none => simp [supportedLocalPlanCheck,ho] at ok
  | some ops =>
    simp only [supportedLocalPlanCheck,ho,Option.any,Bool.and_eq_true,decide_eq_true_eq,
      ← Nat.choose_eq_fast_choose] at ok
    obtain ⟨⟨hh,ht,hd,labels,count,_,supportRoom,large,_,_,_,_,_,hx,_,_,_,_,_,_,prefixOK,_,_,cap,square,
      total,budget⟩,plan⟩ := ok
    obtain ⟨degree,h,a,b,bs,t,d,e⟩ := s
    dsimp only at hh ht hd large
    subst h t d
    obtain ⟨k,rfl⟩ : ∃ k, degree = k+2 := ⟨degree-2,by omega⟩
    let H := Coord K (k+4)
    have hn : finrank K H = k+4 := finrank_coord K _
    let A := a-step.insideTangents
    let C := step.insideTangents
    let B := b-step.insideCones
    let m := k+3
    let L := Coord K m
    have dm : finrank K L = m := finrank_coord K _
    have room : 10 ≤ m := by dsimp [m]; omega
    let u := z.1.block.shape.planes
    have info (size : ℕ) (block : LocalBlock) (projection : Projection)
        (hb : block = .four ∧ size = 2 ∨ block = .multi size ∧ 3 ≤ size ∧ 2*size ≤ k+2)
        (pr : localProjection (k+2) 3 .cone true block = some projection) :
        ∃ (M : SplitModel K H _ _ (correlatedTemplateAt K (k+2) 3 .cone true block)
          (correlatedTemplateAt K (k+2) 2 .cone true block) projection.right projection.continues)
          (W : Fin size → Submodule K H),
          (∀ i, finrank K (W i) = k) ∧ M.right = (⨆ i, wedgePiece (W i) k) := by
      rcases hb with ⟨rfl,eq⟩ | ⟨rfl,hsize,hfit⟩
      · subst size
        have loc : localProjection (k+2) 3 .cone true .four = some ⟨8,0,8,false⟩ := by
          simp [localProjection,LocalBlock.shape,LocalBlock.valid]
          omega
        rw [loc] at pr
        obtain rfl := Option.some.inj pr
        have model : ∃ (M : SplitModel K H _ _ (correlatedTemplateAt K (k+2) 3 .cone true .four)
            (correlatedTemplateAt K (k+2) 2 .cone true .four) 8 false)
            (W : Fin 2 → Submodule K H),
            (∀ i, finrank K (W i) = k) ∧ M.right = (⨆ i, wedgePiece (W i) k) := by
          obtain ⟨j,hj⟩ : ∃ j, k = 2+j := ⟨k-2,by dsimp [m] at room; omega⟩
          subst k
          exact complementary_four_cone_model hn
        exact model
      · have loc : localProjection (k+2) 3 .cone true (.multi size) = some ⟨size*4,0,size*4,false⟩ := by
          simp [localProjection,LocalBlock.shape,LocalBlock.valid,hsize]
          omega
        rw [loc] at pr
        obtain rfl := Option.some.inj pr
        exact complementary_multi_cone_model hsize (by omega) hn
    have models (i : Fin [z].length) :
        ∃ (M : SplitModel K H _ _ (correlatedTemplateAt K (k+2) 3 .cone true ([z].get i).1.block)
          (correlatedTemplateAt K (k+2) 2 .cone true ([z].get i).1.block)
          ([z].get i).2.right ([z].get i).2.continues)
          (W : Fin u → Submodule K H),
          (∀ j, finrank K (W j) = k) ∧ M.right = (⨆ j, wedgePiece (W j) k) := by
      obtain rfl := single_index_zero z i
      apply info u z.1.block z.2 _ (MixedState.projections_mem hp (by simp))
      rcases labels with four | multi
      · exact Or.inl ⟨four,by change z.1.block.shape.planes = 2; rw [four]; rfl⟩
      · exact Or.inr multi
    choose M W hw hForm using models
    let vol : (⋀[K]^(finrank K H) H) ≃ₗ[K] K :=
      LinearEquiv.ofFinrankEq _ _ (by rw [exteriorPower.finrank_eq,Nat.choose_self,finrank_self])
    have hd : (k+1)+3 = finrank K H := by omega
    let D := complementDuality vol hd
    let R := (M 0).right
    let Q := R.map D.toLinearMap
    have hQ : finrank K Q = z.2.right :=
      (D.finrank_map_eq R).trans (M 0).right_dim
    obtain ⟨S,hS,supp⟩ := dual_cone_cube_support vol hd (W 0) (hw 0)
    have supp' : Q ≤ powerPiece S 3 := by
      change ((M 0).right.map D.toLinearMap) ≤ _
      rwa [hForm]
    have dualdim : finrank K (Dual K H) = finrank K L+1 := by
      rw [Subspace.dual_finrank_eq,hn,dm]
    change 4*u ≤ m at supportRoom
    obtain ⟨P,rP,model⟩ := supported_local_hyperplane dualdim Q S (by omega) supp'
    have hdim : 3+(m-3) = m := by omega
    have prefixRank : OrdinaryCubicIndependent K (3+(m-3)) A 0 0 := by
      rw [hdim]
      apply ordinary_cubic_prefix_of_computations hc room _ (Or.inl rfl)
      simpa [m,A,show k+2+2-1 = k+3 by omega] using prefixOK
    have plan' : orbitExtensionPlan (internalOrbitDims 4 (m-3) [z])
        (Nat.fast_choose (3+(m-3)) 3)
        (Sum.elim (Pi.single .tangent A) (fun _ => 0)) (A*(3*(3+(m-3))-8)) ops =
        some (internalOrbitCounts A (B-p.x) C [z],q.spec.nominal) := by
      simpa only [hdim, m,A,B,C,show k+2+2-1 = k+3 by omega,Nat.choose_eq_fast_choose] using plan
    have child := cubic_background_of_orbit_plan (h := m-3)
      (dm.trans hdim.symm) (by omega) P z count (rP.trans hQ) prefixRank plan'
    rw [hdim,min_eq_right (by
      change q.spec.nominal+p.x ≤ (k+2+2-1).choose 3 at cap
      rw [show k+2+2-1 = m by rfl] at cap
      omega)] at child
    have rank := supported_local_peel (K := K) (H := L) (by omega) Q P model
      (by simpa only [dm,show k+2+2-1 = m by rfl] using cap)
      (by simpa only [dm,show k+2+2-1 = m by rfl] using square) child
    rw [Nat.sub_add_cancel hx, total] at rank
    let G := SingleCopies z
    let := single_copy_nonempty z count
    obtain ⟨X,hX⟩ := plane_of_dimension (K := K) (H := H) (k+2) (by omega)
    obtain ⟨Y,hY⟩ := plane_of_dimension (K := K) (H := H) (k+1) (by omega)
    obtain ⟨Z,hZ⟩ := plane_of_dimension (K := K) (H := H) k (by omega)
    obtain ⟨g,hg⟩ := dual_cubic_right_witness (G := G)
      (a := a) (b := b) (α := step.insideTangents) (β := step.insideCones)
      hn X Y Z hX hY hZ R vol hd rank
    have same (i : G) : (M i.1).right = R := by rw [single_index_zero z i.1]
    have sameFamily : (fun i : G => (M i.1).right) = (fun _ : G => R) := funext same
    rw [← sameFamily] at hg
    have capacity_eq : capacity (k+1) 3 = (k+4).choose 3 := by
      rw [capacity,← show k+1+3 = k+4 by omega]
      exact Nat.choose_symm_add
    rw [hn,budget,← capacity_eq] at hg
    exact InternalStep.sound_correlated_core hn hs hp core M X Y Z hX hY hZ ⟨g,hg⟩ left

def supportedLocalOverride (ps : Array PlanLiteral) : OrdinaryArchive.ExtraOverride :=
  fun s step right link =>
    match s.projections with
    | some [z] => !link.paired && (ps[link.plan]?).any fun p =>
      p.child.any fun i => i < link.plan && (ps[i]?).any fun q =>
        supportedLocalPlanCheck s step right p q z
    | _ => false

theorem supported_local_override_sound {K : Type u} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) (ps : Array PlanLiteral)
    {s child : MixedState} {step : InternalStep} {right : RightSystem} {link : PlanLink}
    (hs : s.correlatedSupported = true) (core : step.checkCore s = some (child,right))
    (ok : supportedLocalOverride ps s step right link = true)
    (left : CorrelatedAchieves K child) : CorrelatedAchieves K s := by
  cases h : s.projections with
  | none => simp [supportedLocalOverride,h] at ok
  | some l =>
    rcases l with _ | ⟨z,rest⟩
    · simp [supportedLocalOverride,h] at ok
    cases rest with
    | cons => simp [supportedLocalOverride,h] at ok
    | nil =>
      cases hp : ps[link.plan]? with
      | none => simp [supportedLocalOverride,h,hp] at ok
      | some p =>
        cases hi : p.child with
        | none => simp [supportedLocalOverride,h,hp,hi] at ok
        | some i =>
          cases hq : ps[i]? with
          | none => simp [supportedLocalOverride,h,hp,hi,hq] at ok
          | some q =>
            simp only [supportedLocalOverride,h,hp,hi,hq,Option.any,Bool.and_eq_true] at ok
            exact supported_local_plan_sound hc hs h core ok.2.2 left

end
end BDD.GeneralDegree.CubicAlternative
