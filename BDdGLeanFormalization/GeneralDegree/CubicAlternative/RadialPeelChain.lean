module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.ForwardPeelChain
import Mathlib.Tactic

open Module exteriorPower ExteriorSquare

namespace BDD.GeneralDegree.CubicAlternative

open Multiway PacketData UnitTransfer ExteriorOrbit FixedRectangular SmallBlocks

@[expose] public section

universe u

noncomputable def radialCubicSpace (K : Type u) [Field K] {s n : ℕ} (hs : 1 ≤ s)
    (room : 2*s ≤ n) : Submodule K (⋀[K]^3 (Fin n → K)) :=
  let m := n-2*s
  let e : ((Ax s → K) × (Fin m → K)) ≃ₗ[K] (Fin n → K) :=
    LinearEquiv.ofFinrankEq _ _ (by
      rw [Module.finrank_prod,finrank_coord,finrank_coord,finrank_coord]
      dsimp [m]
      omega)
  (forwardRadialGroup K hs m).map (exteriorPower.map 3 e.toLinearMap)

theorem radialCubicSpace_related {K : Type u} [Field K] {s n m : ℕ} (hs : 1 ≤ s)
    (room : 2*s ≤ n) (eq : 2*s+m = n) :
    OrbitRelated (forwardRadialGroup K hs m) (radialCubicSpace K hs room) := by
  obtain rfl : m = n-2*s := by omega
  unfold radialCubicSpace
  exact ⟨_,rfl⟩

private theorem forwardRadial_retained {K : Type u} [Field K] {s : ℕ} (hs : 1 ≤ s) (m : ℕ) :
    forwardRadialGroup K hs m = retainedCubic (forwardPlanes K)
      (LinearMap.inl K (Ax s → K) (Fin m → K)) := by
  simp only [forwardRadialGroup,retainedCubic,RankedTuple.withComplement_planes]
  rfl

set_option maxHeartbeats 600000 in
/-- A retained ordinary radial copy contributes its square lines, with no
motion space. Transport preserves the placement of its whole pair family. -/
theorem radial_peel_of_child {K : Type u} [Field K] [Infinite K] {s n a c b x : ℕ}
    (hs : 1 ≤ s) (room : 2*s+4 ≤ n)
    (child : CubicMixedRank (radialCubicSpace K hs (by omega : 2*s ≤ n))
      a c b (s*(n-2)+ordinaryCubicNominal n a c b))
    (cap : s*(n-2)+ordinaryCubicNominal n a c b+x ≤ n.choose 3)
    (square : 3*(a+x)+c+s ≤ n.choose 2) :
    CubicMixedRank (radialCubicSpace K hs (by omega : 2*s ≤ n+1))
      a c (b+x) (s*(n+1-2)+ordinaryCubicNominal (n+1) a c (b+x)) := by
  let m := n-2*s
  let B := Ax s → K
  let H := B × (Fin m → K)
  let W := B × (Fin (m+1) → K)
  let f := LinearMap.inl K B (Fin m → K)
  let g := LinearMap.inl K B (Fin (m+1) → K)
  have hn : 2*s+m = n := by dsimp [m]; omega
  have hd : finrank K H = n := by rw [Module.finrank_prod,finrank_coord,finrank_coord]; omega
  obtain ⟨e,he⟩ := radialCubicSpace_related (K := K) hs (by omega) hn
  have first := child.map_equiv e.symm
  have eq : (radialCubicSpace K hs (by omega : 2*s ≤ n)).map
      (exteriorPower.map 3 e.symm.toLinearMap) = retainedCubic (forwardPlanes K) f := by
    rw [← forwardRadial_retained hs]
    rw [← he,← Submodule.map_comp,← exteriorPower.map_comp,LinearEquiv.symm_comp,
      exteriorPower.map_id,Submodule.map_id]
  rw [eq] at first
  have lifted := retained_radial_peel (K := K) (by omega) hd square f LinearMap.inl_injective cap first
  have moved := retainedCubic_transport (forwardPlanes K) (retainInl f) g
    (appendMotion K s m) (LinearMap.inl_injective.comp LinearMap.inl_injective)
    LinearMap.inl_injective lifted
  obtain ⟨d,hform⟩ := radialCubicSpace_related (K := K) hs (by omega : 2*s ≤ n+1)
    (show 2*s+(m+1) = n+1 by omega)
  have w := moved.map_equiv d
  change CubicMixedRank ((retainedCubic (forwardPlanes K) g).map _) _ _ _ _ at w
  rw [show retainedCubic (forwardPlanes K) g = forwardRadialGroup K hs (m+1) from
    (forwardRadial_retained hs _).symm,hform] at w
  have rank : s*(n-2)+ordinaryCubicNominal n a c b+x+(3*(a+x)+c+s) =
      s*(n+1-2)+ordinaryCubicNominal (n+1) a c (b+x) := by
    simp only [ordinaryCubicNominal,show n+1-2 = n-2+1 by omega,
      show 3*(n+1)-8 = 3*n-8+3 by omega]
    ring
  rwa [rank] at w

def singleRadialSpec (s n a c b : ℕ) : CubicSpecLiteral :=
  ⟨n,a,c,b,[⟨.radials,s*(n-2),1,s,[s,loss s,s*2-2,2]⟩]⟩

private theorem radialSpec_nominal (size n a c b : ℕ) :
    (singleRadialSpec size n a c b).nominal =
      size*(n-2)+ordinaryCubicNominal n a c b := by
  simp [singleRadialSpec,CubicSpecLiteral.nominal,ordinaryCubicNominal]
  ac_rfl

def radialPeelChainCheck (ps : Array PlanLiteral) (eligible : ℕ → Bool) (size : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  retainedPeelChainCheck singleRadialSpec ps eligible size

set_option maxHeartbeats 600000 in
theorem radial_peel_chain_sound {K : Type u} [Field K] [CharZero K]
    (ps : Array PlanLiteral) {eligible : ℕ → Bool}
    (plans : ∀ i, eligible i = true → OrdinaryCubicIndependent K ps[i]!.spec.n
      ps[i]!.spec.a ps[i]!.spec.c ps[i]!.spec.b)
    {size n a c b j fuel : ℕ} (sizePos : 1 ≤ size) (room : 3*size ≤ n)
    (ok : radialPeelChainCheck ps eligible size fuel j n a c b = true) :
    CubicMixedRank (radialCubicSpace K sizePos (by omega : 2*size ≤ n))
      a c b (size*(n-2)+ordinaryCubicNominal n a c b) := by
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  induction fuel generalizing j n b with
  | zero => contradiction
  | succ fuel ih =>
    cases hp : ps[j]? with
    | none => simp [radialPeelChainCheck,retainedPeelChainCheck,hp] at ok
    | some p =>
      cases hi : p.child with
      | none => simp [radialPeelChainCheck,retainedPeelChainCheck,hp,hi] at ok
      | some i =>
        cases hq : ps[i]? with
        | none => simp [radialPeelChainCheck,retainedPeelChainCheck,hp,hi,hq] at ok
        | some q =>
          simp only [radialPeelChainCheck,retainedPeelChainCheck,hp,hi,hq,Option.any,Bool.and_eq_true,
            Bool.or_eq_true_iff] at ok
          rcases ok.2 with ⟨base,ordinary⟩ | ⟨peel,smaller⟩
          · simp only [retainedFrozenChildCheck,decide_eq_true_eq,← Nat.choose_eq_fast_choose] at base
            obtain ⟨_,_,_,hn,hroom,spec,_,_,_,cut⟩ := base
            rw [radialSpec_nominal] at cut
            have initial := plans i ordinary
            rw [show ps[i]! = q by simp [getElem!_def,hq],spec] at initial
            have w := radial_frozen_family_with_prefix (K := K) (J := Unit)
              (a := a) (c := c) (b := b) (fun _ => size) (fun _ => sizePos)
              (fun _ => radialCubicSpace K sizePos (by omega : 2*size ≤ n))
              (finrank_coord K _) (by omega) (fun _ => room) (by simpa using (show 2*size+4 ≤ n by omega))
              (fun _ m hm => radialCubicSpace_related sizePos (by omega) hm)
              (by simpa using initial) (by simpa using cut)
            exact (cubicOrbitRank_unit_iff _).mp (by simpa using w)
          · simp only [retainedChildCheck,decide_eq_true_eq,← Nat.choose_eq_fast_choose] at peel
            obtain ⟨_,_,_,_,_,hx,hroom,_,_,_,cap,square,_⟩ := peel
            rw [radialSpec_nominal] at cap
            have w := radial_peel_of_child (K := K) (n := n-1) sizePos (by omega)
              (ih (by omega) smaller) cap square
            rw [Nat.sub_add_cancel hx] at w
            have resize (m : ℕ) (eq : m = n) (fit : 2*size ≤ m)
                (h : CubicMixedRank (radialCubicSpace K sizePos fit)
                  a c b (size*(m-2)+ordinaryCubicNominal m a c b)) :
                CubicMixedRank (radialCubicSpace K sizePos (by omega : 2*size ≤ n))
                  a c b (size*(n-2)+ordinaryCubicNominal n a c b) := by
              subst m
              exact h
            exact resize (n-1+1) (by omega) _ w

def radialChainOverride (ps : Array PlanLiteral) (eligible : ℕ → Bool) :
    OrdinaryArchive.ExtraOverride :=
  fun s step right link =>
    match s.projections with
    | some [z] =>
      let u := z.1.block.shape.planes
      let n := 3+s.height
      let a := s.tangents-step.insideTangents
      let c := s.cones-step.insideCones
      let b := step.insideTangents
      !link.paired && decide (s.degree = 4 ∧ s.tag = .cone ∧ s.dual = true ∧
        (z.1.block = .four ∨ z.1.block = .reverseMulti u ∧ 3 ≤ u) ∧
        z.1.count = 1 ∧ 3*u ≤ n ∧
        (singleRadialSpec u n a c b).nominal+step.insideCones = right.nominal) &&
        radialPeelChainCheck ps eligible u (link.plan+1) link.plan n a c b
    | _ => false

set_option maxHeartbeats 1000000 in
theorem radial_chain_override_sound {K : Type u} [Field K] [CharZero K]
    (ps : Array PlanLiteral) {eligible : ℕ → Bool}
    (plans : ∀ i, eligible i = true → OrdinaryCubicIndependent K ps[i]!.spec.n
      ps[i]!.spec.a ps[i]!.spec.c ps[i]!.spec.b)
    {s child : MixedState} {step : InternalStep} {right : RightSystem} {link : PlanLink}
    (hs : s.correlatedSupported = true) (core : step.checkCore s = some (child,right))
    (ok : radialChainOverride ps eligible s step right link = true)
    (left : CorrelatedAchieves K child) : CorrelatedAchieves K s := by
  cases hp : s.projections with
  | none => simp [radialChainOverride,hp] at ok
  | some zs =>
    rcases zs with _ | ⟨z,rest⟩
    · simp [radialChainOverride,hp] at ok
    cases rest with
    | cons => simp [radialChainOverride,hp] at ok
    | nil =>
      simp only [radialChainOverride,hp,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨⟨_,hq,htag,hdual,labels,hcount,hroom,budget⟩,chain⟩ := ok
      obtain ⟨q,h,a,b,bs,t,d,e⟩ := s
      dsimp only at hq htag hdual
      subst q t d
      let u := z.1.block.shape.planes
      let n := 3+h
      let H := Coord K n
      change 3*u ≤ n at hroom
      have pos : 1 ≤ u := by
        rcases labels with four | ⟨_,hv⟩
        · change 1 ≤ z.1.block.shape.planes
          rw [four]
          decide
        · change 3 ≤ u at hv
          omega
      have hn : finrank K H = 3+h := finrank_coord K _
      obtain ⟨_,_,_,_,_,_,hh,_,_,_,_,_,_⟩ := step.core_facts core
      have hh' : 3 ≤ h := hh
      have parts (l : LocalBlock) (p : Projection)
          (hel : l = .four ∧ u = 2 ∨ l = .reverseMulti u ∧ 3 ≤ u)
          (hep : localProjection 4 h .cone true l = some p) :
          ∃ M : SplitModel K H _ _ (correlatedTemplateAt K 4 h .cone true l)
            (correlatedTemplateAt K 4 (h-1) .cone true l) p.right p.continues,
            OrbitRelated (radialCubicSpace K pos (by omega : 2*u ≤ n)) M.right := by
        rcases hel with ⟨rfl,eq⟩ | ⟨rfl,hv⟩
        · have loc : localProjection 4 h .cone true .four = some ⟨2*(h+1),0,2*(h+1),false⟩ := by
            simp [localProjection,LocalBlock.shape,LocalBlock.valid]
            omega
          rw [loc] at hep
          obtain rfl := Option.some.inj hep
          obtain ⟨a,hal⟩ : ∃ a, h = a+1 := ⟨h-1, by omega⟩
          subst h
          obtain ⟨M,orbit⟩ := directFourRadial_model (K := K) (H := H) hn
          let m := n-2*u
          have em : 2*u+m = n := by dsimp [m]; omega
          have slot (v : ℕ) (hv : v = 2) (pos' : 1 ≤ v) (fit : 2*v ≤ n)
              (eq' : 2*v+m = n) :
              OrbitRelated (radialCubicSpace K pos' fit) M.right := by
            subst v
            exact (radialCubicSpace_related pos' fit eq').symm.trans (orbit m (by omega))
          exact ⟨M,slot u eq pos (by omega) em⟩
        · have loc : localProjection 4 h .cone true (.reverseMulti u) =
              some ⟨u*(h+1),0,u*(h+1),false⟩ := by
            simp [localProjection,LocalBlock.shape,LocalBlock.valid]
            dsimp [n] at hroom
            omega
          rw [loc] at hep
          obtain rfl := Option.some.inj hep
          obtain ⟨M,orbit⟩ := directReverseRadial_model hv (by dsimp [n] at hroom; omega) hn
          let m := n-2*u
          have eq : 2*u+m = n := by dsimp [m]; omega
          exact ⟨M,(radialCubicSpace_related pos (by omega) eq).symm.trans (orbit m eq)⟩
      have models (i : Fin [z].length) :
          ∃ M : SplitModel K H _ _ (correlatedTemplateAt K 4 h .cone true ([z].get i).1.block)
            (correlatedTemplateAt K 4 (h-1) .cone true ([z].get i).1.block)
            ([z].get i).2.right ([z].get i).2.continues,
            OrbitRelated (radialCubicSpace K pos (by omega : 2*u ≤ n)) M.right := by
        obtain rfl := single_index_zero z i
        apply parts z.1.block z.2 _ (MixedState.projections_mem hp (by simp))
        rcases labels with four | reverse
        · exact Or.inl ⟨four,by change z.1.block.shape.planes = 2; rw [four]; rfl⟩
        · exact Or.inr reverse
      choose M related using models
      let A := a-step.insideTangents
      let C := b-step.insideCones
      let B := step.insideTangents
      have actual := radial_peel_chain_sound ps plans pos hroom chain
      let := single_copy_nonempty z hcount
      have orbit : CubicOrbitRank (G := SingleCopies z)
          (fun _ => radialCubicSpace K pos (by omega : 2*u ≤ n))
          A C B (u*(n-2)+ordinaryCubicNominal n A C B) := by
        refine ⟨fun _ => LinearEquiv.refl K _,?_⟩
        simpa only [orbitSum,LinearEquiv.refl_toLinearMap,exteriorPower.map_id,Submodule.map_id,
          iSup_const] using actual
      rw [radialSpec_nominal] at budget
      exact sound_direct_cubic_model hs hp core M budget
        (CubicOrbitRank.of_related (fun j => (related j.1).symm) orbit) left

end
end BDD.GeneralDegree.CubicAlternative
