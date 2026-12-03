module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.RetainedTangentCommon
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.RetainedRadialFamily
import Mathlib.Tactic

open Module exteriorPower exteriorPower.Hyperplane ExteriorSquare

namespace BDD.GeneralDegree.CubicAlternative

open Multiway SmallBlocks PacketData ExteriorOrbit FixedRectangular UnitTransfer

@[expose] public section

universe u

/-- Count a cubic tangent already in the background as an ordinary
tangent, keeping the other background subspace. -/
theorem CubicMixedRank.add_tangent {K H : Type u} [Field K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H] {Q : Submodule K (⋀[K]^3 H)}
    {U : Submodule K H} (hU : finrank K U = 3) {a c b rank : ℕ}
    (h : CubicMixedRank (Q ⊔ wedgePiece U 2) a c b rank) :
    CubicMixedRank Q (a+1) c b rank := by
  obtain ⟨T,C,B,hT,hC,hB,hr⟩ := (cubicMixedRank_iff_planes_with_background _).mp h
  let T' : Fin (a+1) → Submodule K H := Fin.addCases T (fun _ => U)
  refine (cubicMixedRank_iff_planes_with_background _).mpr ⟨T',C,B,?_,hC,hB,?_⟩
  · intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [show T' (i.castAdd 1) = T i from Fin.addCases_left ..]
      exact hT i
    · rw [show T' (i.natAdd a) = U from Fin.addCases_right ..]
      exact hU
  · rw [PureCone.iSup_partition (fun j => wedgePiece (T' j) 2)]
    have e₁ (i : Fin a) : T' (i.castAdd 1) = T i := Fin.addCases_left ..
    have e₂ (i : Fin 1) : T' (i.natAdd a) = U := Fin.addCases_right ..
    rw [iSup_congr (fun i => congrArg (fun V => wedgePiece V 2) (e₁ i)),
      iSup_congr (fun i => congrArg (fun V => wedgePiece V 2) (e₂ i)),iSup_const]
    rw [show ∀ Q X Y Z W : Submodule K (⋀[K]^3 H),
      Q ⊔ (((X ⊔ Y) ⊔ Z) ⊔ W) = (Q ⊔ Y) ⊔ ((X ⊔ Z) ⊔ W) by intros; ac_rfl]
    exact hr

theorem absorb_virtual_common_line {K H : Type u} [Field K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H] {J : Type*} {U : Submodule K H}
    (hU : finrank K U = 3) (Q : J → Submodule K (⋀[K]^3 H)) {a c b l : ℕ}
    (w : CubicOrbitRank (Sum.elim (fun _ : Unit => wedgePiece U 2) Q) a c b l) :
    CubicOrbitRank Q (a+1) c b l := by
  obtain ⟨g,hg⟩ := w
  let z := g (.inl ())
  let f (j : J) := g (.inr j)
  have he : orbitSum (Sum.elim (fun _ : Unit => wedgePiece U 2) Q) g =
      orbitSum Q f ⊔ wedgePiece (U.map z.toLinearMap) 2 := by
    rw [orbitSum,iSup_sum]
    change (⨆ i : Unit, moved (wedgePiece U 2) (g (.inl i))) ⊔ orbitSum Q f = _
    rw [iSup_unique,sup_comm]
    exact congrArg (orbitSum Q f ⊔ ·) (RankCertificate.map_wedgePiece_equiv z U 2)
  rw [he] at hg
  exact ⟨f,CubicMixedRank.add_tangent ((z.finrank_map_eq _).trans hU) hg⟩

set_option maxHeartbeats 850000 in
/-- Move a common line out of an ordinary tangent while retaining one
enhanced radial group. Its projected square slots are exactly the
radial lines of the original ordered pair family. -/
theorem virtual_forward_common_of_child {K : Type u} [Field K] [CharZero K]
    {t m a c b x l : ℕ} (ht : 1 ≤ t) (hm : 7 ≤ m) (room : 3*t+2 ≤ m)
    (square : 3*(a+x)+c+t ≤ (m-2).choose 2)
    (cap : l+x ≤ m.choose 3)
    (left : CubicMixedRank (forwardCubicSpace (K := K) (H := Fin m → K) ht
      (by rw [finrank_coord]; omega)) a (1+c) b l) :
    CubicMixedRank (forwardCubicSpace (K := K) (H := Fin (m+1) → K) ht
      (by rw [finrank_coord]; omega)) (a+1) c (b+x)
      (l+x+(m.choose 2-(m-2).choose 2+(3*(a+x)+c+t))) := by
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  let H := Fin m → K
  let X := coordinatePairPlanes K (s := 1) (by omega : 2*1 ≤ m)
  let U : Submodule K H := ⨆ i, X i
  let V := H ⧸ U
  have dH : finrank K H = m := finrank_coord K _
  have ⟨dimX,spanX⟩ := coordinatePairPlanes_dims K (s := 1) (by omega : 2*1 ≤ m)
  have dV : finrank K V = m-2 := by
    have d := U.finrank_quotient_add_finrank
    rw [dH] at d
    change finrank K V + finrank K U = m at d
    change finrank K U = 2 at spanX
    omega
  obtain ⟨f,hf⟩ := U.mkQ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 U.mkQ_surjective)
  have f_inj : Function.Injective f := (show Function.RightInverse f U.mkQ from
    fun x => LinearMap.congr_fun hf x).injective
  let B := Ax t → K
  let r := m-2*t
  have fit : t ≤ r := by dsimp [r]; omega
  let H₀ := B × (Fin r → K)
  let e : H₀ ≃ₗ[K] H := LinearEquiv.ofFinrankEq _ _ (by
    change finrank K ((Ax t → K) × (Fin r → K)) = _
    rw [Module.finrank_prod,finrank_coord,finrank_coord,dH]
    dsimp [r]
    omega)
  let axis := LinearMap.inl K B (Fin r → K)
  let i := e.toLinearMap.comp axis
  have ii : Function.Injective i := e.injective.comp LinearMap.inl_injective
  let L : Submodule K (⋀[K]^3 H) :=
    ((PairFamily.forward ht).enhancement (forwardDirections fit)).map (exteriorPower.map 3 e.toLinearMap)
  let R : Submodule K (⋀[K]^2 H) := retainedSquare (forwardPlanes K) i
  let W := Fin (m-2-2*t) → K
  let d : (B × W) ≃ₗ[K] V := LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_prod,show finrank K B = t*2 from finrank_coord K _,finrank_coord,dV]
    omega)
  let g : B →ₗ[K] V := d.toLinearMap.comp (LinearMap.inl K B W)
  have gi : Function.Injective g := d.injective.comp LinearMap.inl_injective
  let S : Submodule K (⋀[K]^2 V) := retainedSquare (forwardPlanes K) g
  have same : OrbitRelated R (S.map (exteriorPower.map 2 f)) := by
    obtain ⟨u,hu⟩ := extend_embeddings (LinearEquiv.refl K H) i (f.comp g) ii (f_inj.comp gi)
    refine ⟨u,?_⟩
    change (retainedSquare (forwardPlanes K) i).map (exteriorPower.map 2 u.toLinearMap) =
      (retainedSquare (forwardPlanes K) g).map (exteriorPower.map 2 f)
    rw [retainedSquare_map,retainedSquare_map,hu]
  have projected := retained_radial_squares (K := K) (H := V) (a := a+x) (c := c)
    (by rw [dV]; omega) (by rwa [dV]) g gi
  have right := retained_common_right (J := Unit) (r := 3*(a+x)+c+t) X (fun _ => R) (fun _ => S) f hf
    (fun _ => same) (by
      obtain ⟨T,C,σ,hC,rank⟩ := projected
      refine ⟨T,C,fun _ => σ,hC,?_⟩
      have eq : orbitSum (fun _ : Unit => S) (fun _ => σ) = moved S σ := iSup_unique _
      rwa [eq])
  rw [coordinate_common_square_rank (K := K) (s := 1) (by omega : 2*1 ≤ m)] at right
  have canonical : OrbitRelated L (forwardCubicSpace (K := K) (H := H) ht (by omega)) :=
    (show OrbitRelated _ L from ⟨e,rfl⟩).symm.trans
      (forwardCubicSpace_related ht fit (by rw [dH]; dsimp [r]; omega) _)
  have lift_left := CubicOrbitRank.of_related (fun _ : Unit => canonical)
    ((cubicOrbitRank_unit_iff _).mpr left)
  have joined := retained_common_line_peel (by rw [dH]; omega) X dimX spanX.ge
    (fun _ : Unit => L) (fun _ : Unit => R) (by rwa [dH]) lift_left right
  let P := outside (X 0) 0
  have p_dim : finrank K P = 3 := by
    change finrank K (outside (X 0) 0) = 3
    rw [finrank_outside,dimX]
  have first : transverseTangentGroup X = wedgePiece P 2 := by
    change (⨆ i : Fin 1, wedgePiece (outside (X i) 0) 2) = _
    exact iSup_unique _
  rw [first] at joined
  have absorbed := absorb_virtual_common_line p_dim _ joined
  let E : (H × K) ≃ₗ[K] (Fin (m+1) → K) := appendCoordinate K m
  have related := forward_peel_model (K := K) (H := H) (V := Fin (m+1) → K) ht fit e
    (by rw [finrank_coord]; dsimp [r]; omega) (by rw [finrank_coord]; omega)
  dsimp only at related
  rw [retainedSquare_map] at related
  exact (cubicOrbitRank_unit_iff _).mp (absorbed.transport_retemplate E (fun _ => related.symm))

def virtualForwardCheck (state : MixedState) (step : InternalStep)
    (right : RightSystem) (p : PlanLiteral) : Bool :=
  match state.projections with
  | some [z] =>
    let u := z.1.block.shape.planes
    let m := state.height+2
    let A := state.tangents-step.insideTangents
    let C := state.cones-step.insideCones
    let B := step.insideTangents
    let L := (singleForwardSpec u m (A-1) (1+C) (B-p.x)).nominal+p.x
    let D := 3*(A-1+p.x)+C+u
    let R := Nat.fast_choose m 2-Nat.fast_choose (m-2) 2+D
    decide (state.degree = 4 ∧ state.tag = .enhanced ∧ state.dual = false ∧
      z.1.block = .multi u ∧ z.1.count = 1 ∧ 3 ≤ u ∧ 3*u+2 ≤ m ∧ 0 < A ∧
      p.rule = .virtual ∧ p.seed = none ∧ p.removed = 1 ∧ p.allocation = [] ∧ p.quotient = m-2 ∧
      p.x ≤ B ∧ p.spec = singleForwardSpec u (m+1) A C B ∧
      p.leftRank = L ∧ p.rightRank = R ∧ L ≤ Nat.fast_choose m 3 ∧ D ≤ Nat.fast_choose (m-2) 2 ∧
      L+R = p.spec.nominal ∧ p.spec.nominal+step.insideCones = right.nominal)
  | _ => false

def virtualForwardChildCheck (plans : Array PlanLiteral) (eligible : ℕ → Bool)
    (state : MixedState) (step : InternalStep) (p : PlanLiteral) (j : ℕ) : Bool :=
  match state.projections with
  | some [z] =>
    forwardPeelChainCheck plans eligible z.1.block.shape.planes (j+1) j (state.height+2)
      (state.tangents-step.insideTangents-1) (1+(state.cones-step.insideCones)) (step.insideTangents-p.x)
  | _ => false

private theorem virtual_forward_nominal (size n a c b : ℕ) :
    (singleForwardSpec size n a c b).nominal =
      size*(n-2)+loss size+ordinaryCubicNominal n a c b := by
  simp [singleForwardSpec,CubicSpecLiteral.nominal,ordinaryCubicNominal]
  ac_rfl

set_option maxHeartbeats 850000 in
theorem virtual_forward_sound {K : Type u} [Field K] [CharZero K]
    (plans : Array PlanLiteral) {eligible : ℕ → Bool}
    (ordinary : ∀ i, eligible i = true → OrdinaryCubicIndependent K plans[i]!.spec.n
      plans[i]!.spec.a plans[i]!.spec.c plans[i]!.spec.b)
    {state child : MixedState} {step : InternalStep} {right : RightSystem}
    {p : PlanLiteral} {j : ℕ}
    (hs : state.correlatedSupported = true) (core : step.checkCore state = some (child,right))
    (ok : virtualForwardCheck state step right p = true)
    (checked : virtualForwardChildCheck plans eligible state step p j = true)
    (left : CorrelatedAchieves K child) : CorrelatedAchieves K state := by
  cases hp : state.projections with
  | none => simp [virtualForwardCheck,hp] at ok
  | some ps =>
    rcases ps with _ | ⟨z,rest⟩
    · simp [virtualForwardCheck,hp] at ok
    cases rest with
    | cons => simp [virtualForwardCheck,hp] at ok
    | nil =>
      simp only [virtualForwardCheck,hp,decide_eq_true_eq,← Nat.choose_eq_fast_choose] at ok
      simp only [virtualForwardChildCheck,hp] at checked
      obtain ⟨degree,tag,dual,label,copies,valid,room,aPos,_,_,_,_,_,hx,desc,_,_,cap,sqr,total,budget⟩ := ok
      obtain ⟨q,h,a,b,bs,t,d,e⟩ := state
      dsimp only at degree tag dual
      subst q t d
      let m := h+2
      let n := 3+h
      let u := z.1.block.shape.planes
      let A := a-step.insideTangents
      let C := b-step.insideCones
      let B := step.insideTangents
      have positive : 1 ≤ u := le_trans (by decide : 1 ≤ 3) valid
      change 3*u+2 ≤ m at room
      have childRank := forward_peel_chain_sound (K := K) plans ordinary (n := m) (a := A-1) (c := 1+C)
        (b := B-p.x) positive (by omega) checked
      rw [virtual_forward_nominal] at cap total
      have result := virtual_forward_common_of_child positive (by omega) room sqr cap childRank
      rw [Nat.sub_add_cancel hx,Nat.sub_add_cancel (show 1 ≤ A by exact aPos),total] at result
      have eq : m+1 = n := by dsimp [m,n]; omega
      change p.spec = singleForwardSpec u (m+1) A C B at desc
      have resize (v : ℕ) (hv : v = n) (fit : 3*u ≤ v)
          (rank : CubicMixedRank (forwardCubicSpace (K := K) (H := Fin v → K) positive
            (by rw [finrank_coord]; exact fit)) A C B p.spec.nominal) :
          CubicMixedRank (forwardCubicSpace (K := K) (H := Fin n → K) positive
            (by rw [finrank_coord]; exact fit.trans_eq hv)) A C B p.spec.nominal := by
        subst v
        exact rank
      have ordinary' := resize (m+1) eq (by omega) result
      have : Nonempty (SingleCopies z) := single_copy_nonempty z copies
      have witness : CubicOrbitRank (G := SingleCopies z)
          (fun _ => forwardCubicSpace (K := K) (H := Coord K n) positive
            (by rw [finrank_coord]; omega)) A C B p.spec.nominal := by
        refine ⟨fun _ => LinearEquiv.refl K _,?_⟩
        simpa only [orbitSum,LinearEquiv.refl_toLinearMap,exteriorPower.map_id,Submodule.map_id,
          iSup_const] using ordinary'
      exact sound_forward_enhanced_cubic hs hp core (fun _ => u)
        (fun i => by rw [single_index_zero z i]; exact label) (fun _ => valid)
        (fun _ => by omega) budget witness left

def virtualForwardOverride (plans : Array PlanLiteral) (eligible : ℕ → Bool) : OrdinaryArchive.ExtraOverride :=
  fun state step right link =>
    !link.paired && (plans[link.plan]?).any fun p =>
      virtualForwardCheck state step right p && p.child.any fun j =>
        j < link.plan && virtualForwardChildCheck plans eligible state step p j

theorem virtual_forward_override_sound {K : Type u} [Field K] [CharZero K]
    (plans : Array PlanLiteral) {eligible : ℕ → Bool}
    (ordinary : ∀ i, eligible i = true → OrdinaryCubicIndependent K plans[i]!.spec.n
      plans[i]!.spec.a plans[i]!.spec.c plans[i]!.spec.b)
    {state child : MixedState} {step : InternalStep} {right : RightSystem} {link : PlanLink}
    (hs : state.correlatedSupported = true) (core : step.checkCore state = some (child,right))
    (ok : virtualForwardOverride plans eligible state step right link = true)
    (left : CorrelatedAchieves K child) : CorrelatedAchieves K state := by
  have check := (Bool.and_eq_true_iff.mp ok).2
  cases hp : plans[link.plan]? with
  | none => simp [hp] at check
  | some p =>
    cases hc : p.child with
    | none => simp [hp,hc] at check
    | some j =>
      simp only [hp,hc,Option.any,Bool.and_eq_true] at check
      exact virtual_forward_sound plans ordinary hs core check.1 check.2.2 left

set_option maxHeartbeats 850000 in
/-- A fixed cubic background supported inside the hyperplane survives a
virtual common line on an ordinary tangent, with zero square trace. -/
theorem virtual_supported_common_of_child {K U : Type u} [Field K] [Infinite K]
    [AddCommGroup U] [Module K U] {m a c b x l : ℕ} (hm : 6 ≤ m)
    (Q : Submodule K (⋀[K]^3 U)) (f : U →ₗ[K] (Fin m → K))
    (cap : l+x ≤ m.choose 3) (hne : m-2 ≠ 4)
    (square : 3*(a+x)+c ≤ (m-2).choose 2)
    (left : CubicMixedRank (Q.map (exteriorPower.map 3 f)) a (1+c) b l) :
    CubicMixedRank (Q.map (exteriorPower.map 3 (retainInl f))) (a+1) c (b+x)
      (l+x+(m.choose 2-(m-2).choose 2+(3*(a+x)+c))) := by
  let H := Fin m → K
  let X := coordinatePairPlanes K (s := 1) (by omega : 2*1 ≤ m)
  let L : Submodule K (⋀[K]^3 H) := Q.map (exteriorPower.map 3 f)
  let R : Submodule K (⋀[K]^2 H) := ⊥
  let S := ⨆ i, wedgePiece (X i) 1
  obtain ⟨dimX,spanX⟩ := coordinatePairPlanes_dims K (s := 1) (by omega : 2*1 ≤ m)
  have dn : finrank K H = m := finrank_coord K m
  have ds : finrank K S = m.choose 2-(m-2).choose 2 :=
    coordinate_common_square_rank (K := K) (s := 1) (by omega)
  obtain ⟨T,C,tLen,dimC,rR⟩ := commonLine_right_rank X (a+x) c
    (by rw [dn,spanX]; omega) (by rwa [dn,spanX]) (by rwa [dn,spanX])
  let T' (i : Fin (a+x)) := T.get (Fin.cast tLen.symm i)
  have tp : (⨆ i : Fin (a+x), powerPiece (T' i).val 2) = spanPlanes T := by
    rw [spanPlanes_eq_iSup]
    exact (finCongr tLen.symm).iSup_comp (g := fun j => powerPiece (T.get j).val 2)
  have right : ∃ (T : Fin (a+x) → Plane K H) (C : Fin c → Submodule K H)
      (g : Unit ⊕ Unit → H ≃ₗ[K] H), (∀ i, finrank K (C i) = 2) ∧
      m.choose 2-(m-2).choose 2+(3*(a+x)+c) ≤
        finrank K ↥(((⨆ i, powerPiece (T i).val 2) ⊔ (⨆ i, powerPiece (C i) 2)) ⊔
          orbitSum (Sum.elim (fun _ : Unit => S) (fun _ : Unit => R)) g) := by
    refine ⟨T',C,fun _ => LinearEquiv.refl K H,dimC,?_⟩
    rw [tp,orbitSum,iSup_sum]
    change _ ≤ finrank K ↥((spanPlanes T ⊔ ⨆ i, powerPiece (C i) 2) ⊔
      ((⨆ _ : Unit, S.map (exteriorPower.map 2 LinearMap.id)) ⊔
        ⨆ _ : Unit, R.map (exteriorPower.map 2 LinearMap.id)))
    rw [exteriorPower.map_id,Submodule.map_id,Submodule.map_id,iSup_const,iSup_const,
      show R = ⊥ from rfl,sup_bot_eq,sup_comm, rR,ds]
  have lifted := retained_common_line_peel (by rw [dn]; omega) X dimX spanX.ge
    (fun _ : Unit => L) (fun _ : Unit => R) (by rwa [dn]) ((cubicOrbitRank_unit_iff _).mpr left) right
  let T₀ := outside (X 0) 0
  have ht : finrank K T₀ = 3 := by
    change finrank K (outside (X 0) 0) = 3
    rw [finrank_outside,dimX]
  have he : transverseTangentGroup X = wedgePiece T₀ 2 := iSup_unique _
  rw [he] at lifted
  have w := (cubicOrbitRank_unit_iff _).mp (absorb_virtual_common_line ht _ lifted)
  have mapJoin : (L.prod R).map (join (H := H) 2) = Q.map (exteriorPower.map 3 (retainInl f)) := by
    let F := LinearMap.inl K (⋀[K]^3 H) (⋀[K]^2 H)
    have hjoin : (join (H := H) 2).comp F = exteriorPower.map 3 (LinearMap.inl K H K) := by
      simp [join,F]
    change (L.prod (⊥ : Submodule K (⋀[K]^2 H))).map (join (H := H) 2) = _
    rw [← Submodule.map_inl,← Submodule.map_comp,hjoin,← Submodule.map_comp,← exteriorPower.map_comp]
    rfl
  rwa [mapJoin] at w

end
end BDD.GeneralDegree.CubicAlternative
