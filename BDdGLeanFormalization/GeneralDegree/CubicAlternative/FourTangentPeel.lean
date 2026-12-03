module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.DirectTangentReplay
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.RetainedGeometry
import Mathlib.Tactic

open Module exteriorPower ExteriorSquare ThreePlane

namespace BDD.GeneralDegree.CubicAlternative

open Multiway SmallBlocks UnitTransfer ExteriorOrbit FixedRectangular PacketData

@[expose] public section

universe u

private theorem four_graph_common {K : Type u} [Field K] (i : Fin 2) :
    (fourGraph K).planes i = markedTangentPlanes K (s := 2) (by decide) i := by
  change Four.squarePlanes K i = _
  unfold Four.squarePlanes
  rw [fourPlanes_forward]
  rfl

set_option maxHeartbeats 1000000 in
/-- Place every FOUR group in the second square layer and perform an
actual product peel with the frozen cubic child. -/
theorem four_tangent_peel_of_computations {K : Type u} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) {n y a c b x : ℕ}
    (large : 11 ≤ n) (room : 5*y+10 ≤ n) (packing : 2*y+2 ≤ n-3)
    (initial : (a+c)*(3*(n-5*y)-8) ≤ (n-5*y).choose 3)
    (cut : b = 0 ∨ y*(2*(3*n-8)-4)+ordinaryCubicNominal n a c 0+(b-1)*4+
      (3*n-8)*3 < n.choose 3)
    (left : y*(2*(3*n-8)-4)+ordinaryCubicNominal n a c b+x ≤ n.choose 3)
    (right : 3*(a+x+2*y)+c ≤ n.choose 2) :
    CubicOrbitRank (G := Fin y)
      (fun _ => cubicGroup (H := Fin (n+1-5) → K)
        (markedTangentPlanes K (s := 2) (by decide)))
      a c (b+x) (y*(2*(3*(n+1)-8)-4)+ordinaryCubicNominal (n+1) a c (b+x)) := by
  classical
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  let m := n-6
  let z := n-3-2*y
  let f : PEmpty → SquareKind := PEmpty.elim
  let g : Fin y → SquareKind := fun _ => .four
  let H := Space K (PackedIndex g z)
  let B := TangentSupport K 2
  let P := markedTangentPlanes K (s := 2) (by decide)
  have hc₀ : (∑ i, (f i).cost)+m = m := by simp
  have hc₁ : (∑ i, (g i).cost)+z = m+3 := by
    simp [g,SquareKind.cost,z,m]
    omega
  have hn : finrank K H = n := by
    change finrank K (((PackedIndex g z) → K) × Triple K) = n
    rw [Module.finrank_prod,Module.finrank_pi,tripleDim,packedIndex_card,hc₁]
    dsimp [m]
    omega
  let encode : Fin 5 ↪ Fin n := Fin.castLEEmb (by omega)
  let v : B →ₗ[K] H :=
    (finBasisOfFinrankEq K B (tangentSupport_dim K 2)).constr K
      (finBasisOfFinrankEq K H hn ∘ encode)
  have hv : Function.Injective v := by
    apply (finBasisOfFinrankEq K B (tangentSupport_dim K 2)).injective_constr_of_linearIndependent
    exact (finBasisOfFinrankEq K H hn).linearIndependent.comp _ encode.injective
  let Q : Fin y → Submodule K (⋀[K]^3 H) := fun _ => retainedCubic P v
  let R : Fin y → Submodule K (⋀[K]^2 H) := fun _ => retainedSquare P v
  have models (t : ℕ) (ht : 5+t = n) :
      OrbitRelated (cubicGroup (H := Fin t → K) P) (retainedCubic P v) := by
    have d : finrank K (B × (Fin t → K)) = n := by
      rw [Module.finrank_prod,tangentSupport_dim,finrank_coord]
      exact ht
    exact embedded_wedge_orbits (LinearEquiv.ofFinrankEq _ _ (d.trans hn.symm))
      (LinearMap.inl K B _) v LinearMap.inl_injective hv P 2
  have hsum : (∑ _ : Fin y, (2*2+1)) = 5*y := by simp [Nat.mul_comm]
  have htotal (d : ℕ) : (∑ _ : Fin y, (2*(3*d-8)-loss 2)) = y*(2*(3*d-8)-4) := by
    simp [loss]
  have prefixRank := tangent_frozen_family_sound (K := K) (J := Fin y) (a := a) (c := c) (b := b)
    hc (fun _ => 2) (fun _ => by decide) Q hn (by rwa [hsum])
    (fun _ => models) (by rwa [hsum]) (by rwa [htotal])
  rw [htotal] at prefixRank
  have pack := packed_square_prefix_radials (K := K) f g (m := m) (b := a+x) (z₀ := m) (z₁ := z)
    (by dsimp [m]; omega) (by dsimp [m]; omega)
    (Nat.le_sub_of_add_le (by simpa only [Nat.add_comm] using packing)) hc₀ hc₁
    (by
      have aux : Fintype.card (PlaneCount g) = 2*y := by
        change Fintype.card (Σ _ : Fin y, Fin 2) = 2*y
        simp [Fintype.card_sigma,Nat.mul_comm]
      rw [show m+6 = n by dsimp [m]; omega,aux]
      simp only [PlaneCount,Fintype.card_sigma,Finset.univ_eq_empty,Finset.sum_empty,Nat.add_zero]
      omega)
    (fun i => i.elim) (fun _ => v) (fun i => i.elim) (fun _ => hv) c
  obtain ⟨T,σ,W,hW,hRank⟩ := pack
  let e (i : Fin y) := σ (.inr i)
  let empty (i : PEmpty) : Submodule K (⋀[K]^2 H) :=
    ⨆ j, powerPiece ((((f i).graph K).planes j).map (i.elim : (f i).seed K →ₗ[K] H)) 2
  have squareOrbits : orbitSum (Sum.elim empty (fun i : Fin y => R i)) σ = orbitSum R e := by
    rw [orbitSum,iSup_sum,iSup_of_empty,bot_sup_eq]
    rfl
  have lower : 3*(a+x+2*y)+c ≤ finrank K ↥(((⨆ i, powerPiece (T i).val 2) ⊔
      (⨆ i, powerPiece (W i) 2)) ⊔ orbitSum R e) := by
    have eq (i : Fin y) : (⨆ j, powerPiece ((((g i).graph K).planes j).map v) 2) = R i := by
      unfold R retainedSquare
      apply iSup_congr
      intro j
      rw [show ((g i).graph K).planes j = P j from four_graph_common j]
    have family : (fun i : Fin y => ⨆ j, powerPiece ((((g i).graph K).planes j).map v) 2) = R :=
      funext eq
    change _ ≤ finrank K ↥((⨆ i, powerPiece (T i).val 2) ⊔
      orbitSum (Sum.elim empty
        (fun i : Fin y => ⨆ j, powerPiece ((((g i).graph K).planes j).map v) 2)) σ ⊔
        ⨆ i, powerPiece (W i) 2) at hRank
    rw [family,squareOrbits] at hRank
    have aux : Fintype.card (PlaneCount g) = 2*y := by
      change Fintype.card (Σ _ : Fin y, Fin 2) = 2*y
      simp [Fintype.card_sigma,Nat.mul_comm]
    rw [show m+6 = n by dsimp [m]; omega,aux] at hRank
    simp only [PlaneCount,Fintype.card_sigma,Finset.univ_eq_empty,Finset.sum_empty,Nat.add_zero] at hRank
    rw [min_eq_right right,sup_right_comm] at hRank
    exact hRank
  have peel := retained_cubic_orbit_peel (by rw [hn]; omega) Q R (by rwa [hn]) prefixRank
    ⟨T,W,e,hW,lower⟩
  let A := B × (Fin (n+1-5) → K)
  have dA : finrank K A = n+1 := by rw [Module.finrank_prod,tangentSupport_dim,finrank_coord]; omega
  have dH : finrank K (H×K) = n+1 := by rw [Module.finrank_prod,hn,Module.finrank_self]
  let d := LinearEquiv.ofFinrankEq (H×K) A (dH.trans dA.symm)
  have modelsParent (i : Fin y) : OrbitRelated
      (cubicGroup (H := Fin (n+1-5) → K) P)
      (((Q i).prod (R i)).map (Hyperplane.join 2)) := by
    rw [show (((Q i).prod (R i)).map (Hyperplane.join 2)) = retainedCubic P (retainInl v) from
      retained_inside_product P v]
    exact embedded_wedge_orbits d.symm (LinearMap.inl K B _) (retainInl v)
      LinearMap.inl_injective (LinearMap.inl_injective.comp hv) P 2
  have total : y*(2*(3*n-8)-4)+ordinaryCubicNominal n a c b+x+(3*(a+x+2*y)+c) =
      y*(2*(3*(n+1)-8)-4)+ordinaryCubicNominal (n+1) a c (b+x) := by
    have h₁ : n+1-2 = n-2+1 := by omega
    have h₂ : 3*(n+1)-8 = 3*n-8+3 := by omega
    have h₃ : 2*(3*n-8+3)-4 = 2*(3*n-8)-4+6 := by omega
    simp only [ordinaryCubicNominal,h₁,h₂,h₃]
    ring
  rw [← total]
  exact peel.transport_retemplate d modelsParent

def fourPeelSpec (y n a c b : ℕ) : CubicSpecLiteral :=
  ⟨n,a,c,b,[⟨.tangentGroup,2*(3*n-8)-4,y,5,[2,4,2,2]⟩]⟩

private theorem fourPeelSpec_nominal (y n a c b : ℕ) :
    (fourPeelSpec y n a c b).nominal =
      y*(2*(3*n-8)-4)+ordinaryCubicNominal n a c b := by
  simp [fourPeelSpec,CubicSpecLiteral.nominal,ordinaryCubicNominal]
  ac_rfl

/-- Check the complete second-layer allocation and both budgets for a
one-step FOUR tangent peel. -/
def fourTangentPeelCheck (s : MixedState) (step : InternalStep) (right : RightSystem)
    (plan prefixPlan : PlanLiteral) : Bool :=
  match s.projections with
  | some [z] =>
    let y := z.1.count
    let n := 2+s.height
    let a := s.tangents-step.insideTangents
    let c := s.cones-step.insideCones
    let b := step.insideTangents-plan.x
    let m := n-5*y
    let R := (fourPeelSpec y n a c 0).nominal
    decide (s.degree = 4 ∧ s.tag = .tangent ∧ s.dual = true ∧ z.1.block = .four ∧
      plan.rule = .peel ∧ plan.base = .absent ∧ plan.seed = none ∧
      plan.allocation = (List.range y).flatMap (fun i => [2,4,2,2,i,2,1]) ∧
      0 < plan.x ∧ plan.x ≤ step.insideTangents ∧
      plan.spec = fourPeelSpec y (n+1) a c step.insideTangents ∧
      prefixPlan.rule = .frozenPrefix ∧ prefixPlan.base = .absorb ∧
      prefixPlan.seed = none ∧ prefixPlan.child = none ∧ prefixPlan.spec = fourPeelSpec y n a c b ∧
      prefixPlan.H = m ∧ prefixPlan.t = a ∧ prefixPlan.used = R ∧
      11 ≤ n ∧ 5*y+10 ≤ n ∧ 2*y+2 ≤ n-3 ∧ (a+c)*(3*m-8) ≤ Nat.fast_choose m 3 ∧
      (b = 0 ∨ R+(b-1)*4+(3*n-8)*3 < Nat.fast_choose n 3) ∧
      prefixPlan.spec.nominal+plan.x ≤ Nat.fast_choose n 3 ∧
      3*(a+plan.x+2*y)+c ≤ Nat.fast_choose n 2 ∧
      plan.spec.nominal+step.insideCones = right.nominal)
  | _ => false

private theorem fin_one_eq_zero {l : ℕ} (h : l = 1) (i : Fin l) :
    i.val = 0 := by have hi := i.isLt; omega

private theorem four_split_of_projection {K : Type u} [Field K] [CharZero K]
    {h n : ℕ} (hh : 3 ≤ h) (he : n = 2+h)
    {l : LocalBlock} {p : Projection} (hel : l = .four)
    (hep : localProjection 4 h .tangent true l = some p) :
    ∃ M : SplitModel K (Coord K (3+h)) _ _
      (correlatedTemplateAt K 4 h .tangent true l)
      (correlatedTemplateAt K 4 (h-1) .cone true l) p.right p.continues,
      OrbitRelated (cubicGroup (H := Fin (n+1-5) → K)
        (markedTangentPlanes K (s := 2) (by decide))) M.right := by
  subst n l
  have eq : localProjection 4 h .tangent true .four =
      some ⟨2*(4*h+1)-4,2*h,2*(3*h+1)-4,true⟩ := by
    simp [localProjection,LocalBlock.shape,LocalBlock.valid,tangentSize]
    omega
  rw [eq] at hep
  have hpEq := Option.some.inj hep
  subst p
  obtain ⟨j,hj⟩ : ∃ j, h = j+2 := ⟨h-2,by omega⟩
  subst h
  obtain ⟨M,hM⟩ := directFourTangent_model (finrank_coord K (3+(j+2)))
  exact ⟨M,hM _ (by omega)⟩

set_option maxHeartbeats 1000000 in
theorem four_tangent_peel_sound {K : Type u} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) {s child : MixedState} {step : InternalStep}
    {right : RightSystem} {plan prefixPlan : PlanLiteral}
    (hs : s.correlatedSupported = true) (core : step.checkCore s = some (child,right))
    (ok : fourTangentPeelCheck s step right plan prefixPlan = true)
    (left : CorrelatedAchieves K child) : CorrelatedAchieves K s := by
  cases hp : s.projections with
  | none => simp [fourTangentPeelCheck,hp] at ok
  | some ps =>
    rcases ps with _ | ⟨z,rest⟩
    · simp [fourTangentPeelCheck,hp] at ok
    cases rest with
    | cons => simp [fourTangentPeelCheck,hp] at ok
    | nil =>
      simp only [fourTangentPeelCheck,hp,decide_eq_true_eq,← Nat.choose_eq_fast_choose] at ok
      obtain ⟨hq,ht,hd,hl,_,_,_,_,_,hx,hParent,_,_,_,_,hPrefix,_,_,_,
        hLarge,hRoom,hPack,hProxy,hCut,hLeft,hRight,hBudget⟩ := ok
      obtain ⟨q,h,a,b,bs,t,d,e⟩ := s
      dsimp only at hq ht hd
      subst q t d
      let y := z.1.count
      let n := 2+h
      let A := a-step.insideTangents
      let C := b-step.insideCones
      let B := step.insideTangents-plan.x
      rw [hParent,fourPeelSpec_nominal] at hBudget
      rw [hPrefix,fourPeelSpec_nominal] at hLeft
      rw [fourPeelSpec_nominal] at hCut
      let H := Coord K (3+h)
      have hd : finrank K H = 3+h := finrank_coord K _
      have Qrank := four_tangent_peel_of_computations (K := K) hc
        (n := n) (y := y) (a := A) (c := C) (b := B) (x := plan.x) hLarge hRoom hPack hProxy hCut hLeft hRight
      have eb : B+plan.x = step.insideTangents := Nat.sub_add_cancel hx
      rw [eb] at Qrank
      have he : n+1 = 3+h := by dsimp [n]; omega
      let V := TangentSupport K 2 × (Fin (n+1-5) → K)
      have hV : finrank K V = 3+h := by
        rw [Module.finrank_prod,tangentSupport_dim,finrank_coord]
        change 5*y+10 ≤ n at hRoom
        omega
      obtain ⟨_,_,_,_,_,_,height,_,_,_,_,_,_⟩ := step.core_facts core
      have hh : 3 ≤ h := height
      have models (i : Fin [z].length) : ∃ M : SplitModel K H _ _
          (correlatedTemplateAt K 4 h .tangent true ([z].get i).1.block)
          (correlatedTemplateAt K 4 (h-1) .cone true ([z].get i).1.block)
          ([z].get i).2.right ([z].get i).2.continues,
          OrbitRelated (cubicGroup (H := Fin (n+1-5) → K)
            (markedTangentPlanes K (s := 2) (by decide))) M.right := by
        have ei : i = 0 := Fin.ext (fin_one_eq_zero rfl i)
        subst i
        have pr := MixedState.projections_mem hp (List.get_mem [z] 0)
        change localProjection 4 h .tangent true z.1.block = some z.2 at pr
        exact four_split_of_projection hh rfl hl pr
      choose M hM using models
      let G := ProjectionSlots [z]
      let _ : Unique (Fin ([z] : List (BlockMultiplicity × Projection)).length) :=
        inferInstanceAs (Unique (Fin 1))
      let enc : G ≃ Fin y := Equiv.uniqueSigma (fun i : Fin [z].length => Fin ([z].get i).1.count)
      obtain ⟨f,hf⟩ := Qrank
      let template := cubicGroup (H := Fin (n+1-5) → K)
        (markedTangentPlanes K (s := 2) (by decide))
      let rank := y*(2*(3*(n+1)-8)-4)+ordinaryCubicNominal (n+1) A C step.insideTangents
      have hOrbit : CubicOrbitRank (fun _ : G => template) A C step.insideTangents rank := by
        refine ⟨f ∘ enc,?_⟩
        have reindex := enc.iSup_comp (g := fun j => moved template (f j))
        change CubicMixedRank (⨆ i : G, moved template (f (enc i))) _ _ _ _
        rw [reindex]
        exact hf
      have actual := hOrbit.transport_retemplate
        (LinearEquiv.ofFinrankEq V H (hV.trans hd.symm)) (fun i : G => (hM i.1).symm)
      exact sound_direct_cubic_model hs hp core M hBudget actual left

def fourTangentPeelOverride (plans : Array PlanLiteral) : OrdinaryArchive.ExtraOverride :=
  fun s step right link => !link.paired && (plans[link.plan]?).any fun plan =>
    plan.child.any fun i => i < link.plan && (plans[i]?).any (fourTangentPeelCheck s step right plan)

theorem four_tangent_peel_override_sound {K : Type*} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) (plans : Array PlanLiteral)
    {s child : MixedState} {step : InternalStep} {right : RightSystem} {link : PlanLink}
    (hs : s.correlatedSupported = true) (core : step.checkCore s = some (child,right))
    (ok : fourTangentPeelOverride plans s step right link = true)
    (left : CorrelatedAchieves K child) : CorrelatedAchieves K s := by
  have check := (Bool.and_eq_true_iff.mp ok).2
  cases hp : plans[link.plan]? with
  | none => simp [hp] at check
  | some plan =>
    cases hi : plan.child with
    | none => simp [hp,hi] at check
    | some i =>
      cases hq : plans[i]? with
      | none => simp [hp,hi,hq] at check
      | some prefixPlan =>
        simp only [hp,hi,hq,Option.any,Bool.and_eq_true] at check
        exact four_tangent_peel_sound hc hs core check.2 left

end
end BDD.GeneralDegree.CubicAlternative
