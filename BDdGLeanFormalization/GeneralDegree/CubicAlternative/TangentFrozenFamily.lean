module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.MarkedPrefix
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.ForwardReplayModel
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.TangentReplayModel
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.MarkedDispatch
import Mathlib.Tactic

open Module exteriorPower ExteriorSquare Set

namespace BDD.GeneralDegree.CubicAlternative

open Multiway SmallBlocks UnitTransfer FixedRectangular PacketData

@[expose] public section

universe u

abbrev TangentSupport (K : Type u) (s : ℕ) := Coordinates K (Ax s → K) 1

theorem tangentSupport_dim (K : Type u) [Field K] (s : ℕ) :
    finrank K (TangentSupport K s) = 2*s+1 := by
  change finrank K ((Ax s → K) × K) = _
  rw [Module.finrank_prod, finrank_coord, Module.finrank_self]
  simp [Nat.mul_comm]

set_option maxHeartbeats 1500000 in
/-- Place all common-line groups on disjoint supports, prove the frozen rank,
and return it on the actual right-hand templates. -/
theorem tangent_frozen_family_with_prefix {K V : Type u} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {J : Type*} [Fintype J]
    (size : J → ℕ) (valid : ∀ j, 1 ≤ size j)
    (Q : J → Submodule K (⋀[K]^3 V)) {n a c b : ℕ} (hn : finrank K V = n)
    (room : (∑ j : J, (2*size j+1))+6 ≤ n)
    (models : ∀ (j : J) (m : ℕ), 2*size j+1+m = n → OrbitRelated
      (cubicGroup (H := Fin m → K) (markedTangentPlanes K (valid j))) (Q j))
    (initial : OrdinaryCubicIndependent K (n-(∑ j : J, (2*size j+1))) a c 0)
    (cut : b = 0 ∨ (∑ j : J, (size j*(3*n-8)-loss (size j))) +
      ordinaryCubicNominal n a c 0+(b-1)*4+(3*n-8)*3 < n.choose 3) :
    CubicOrbitRank Q a c b
      ((∑ j : J, (size j*(3*n-8)-loss (size j)))+ordinaryCubicNominal n a c b) := by
  classical
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  let d (j : J) := 2*size j+1
  let t := ∑ j : J, d j
  let ι := Fin t
  let B := ι → K
  let H := Fin (n-t) → K
  let bas := Pi.basisFun K ι
  let enc : (Σ j : J, Fin (d j)) ≃ ι :=
    (Fintype.equivFin _).trans (finCongr (by simp [Fintype.card_sigma,t]))
  let E (j : J) : Fin (d j) ↪ ι :=
    ⟨fun x => enc ⟨j,x⟩,by
      intro x y he
      exact eq_of_heq (Sigma.mk.inj_iff.mp (enc.injective he)).2⟩
  let A (j : J) := TangentSupport K (size j)
  let coord (j : J) : Basis (Fin (d j)) K (A j) := finBasisOfFinrankEq K _ (tangentSupport_dim K _)
  let inc (j : J) : A j →ₗ[K] B := (coord j).constr K (bas ∘ E j)
  have hinj (j : J) : Function.Injective (inc j) := by
    apply (coord j).injective_constr_of_linearIndependent
    exact bas.linearIndependent.comp (E j) (E j).injective
  let support (j : J) := Set.range (E j)
  have hdis : Pairwise fun i j => Disjoint (support i) (support j) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨u,hu⟩ := hx
    obtain ⟨v,hv⟩ := hy
    exact hij (congrArg Sigma.fst (enc.injective (hu.trans hv.symm)))
  let P (j : J) (i : Fin (size j)) := (markedTangentPlanes K (valid j) i).map (inc j)
  have hsub (j : J) (i : Fin (size j)) : P j i ≤ coordinateSpan bas (support j) := by
    apply (Submodule.map_le_iff_le_comap).mpr
    apply le_trans le_top
    rw [← (coord j).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    change inc j (coord j x) ∈ coordinateSpan bas (support j)
    rw [show inc j (coord j x) = bas (E j x) by simp [inc]]
    exact basis_mem_coordinateSpan bas (Set.mem_range_self x)
  have hB : finrank K B = t := finrank_coord K _
  have hH : finrank K H = n-t := finrank_coord K _
  have ht : t+6 ≤ n := room
  have hBH : finrank K (B × H) = n := by rw [Module.finrank_prod,hB,hH]; omega
  have source (j : J) : d j ≤ n := by
    have le : d j ≤ t := Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    omega
  let Q' (j : J) := cubicGroup (H := H) (P j)
  have hm (j : J) : d j+(n-d j) = n := Nat.add_sub_of_le (source j)
  have place (j : J) : OrbitRelated
      (cubicGroup (H := Fin (n-d j) → K) (markedTangentPlanes K (valid j))) (Q' j) := by
    let V0 := Fin (n-d j) → K
    have hv : finrank K (A j × V0) = n := by
      rw [Module.finrank_prod,show finrank K (A j) = d j from tangentSupport_dim K _,
        show finrank K V0 = n-d j from finrank_coord K _,hm]
    let eq := LinearEquiv.ofFinrankEq (A j × V0) (B × H) (hv.trans hBH.symm)
    let f := LinearMap.inl K (A j) V0
    let g := (LinearMap.inl K B H).comp (inc j)
    unfold Q' cubicGroup P
    simp only [← Submodule.map_comp]
    exact embedded_wedge_orbits eq f g LinearMap.inl_injective
      (LinearMap.inl_injective.comp (hinj j)) _ _
  have hd (j : J) : finrank K (Q' j) = size j*(3*n-8)-loss (size j) := by
    rw [← (place j).finrank_eq,markedTangent_rank]
    have hm' : size j*2+1+(n-d j) = n := by
      simpa only [d,Nat.mul_comm] using hm j
    rw [hm']
  have hp : CubicMixedRank (⊥ : Submodule K (⋀[K]^3 H)) a c 0
      (ordinaryCubicNominal (finrank K H) a c 0) := by rw [hH]; exact initial
  have cut' : b = 0 ∨ (∑ j, finrank K (Q' j)) +
      ordinaryCubicNominal (finrank K (B × H)) a c 0+(b-1)*4+
      (3*finrank K (B × H)-8)*3 < (finrank K (B × H)).choose 3 := by
    simp_rw [hd,hBH]
    exact cut
  have out : CubicOrbitRank Q' a c b ((∑ j, finrank K (Q' j)) +
      ordinaryCubicNominal (finrank K (B × H)) a c b) :=
    separated_tangent_frozen_prefix bas support hdis P hsub (by omega) hp cut'
  have out' := out.transport_retemplate
    (LinearEquiv.ofFinrankEq (B × H) V (hBH.trans hn.symm))
    (fun j => (models j (n-d j) (hm j)).symm.trans (place j))
  simp_rw [hd,hBH] at out'
  exact out'


theorem tangent_frozen_family_sound {K V : Type u} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {J : Type*} [Fintype J]
    (hc : BDD.Computations.ComputeOK) (size : J → ℕ) (valid : ∀ j, 1 ≤ size j)
    (Q : J → Submodule K (⋀[K]^3 V)) {n a c b : ℕ} (hn : finrank K V = n)
    (room : (∑ j : J, (2*size j+1))+10 ≤ n)
    (models : ∀ (j : J) (m : ℕ), 2*size j+1+m = n → OrbitRelated
      (cubicGroup (H := Fin m → K) (markedTangentPlanes K (valid j))) (Q j))
    (initial : (a+c)*(3*(n-(∑ j : J, (2*size j+1)))-8) ≤
      (n-(∑ j : J, (2*size j+1))).choose 3)
    (cut : b = 0 ∨ (∑ j : J, (size j*(3*n-8)-loss (size j))) +
      ordinaryCubicNominal n a c 0+(b-1)*4+(3*n-8)*3 < n.choose 3) :
    CubicOrbitRank Q a c b
      ((∑ j : J, (size j*(3*n-8)-loss (size j)))+ordinaryCubicNominal n a c b) := by
  apply tangent_frozen_family_with_prefix size valid Q hn (by omega) models _ cut
  exact ordinary_cubic_prefix_of_computations hc (by omega) initial (Or.inl rfl)

set_option maxHeartbeats 600000 in
/-- Replay the complementary tangent family from its checked frozen-prefix
inequalities. The marked templates are the actual ordered annihilator tuples. -/
theorem sound_complementary_tangent_with {K : Type u} [Field K] [CharZero K]
    {k a b : ℕ} {bs : List BlockMultiplicity} {e : ℤ}
    {step : InternalStep} {child : MixedState} {right : RightSystem}
    {ps : List (BlockMultiplicity × Projection)}
    (hs : (⟨k+2,3,a,b,bs,.tangent,true,e⟩ : MixedState).correlatedSupported = true)
    (hp : (⟨k+2,3,a,b,bs,.tangent,true,e⟩ : MixedState).projections = some ps)
    (core : step.checkCore ⟨k+2,3,a,b,bs,.tangent,true,e⟩ = some (child,right))
    (size : Fin ps.length → ℕ)
    (valid : ∀ i, 1 ≤ size i)
    (budget : (∑ z : ProjectionSlots ps, (size z.1*(3*(k+4)-8)-loss (size z.1))) +
      ordinaryCubicNominal (k+4) (a-step.insideTangents) step.insideTangents (b-step.insideCones) +
      step.insideCones = right.nominal)
    (models : ∀ (i : Fin ps.length), ∃ (M : SplitModel K (Coord K (k+4)) _ _
      (correlatedTemplateAt K (k+2) 3 .tangent true (ps.get i).1.block)
      (correlatedTemplateAt K (k+2) 2 .cone true (ps.get i).1.block)
      (ps.get i).2.right (ps.get i).2.continues)
      (W : Fin (size i) → Submodule K (Coord K (k+4))),
      (∀ j, finrank K (W j) = k+1) ∧ M.right = (⨆ j, wedgePiece (W j) k) ∧
      ∀ m, 2*size i+1+m = k+4 → OrbitRelated
        (cubicGroup (H := Fin m → K) (markedTangentPlanes K (valid i)))
        (⨆ j, wedgePiece (W j).dualAnnihilator 2))
    (witness : ∀ (Q : ProjectionSlots ps → Submodule K (⋀[K]^3 (Dual K (Coord K (k+4))))),
      (∀ z : ProjectionSlots ps, ∀ m, 2*size z.1+1+m = k+4 → OrbitRelated
        (cubicGroup (H := Fin m → K) (markedTangentPlanes K (valid z.1))) (Q z)) →
      CubicOrbitRank Q (a-step.insideTangents) step.insideTangents (b-step.insideCones)
        ((∑ z : ProjectionSlots ps, (size z.1*(3*(k+4)-8)-loss (size z.1))) +
          ordinaryCubicNominal (k+4) (a-step.insideTangents) step.insideTangents (b-step.insideCones)))
    (left : CorrelatedAchieves K child) : CorrelatedAchieves K ⟨k+2,3,a,b,bs,.tangent,true,e⟩ := by
  classical
  let H := Coord K (k+4)
  have hn : finrank K H = k+4 := finrank_coord K _
  choose M W hw hM hQ using models
  let G := ProjectionSlots ps
  let Q (z : G) := ⨆ j, wedgePiece (W z.1 j).dualAnnihilator 2
  have hr := witness Q (fun z => hQ z.1)
  let vol : (⋀[K]^(finrank K H) H) ≃ₗ[K] K :=
    LinearEquiv.ofFinrankEq _ _ (by rw [exteriorPower.finrank_eq,Nat.choose_self,Module.finrank_self])
  obtain ⟨X,hX⟩ := plane_of_dimension (K := K) (H := H) (k+2) (by omega)
  obtain ⟨Y,hY⟩ := plane_of_dimension (K := K) (H := H) (k+1) (by omega)
  obtain ⟨Z,hZ⟩ := plane_of_dimension (K := K) (H := H) k (by omega)
  have wr := dual_cubic_right_tangent_family (G := G) (a := a) (b := b)
    (α := step.insideTangents) (β := step.insideCones) hn X Y Z hX hY hZ
    (fun z => W z.1) (fun z => hw z.1) vol (by omega) hr
  have eq : (fun z : G => ⨆ j, wedgePiece (W z.1 j) k) = fun z => (M z.1).right :=
    funext fun z => (hM z.1).symm
  have cap : (k+4).choose 3 = capacity (k+1) 3 := by
    change ((k+1)+3).choose 3 = ((k+1)+3).choose (k+1)
    exact Nat.choose_symm_add.symm
  rw [hn,cap,budget,eq] at wr
  exact InternalStep.sound_correlated_core (k := k) hn hs hp core M X Y Z hX hY hZ wr left

set_option maxHeartbeats 600000 in
/-- Replay the complementary tangent family from its checked frozen-prefix
inequalities. The marked templates are the actual ordered annihilator tuples. -/
theorem sound_reverse_tangent_with {K : Type u} [Field K] [CharZero K]
    {k a b : ℕ} {bs : List BlockMultiplicity} {e : ℤ}
    {step : InternalStep} {child : MixedState} {right : RightSystem}
    {ps : List (BlockMultiplicity × Projection)}
    (hs : (⟨k+2,3,a,b,bs,.tangent,true,e⟩ : MixedState).correlatedSupported = true)
    (hp : (⟨k+2,3,a,b,bs,.tangent,true,e⟩ : MixedState).projections = some ps)
    (core : step.checkCore ⟨k+2,3,a,b,bs,.tangent,true,e⟩ = some (child,right))
    (size : Fin ps.length → ℕ)
    (labels : ∀ i, (ps.get i).1.block = .multi (size i))
    (valid : ∀ i, 3 ≤ size i)
    (each : ∀ i, 2*size i+1 ≤ k+4)
    (budget : (∑ z : ProjectionSlots ps, (size z.1*(3*(k+4)-8)-loss (size z.1))) +
      ordinaryCubicNominal (k+4) (a-step.insideTangents) step.insideTangents (b-step.insideCones) +
      step.insideCones = right.nominal)
    (witness : ∀ (Q : ProjectionSlots ps → Submodule K (⋀[K]^3 (Dual K (Coord K (k+4))))),
      (∀ z : ProjectionSlots ps, ∀ m, 2*size z.1+1+m = k+4 → OrbitRelated
        (cubicGroup (H := Fin m → K) (markedTangentPlanes K (le_trans (by decide : 1 ≤ 3) (valid z.1)))) (Q z)) →
      CubicOrbitRank Q (a-step.insideTangents) step.insideTangents (b-step.insideCones)
        ((∑ z : ProjectionSlots ps, (size z.1*(3*(k+4)-8)-loss (size z.1))) +
          ordinaryCubicNominal (k+4) (a-step.insideTangents) step.insideTangents (b-step.insideCones)))
    (left : CorrelatedAchieves K child) : CorrelatedAchieves K ⟨k+2,3,a,b,bs,.tangent,true,e⟩ := by
  classical
  let H := Coord K (k+4)
  have hn : finrank K H = k+4 := finrank_coord K _
  have models (i : Fin ps.length) : ∃ (M : SplitModel K H _ _
      (correlatedTemplateAt K (k+2) 3 .tangent true (ps.get i).1.block)
      (correlatedTemplateAt K (k+2) 2 .cone true (ps.get i).1.block)
      (ps.get i).2.right (ps.get i).2.continues)
      (W : Fin (size i) → Submodule K H),
      (∀ j, finrank K (W j) = k+1) ∧ M.right = (⨆ j, wedgePiece (W j) k) ∧
      ∀ m, 2*size i+1+m = k+4 → OrbitRelated
        (cubicGroup (H := Fin m → K) (markedTangentPlanes K (le_trans (by decide : 1 ≤ 3) (valid i))))
        (⨆ j, wedgePiece (W j).dualAnnihilator 2) := by
    have pr := MixedState.projections_mem hp (List.get_mem ps i)
    change localProjection (k+2) 3 .tangent true (ps.get i).1.block = some (ps.get i).2 at pr
    have hv := valid i
    have hr := each i
    rw [labels i] at pr ⊢
    let m := k+4-(size i*2+1)
    have hm : size i*2+m+1 = k+4 := by dsimp [m]; omega
    have hk : size i*2-3+m = k := by omega
    have parts := reverseTangent_replay_model (K := K) (H := H) (a := m) hv (hn.trans hm.symm)
    dsimp only at parts
    rw [hk] at parts
    obtain ⟨M,W,hw,he,hrel⟩ := parts
    have p : (ps.get i).2 =
        ⟨size i*((k+2)*3+1)-loss (size i),size i*3,size i*((k+1)*3+1)-loss (size i),true⟩ := by
      have hLoss : loss (size i) ≤ size i*((k+1)*3+1) := by
        unfold loss
        rw [Nat.mul_assoc,Nat.mul_left_comm 2]
        apply Nat.mul_le_mul_left
        omega
      have hc' : localProjection (k+2) 3 .tangent true (.multi (size i)) =
          some ⟨size i*((k+2)*3+1)-loss (size i),size i*3,
            size i*((k+1)*3+1)-loss (size i),true⟩ := by
        simp [localProjection,LocalBlock.shape,LocalBlock.valid,hv,tangentSize,loss]
        exact ⟨⟨by omega,by omega⟩,hLoss⟩
      rw [hc'] at pr
      exact (Option.some.inj pr).symm
    rw [p]
    refine ⟨M,W,hw,he,fun m' hm' => ?_⟩
    obtain rfl : m' = m := by omega
    exact hrel
  exact sound_complementary_tangent_with hs hp core size
    (fun i => le_trans (by decide : 1 ≤ 3) (valid i)) budget models witness left

set_option maxHeartbeats 600000 in
/-- Replay the complementary tangent family from its checked frozen-prefix
inequalities. The marked templates are the actual ordered annihilator tuples. -/
theorem sound_complementary_tangent_frozen {K : Type u} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) {k a b : ℕ} {bs : List BlockMultiplicity} {e : ℤ}
    {step : InternalStep} {child : MixedState} {right : RightSystem}
    {ps : List (BlockMultiplicity × Projection)}
    (hs : (⟨k+2,3,a,b,bs,.tangent,true,e⟩ : MixedState).correlatedSupported = true)
    (hp : (⟨k+2,3,a,b,bs,.tangent,true,e⟩ : MixedState).projections = some ps)
    (core : step.checkCore ⟨k+2,3,a,b,bs,.tangent,true,e⟩ = some (child,right))
    (size : Fin ps.length → ℕ)
    (valid : ∀ i, 1 ≤ size i)
    (room : (∑ z : ProjectionSlots ps, (2*size z.1+1))+10 ≤ k+4)
    (initial : let m := k+4-(∑ z : ProjectionSlots ps, (2*size z.1+1))
      (a-step.insideTangents+step.insideTangents)*(3*m-8) ≤ m.choose 3)
    (cut : b-step.insideCones = 0 ∨
      (∑ z : ProjectionSlots ps, (size z.1*(3*(k+4)-8)-loss (size z.1))) +
      ordinaryCubicNominal (k+4) (a-step.insideTangents) step.insideTangents 0 +
      (b-step.insideCones-1)*4+(3*(k+4)-8)*3 < (k+4).choose 3)
    (budget : (∑ z : ProjectionSlots ps, (size z.1*(3*(k+4)-8)-loss (size z.1))) +
      ordinaryCubicNominal (k+4) (a-step.insideTangents) step.insideTangents (b-step.insideCones) +
      step.insideCones = right.nominal)
    (models : ∀ (i : Fin ps.length), ∃ (M : SplitModel K (Coord K (k+4)) _ _
      (correlatedTemplateAt K (k+2) 3 .tangent true (ps.get i).1.block)
      (correlatedTemplateAt K (k+2) 2 .cone true (ps.get i).1.block)
      (ps.get i).2.right (ps.get i).2.continues)
      (W : Fin (size i) → Submodule K (Coord K (k+4))),
      (∀ j, finrank K (W j) = k+1) ∧ M.right = (⨆ j, wedgePiece (W j) k) ∧
      ∀ m, 2*size i+1+m = k+4 → OrbitRelated
        (cubicGroup (H := Fin m → K) (markedTangentPlanes K (valid i)))
        (⨆ j, wedgePiece (W j).dualAnnihilator 2))
    (left : CorrelatedAchieves K child) : CorrelatedAchieves K ⟨k+2,3,a,b,bs,.tangent,true,e⟩ := by
  apply sound_complementary_tangent_with hs hp core size valid budget models _ left
  intro Q models'
  have hN : finrank K (Dual K (Coord K (k+4))) = k+4 :=
    Subspace.dual_finrank_eq.trans (finrank_coord K _)
  exact tangent_frozen_family_sound (K := K) hc (fun z : ProjectionSlots ps => size z.1)
    (fun z => valid z.1) Q hN room models' initial cut

set_option maxHeartbeats 600000 in
/-- Replay the complementary tangent family from its checked frozen-prefix
inequalities. The marked templates are the actual ordered annihilator tuples. -/
theorem sound_reverse_tangent_frozen {K : Type u} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) {k a b : ℕ} {bs : List BlockMultiplicity} {e : ℤ}
    {step : InternalStep} {child : MixedState} {right : RightSystem}
    {ps : List (BlockMultiplicity × Projection)}
    (hs : (⟨k+2,3,a,b,bs,.tangent,true,e⟩ : MixedState).correlatedSupported = true)
    (hp : (⟨k+2,3,a,b,bs,.tangent,true,e⟩ : MixedState).projections = some ps)
    (core : step.checkCore ⟨k+2,3,a,b,bs,.tangent,true,e⟩ = some (child,right))
    (size : Fin ps.length → ℕ)
    (labels : ∀ i, (ps.get i).1.block = .multi (size i))
    (valid : ∀ i, 3 ≤ size i)
    (each : ∀ i, 2*size i+1 ≤ k+4)
    (room : (∑ z : ProjectionSlots ps, (2*size z.1+1))+10 ≤ k+4)
    (initial : let m := k+4-(∑ z : ProjectionSlots ps, (2*size z.1+1))
      (a-step.insideTangents+step.insideTangents)*(3*m-8) ≤ m.choose 3)
    (cut : b-step.insideCones = 0 ∨
      (∑ z : ProjectionSlots ps, (size z.1*(3*(k+4)-8)-loss (size z.1))) +
      ordinaryCubicNominal (k+4) (a-step.insideTangents) step.insideTangents 0 +
      (b-step.insideCones-1)*4+(3*(k+4)-8)*3 < (k+4).choose 3)
    (budget : (∑ z : ProjectionSlots ps, (size z.1*(3*(k+4)-8)-loss (size z.1))) +
      ordinaryCubicNominal (k+4) (a-step.insideTangents) step.insideTangents (b-step.insideCones) +
      step.insideCones = right.nominal)
    (left : CorrelatedAchieves K child) : CorrelatedAchieves K ⟨k+2,3,a,b,bs,.tangent,true,e⟩ := by
  apply sound_reverse_tangent_with hs hp core size labels valid each budget _ left
  intro Q models
  have hN : finrank K (Dual K (Coord K (k+4))) = k+4 :=
    Subspace.dual_finrank_eq.trans (finrank_coord K _)
  exact tangent_frozen_family_sound (K := K) hc (fun z : ProjectionSlots ps => size z.1)
    (fun z => le_trans (by decide : 1 ≤ 3) (valid z.1)) Q hN room models initial cut

def reverseTangentSpec (ps : List (BlockMultiplicity × Projection)) (n a c b : ℕ) :
    CubicSpecLiteral :=
  ⟨n,a,c,b,List.ofFn fun i : Fin ps.length =>
    let s := projectionSize i
    ⟨.tangentGroup,s*(3*n-8)-loss s,(ps.get i).1.count,2*s+1,[s,loss s,2,s*2-2]⟩⟩

theorem reverseTangentSpec_nominal (ps : List (BlockMultiplicity × Projection)) (n a c b : ℕ) :
    (reverseTangentSpec ps n a c b).nominal =
      (∑ z : ProjectionSlots ps, ((projectionSize z.1)*(3*n-8)-loss (projectionSize z.1))) +
        ordinaryCubicNominal n a c b := by
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,
    reverseTangentSpec,CubicSpecLiteral.nominal,List.map_ofFn,List.sum_ofFn,Function.comp_apply,
    ordinaryCubicNominal]
  ac_rfl

/-- Check the actual complementary tangent specification and its disjoint
support budget before interpreting the frozen prefix. -/
def reverseTangentMarkedCheck (s : MixedState) (step : InternalStep) (right : RightSystem)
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
    decide (2 ≤ s.degree ∧ s.height = 3 ∧ s.tag = .tangent ∧ s.dual = true ∧
      plan.rule = .frozenPrefix ∧ plan.base = .absorb ∧ plan.seed = none ∧ plan.child = none ∧
      plan.spec = reverseTangentSpec ps n a c b ∧ plan.H = m ∧ plan.t = a ∧ plan.used = R ∧
      (∀ i : Fin ps.length, (ps.get i).1.block = .multi (projectionSize i) ∧
        3 ≤ projectionSize i ∧ 2*projectionSize i+1 ≤ n) ∧
      support+10 ≤ n ∧ (a+c)*(3*m-8) ≤ Nat.fast_choose m 3 ∧
      (b = 0 ∨ R+(b-1)*4+D*3 < Nat.fast_choose n 3) ∧
      plan.spec.nominal+step.insideCones = right.nominal)

theorem reverse_tangent_marked_sound {K : Type*} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) {s child : MixedState} {step : InternalStep}
    {right : RightSystem} {plan : PlanLiteral}
    (hs : s.correlatedSupported = true) (core : step.checkCore s = some (child,right))
    (ok : reverseTangentMarkedCheck s step right plan = true)
    (left : CorrelatedAchieves K child) : CorrelatedAchieves K s := by
  cases hp : s.projections with
  | none => simp [reverseTangentMarkedCheck,hp] at ok
  | some ps =>
    simp only [reverseTangentMarkedCheck,hp,decide_eq_true_eq,← Nat.choose_eq_fast_choose] at ok
    obtain ⟨hq,hh,ht,hd,_,_,_,_,hspec,_,_,_,labels,room,hinit,hcut,hbudget⟩ := ok
    obtain ⟨q,h,a,b,bs,t,d,e⟩ := s
    dsimp only at hq hh ht hd
    subst h t d
    obtain ⟨k,rfl⟩ : ∃ k, q = k+2 := ⟨q-2,by omega⟩
    rw [hspec,reverseTangentSpec_nominal] at hbudget
    rw [reverseTangentSpec_nominal] at hcut
    exact sound_reverse_tangent_frozen hc hs hp core projectionSize
      (fun i => (labels i).1) (fun i => (labels i).2.1) (fun i => (labels i).2.2)
      room hinit hcut hbudget left

/-- Select the marked rule by the actual state and referenced plan. -/
def markedOverride (plans : Array PlanLiteral) : OrdinaryArchive.ExtraOverride :=
  fun s step right link => forwardOverride plans s step right link ||
    (!link.paired && (plans[link.plan]?).any (reverseTangentMarkedCheck s step right))

theorem marked_override_sound {K : Type*} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) (plans : Array PlanLiteral)
    {s child : MixedState} {step : InternalStep} {right : RightSystem} {link : PlanLink}
    (hs : s.correlatedSupported = true) (core : step.checkCore s = some (child,right))
    (ok : markedOverride plans s step right link = true)
    (left : CorrelatedAchieves K child) : CorrelatedAchieves K s := by
  rcases Bool.or_eq_true_iff.mp ok with hf | hr
  · exact forward_override_sound hc plans hs core hf left
  · have ht := (Bool.and_eq_true_iff.mp hr).2
    cases h : plans[link.plan]? with
    | none => simp [h] at ht
    | some p =>
      have hok : reverseTangentMarkedCheck s step right p = true := by
        simpa only [h,Option.any] using ht
      exact reverse_tangent_marked_sound hc hs core hok left

end
end BDD.GeneralDegree.CubicAlternative
