module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.FrozenFamily
public import BDdGLeanFormalization.GeneralDegree.Multiway.InternalSoundness
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.MarkedRight
import Mathlib.Tactic

open Module exteriorPower ExteriorSquare

namespace BDD.GeneralDegree.CubicAlternative

open Multiway SmallBlocks UnitTransfer FixedRectangular

@[expose] public section

universe u

/-- The canonical frozen block is an ambient placement of the actual
enhancement on any compatible set of motion coordinates. -/
theorem forwardCubicSpace_related {K H : Type u} [Field K] [AddCommGroup H] [Module K H]
    [FiniteDimensional K H] {s r : ℕ} (hs : 1 ≤ s) (hm : s ≤ r)
    (hn : finrank K H = s*2+r) (hsn : 3*s ≤ finrank K H) :
    OrbitRelated ((PairFamily.forward (K := K) hs).enhancement (forwardDirections hm))
      (forwardCubicSpace (K := K) (H := H) hs hsn) := by
  let m := finrank K H-3*s
  have he : r = s+m := by dsimp [m]; omega
  subst r
  let V := (Ax s → K) × (Fin s → K)
  let W := Fin m → K
  let e : (V × W) ≃ₗ[K] H := LinearEquiv.ofFinrankEq _ _ (by
    simp [V,W,m,Module.finrank_prod,Module.finrank_fintype_fun_eq_card,Ax]
    omega)
  let f := motionSupportEquiv K (Ax s → K) s m
  refine ⟨f.trans e,?_⟩
  change _ = ((_ : Submodule K (⋀[K]^3 ((Ax s → K) × (Fin (s+m) → K)))).map
    (exteriorPower.map 3 f.toLinearMap)).map (exteriorPower.map 3 e.toLinearMap)
  rw [← Submodule.map_comp,← exteriorPower.map_comp]
  rfl

/-- In a primal degree-four split the actual enhanced forward block has
zero left trace and the canonical whole enhancement as its cubic right orbit. -/
theorem forwardEnhanced_replay_model {K H : Type u} [Field K] [CharZero K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H] {s h : ℕ}
    (hs : 3 ≤ s) (hn : finrank K H = 3+h) (hsn : 3*s ≤ finrank K H) :
    ∃ M : SplitModel K H _ _
      (correlatedTemplateAt K 4 h .enhanced false (.multi s))
      (correlatedTemplateAt K 4 (h-1) .cone false (.multi s))
      (s*(h+1)+loss s) false,
      M.left = ⊥ ∧ OrbitRelated M.right (forwardCubicSpace (K := K) (H := H) (by omega) hsn) := by
  let r := h+1-(s*2-2)
  have hm : s ≤ r := by dsimp [r]; omega
  have hd : finrank K H = s*2+r := by dsimp [r]; omega
  let P := PairFamily.forward (K := K) (s := s) (show 1 ≤ s by omega)
  let v : Fin s → Fin r → K := forwardDirections hm
  let M := P.enhancedSplit (W := Coord K (4+(h-1))) 0 h (by omega) v
    (forwardDirections_injective hm)
  have hP : P.enhancedTemplate (q := 4) (h := h) (by decide) (by omega) v =
      correlatedTemplateAt K 4 h .enhanced false (.multi s) := by
    simp only [correlatedTemplateAt, Bool.false_eq_true, ite_false, forwardTemplateAt,
      dite_eq_left hs, dite_eq_left (show 3 ≤ 4 by decide), dite_eq_left (show s ≤ h + 1 - (s*2-2) from hm)]
    rfl
  let N : SplitModel K ((Ax s → K) × (Fin r → K)) _ _
      (correlatedTemplateAt K 4 h .enhanced false (.multi s))
      (correlatedTemplateAt K 4 (h-1) .cone false (.multi s)) (s*(h+1)+loss s) false :=
    ⟨M.left,M.right,hP ▸ M.parentOrbit,M.right_dim,by simp⟩
  let f : ((Ax s → K) × (Fin r → K)) ≃ₗ[K] H :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_prod,finrank_coord,finrank_coord,hd])
  let T := N.place f
  refine ⟨T,?_,?_⟩
  · change (⊥ : Submodule K (⋀[K]^4 ((Ax s → K) × (Fin r → K)))).map _ = _
    rw [Submodule.map_bot]
  · have hf : OrbitRelated N.right T.right := ⟨f,rfl⟩
    exact hf.symm.trans (forwardCubicSpace_related (K := K) (by omega) hm hd hsn)

/-- Transport the ordinary configuration along an ambient equivalence,
allowing an independent change of representative for each marked orbit. -/
theorem CubicOrbitRank.transport_retemplate {K H V : Type u} [Field K]
    [AddCommGroup H] [Module K H] [AddCommGroup V] [Module K V]
    {J : Type*} {Q : J → Submodule K (⋀[K]^3 H)} {R : J → Submodule K (⋀[K]^3 V)}
    {a c b rank : ℕ} (h : CubicOrbitRank Q a c b rank) (e : H ≃ₗ[K] V)
    (hrel : ∀ j, OrbitRelated (R j) (Q j)) : CubicOrbitRank R a c b rank := by
  classical
  obtain ⟨g,hg⟩ := h
  choose f hf using hrel
  have he : ExteriorOrbit.orbitSum R (fun j => (f j).trans ((g j).trans e)) =
      (ExteriorOrbit.orbitSum Q g).map (exteriorPower.map 3 e.toLinearMap) := by
    unfold ExteriorOrbit.orbitSum
    rw [Submodule.map_iSup]
    apply iSup_congr
    intro j
    rw [← exterior_submodule_map_trans,hf,exterior_submodule_map_trans]
  exact ⟨_,he.symm ▸ hg.map_equiv e⟩

/-- Replacing each labelled template by a member of its ambient orbit
preserves the attainable cubic ranks. -/
theorem CubicOrbitRank.of_related {K H : Type u} [Field K] [AddCommGroup H] [Module K H]
    {J : Type*} {Q R : J → Submodule K (⋀[K]^3 H)} {a c b rank : ℕ}
    (hrel : ∀ j, OrbitRelated (Q j) (R j))
    (h : CubicOrbitRank R a c b rank) : CubicOrbitRank Q a c b rank :=
  h.transport_retemplate (LinearEquiv.refl K H) hrel

set_option maxHeartbeats 350000 in
/-- Replay an actual degree-four forward-enhanced split from a cubic rank
on its canonical labelled blocks. The scalar core supplies the signed budget. -/
theorem sound_forward_enhanced_cubic {K : Type u} [Field K] [CharZero K]
    {h a b : ℕ} {bs : List BlockMultiplicity} {e : ℤ}
    {step : InternalStep} {child : MixedState} {right : RightSystem}
    {ps : List (BlockMultiplicity × Projection)}
    (hs : (⟨4,h,a,b,bs,.enhanced,false,e⟩ : MixedState).correlatedSupported = true)
    (hp : (⟨4,h,a,b,bs,.enhanced,false,e⟩ : MixedState).projections = some ps)
    (checked : step.checkCore ⟨4,h,a,b,bs,.enhanced,false,e⟩ = some (child,right))
    (size : Fin ps.length → ℕ)
    (labels : ∀ i, (ps.get i).1.block = .multi (size i))
    (valid : ∀ i, 3 ≤ size i)
    (room : ∀ i, 3*size i ≤ 3+h)
    {rank : ℕ} (budget : rank+step.insideCones = right.nominal)
    (witness : CubicOrbitRank (H := Coord K (3+h))
      (fun z : Σ i : Fin ps.length, Fin (ps.get i).1.count =>
        forwardCubicSpace (K := K) (s := size z.1) (by have := valid z.1; omega)
          (by rw [finrank_coord]; exact room z.1))
      (a-step.insideTangents) (b-step.insideCones) step.insideTangents rank)
    (left : CorrelatedAchieves K child) : CorrelatedAchieves K ⟨4,h,a,b,bs,.enhanced,false,e⟩ := by
  classical
  let H := Coord K (3+h)
  have hn : finrank K H = 3+h := finrank_coord K _
  have models (i : Fin ps.length) : ∃ M : SplitModel K H _ _
      (correlatedTemplateAt K 4 h .enhanced false (ps.get i).1.block)
      (correlatedTemplateAt K 4 (h-1) .cone false (ps.get i).1.block)
      (ps.get i).2.right (ps.get i).2.continues,
      OrbitRelated M.right (forwardCubicSpace (K := K) (s := size i) (by have := valid i; omega)
        (by rw [hn]; exact room i)) := by
    have pr := MixedState.projections_mem hp (List.get_mem ps i)
    change localProjection 4 h .enhanced false (ps.get i).1.block = some (ps.get i).2 at pr
    have hv := valid i
    have hh := room i
    rw [labels i] at pr ⊢
    simp [localProjection,LocalBlock.shape,LocalBlock.valid,hv] at pr
    obtain ⟨M,_,hM⟩ := forwardEnhanced_replay_model (K := K) hv hn (by rwa [hn])
    let R := size i*(h+1)+loss (size i)
    have he : (ps.get i).2 = ⟨R,0,R,false⟩ := pr.2.2.symm
    rw [he]
    exact ⟨M,hM⟩
  choose M hM using models
  let G := Σ i : Fin ps.length, Fin (ps.get i).1.count
  let R (j : G) := (M j.1).right
  have hr : CubicOrbitRank R (a-step.insideTangents) (b-step.insideCones)
      step.insideTangents rank :=
    CubicOrbitRank.of_related (fun j : G => hM j.1) witness
  obtain ⟨_,_,_,_,_,_,hh,_,_,_,_,_,_⟩ := step.core_facts checked
  have hh' : 3 ≤ h := hh
  obtain ⟨X,hX⟩ := plane_of_dimension (K := K) (H := H) 4 (by omega)
  obtain ⟨Y,hY⟩ := plane_of_dimension (K := K) (H := H) 3 (by omega)
  obtain ⟨Z,hZ⟩ := plane_of_dimension (K := K) (H := H) 2 (by omega)
  have wr := direct_cubic_right_orbit_family (a := a) (b := b) (α := step.insideTangents) (β := step.insideCones)
    (by omega) X Y Z hX hY hZ R hr
  rw [hn,budget] at wr
  exact InternalStep.sound_correlated_core (k := 2) (tag := .enhanced) (dual := false) hn hs hp checked M X Y Z hX hY hZ wr left

end
end BDD.GeneralDegree.CubicAlternative
