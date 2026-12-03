module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.QuarticReplayPrefix
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.InternalOrbitPlan
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.MarkedDispatch
import Mathlib.Tactic

open Module exteriorPower ExteriorSquare PolynomialRank.Families Set

namespace BDD.GeneralDegree.CubicAlternative

open Multiway SmallBlocks ExteriorOrbit FixedRectangular UnitTransfer PacketData

@[expose] public section

universe u

def quarticStart (direct : Bool) (a c : ℕ) : InternalOrbitLabel [] → ℕ
  | .inl .tangent => a
  | .inl .cone => if direct then c else 0
  | .inl .cofactor => if direct then 0 else c
  | .inl .paired => 0
  | .inr i => i.elim0

private def quarticConeTag (direct : Bool) : RightKind :=
  if direct then .cone else .cofactor

private theorem quartic_prefix_place {K H V : Type u} [Field K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {k a c r : ℕ} (direct : Bool)
    (Q : InternalOrbitLabel [] → Submodule K (⋀[K]^(k+1) H))
    (D : (⋀[K]^(k+1) H) ≃ₗ[K] (⋀[K]^4 V))
    (T : Fin a → Submodule K V) (C : Fin c → Submodule K V)
    (tangent : ∀ i, ∃ g : H ≃ₗ[K] H, (moved (Q (.inl .tangent)) g).map D.toLinearMap =
      wedgePiece (T i) 3)
    (cone : ∀ i, ∃ g : H ≃ₗ[K] H, (moved (Q (.inl (quarticConeTag direct))) g).map D.toLinearMap =
      wedgePiece (C i) 3)
    (rank : r ≤ finrank K ↥((⨆ i, wedgePiece (T i) 3) ⊔ ⨆ i, wedgePiece (C i) 3)) :
    ∃ g : Slot (quarticStart direct a c) → H ≃ₗ[K] H,
      r ≤ finrank K (orbitSum (Q ∘ Sigma.fst) g) := by
  classical
  choose t ht using tangent
  choose c' hc using cone
  let d := quarticStart direct a c
  let j : InternalOrbitLabel [] := .inl (quarticConeTag direct)
  have ja : d (.inl .tangent) = a := rfl
  have jc : d j = c := by cases direct <;> rfl
  have ne : j ≠ .inl .tangent := by cases direct <;> decide
  let g (s : Slot d) : H ≃ₗ[K] H :=
    if e : s.1 = .inl .tangent then t (Fin.cast (by rw [e,ja]) s.2)
    else if e : s.1 = j then c' (Fin.cast (by rw [e,jc]) s.2)
    else LinearEquiv.refl K H
  refine ⟨g,rank.trans (Submodule.finrank_mono ?_) |>.trans_eq (D.finrank_map_eq _ )⟩
  rw [orbitSum,Submodule.map_iSup]
  apply sup_le <;> apply iSup_le
  · intro i
    have le := le_iSup (fun s : Slot d => (moved (Q s.1) (g s)).map D.toLinearMap)
      ⟨.inl .tangent,Fin.cast ja.symm i⟩
    simpa [g,ht] using le
  · intro i
    have le := le_iSup (fun s : Slot d => (moved (Q s.1) (g s)).map D.toLinearMap)
      ⟨j,Fin.cast jc.symm i⟩
    simpa [g,ne,hc,j] using le

private theorem quartic_direct_prefix {K H : Type u} [Field K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H] {a c : ℕ}
    (T : Fin a → Submodule K H) (C : Fin c → Submodule K H)
    (hT : ∀ i, finrank K (T i) = 4) (hC : ∀ i, finrank K (C i) = 3)
    (v : Fin 5 → H) (hv : LinearIndependent K v)
    (Q : InternalOrbitLabel [] → Submodule K (⋀[K]^4 H))
    (hq : ∀ j, Q (.inl j) = j.piece 3 v)
    {r : ℕ} (rank : r ≤ finrank K ↥((⨆ i, wedgePiece (T i) 3) ⊔ ⨆ i, wedgePiece (C i) 3)) :
    ∃ g : Slot (quarticStart true a c) → H ≃ₗ[K] H,
      r ≤ finrank K (orbitSum (Q ∘ Sigma.fst) g) := by
  apply quartic_prefix_place true Q (LinearEquiv.refl K _) T C _ _ rank
  · intro i
    let W := Submodule.span K (range (v ∘ RightKind.tangent.rows 3 false))
    have dw : finrank K W = 4 :=
      (finrank_span_eq_card (hv.comp _ (RightKind.tangent.rows 3 false).injective)).trans
        (Fintype.card_fin _)
    obtain ⟨g,hg⟩ := exists_equiv_map_plane W (T i) (dw.trans (hT i).symm)
    refine ⟨g,?_⟩
    rw [hq]
    change (moved (wedgePiece W 3) g).map LinearMap.id = _
    rw [Submodule.map_id,moved,RankCertificate.map_wedgePiece_equiv,hg]
  · intro i
    let W := Submodule.span K (range (v ∘ RightKind.cone.rows 3 false))
    have dw : finrank K W = 3 :=
      (finrank_span_eq_card (hv.comp _ (RightKind.cone.rows 3 false).injective)).trans
        (Fintype.card_fin _)
    obtain ⟨g,hg⟩ := exists_equiv_map_plane W (C i) (dw.trans (hC i).symm)
    refine ⟨g,?_⟩
    rw [hq]
    change (moved (wedgePiece W 3) g).map LinearMap.id = _
    rw [Submodule.map_id,moved,RankCertificate.map_wedgePiece_equiv,hg]

private theorem quartic_complementary_prefix {K H : Type u} [Field K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H] {k a c : ℕ}
    (hn : finrank K H = k+5)
    (T : Fin a → Submodule K (Dual K H)) (C : Fin c → Submodule K (Dual K H))
    (hT : ∀ i, finrank K (T i) = 4) (hC : ∀ i, finrank K (C i) = 3)
    (v : Fin (k+2) → H) (hv : LinearIndependent K v)
    (Q : InternalOrbitLabel [] → Submodule K (⋀[K]^(k+1) H))
    (hq : ∀ j, Q (.inl j) = j.piece k v)
    {r : ℕ} (rank : r ≤ finrank K ↥((⨆ i, wedgePiece (T i) 3) ⊔ ⨆ i, wedgePiece (C i) 3)) :
    ∃ g : Slot (quarticStart false a c) → H ≃ₗ[K] H,
      r ≤ finrank K (orbitSum (Q ∘ Sigma.fst) g) := by
  let vol : (⋀[K]^(finrank K H) H) ≃ₗ[K] K :=
    LinearEquiv.ofFinrankEq _ _ (by rw [exteriorPower.finrank_eq,Nat.choose_self,finrank_self])
  let D := complementDuality vol (by omega : (k+1)+4 = finrank K H)
  apply quartic_prefix_place false Q D T C _ _ rank
  · intro i
    let W := Submodule.span K (range (v ∘ RightKind.tangent.rows k false))
    have dw : finrank K W = k+1 :=
      (finrank_span_eq_card (hv.comp _ (RightKind.tangent.rows k false).injective)).trans
        (Fintype.card_fin _)
    have dt : finrank K (T i).dualCoannihilator = k+1 := by
      have eq := Subspace.finrank_add_finrank_dualCoannihilator_eq (T i)
      rw [hT,hn] at eq
      omega
    obtain ⟨g,hg⟩ := exists_equiv_map_plane W (T i).dualCoannihilator (dw.trans dt.symm)
    refine ⟨g,?_⟩
    rw [hq]
    change ((wedgePiece W k).map (exteriorPower.map (k+1) g.toLinearMap)).map D.toLinearMap = _
    rw [RankCertificate.map_wedgePiece_equiv,hg]
    exact (map_tangent_complementDuality vol _ _ dt).trans
      (congrArg (fun U => wedgePiece U 3) Subspace.dualCoannihilator_dualAnnihilator_eq)
  · intro i
    let W := Submodule.span K (range v)
    have dw : finrank K W = k+2 := (finrank_span_eq_card hv).trans (Fintype.card_fin _)
    have dc : finrank K (C i).dualCoannihilator = k+2 := by
      have eq := Subspace.finrank_add_finrank_dualCoannihilator_eq (C i)
      rw [hC,hn] at eq
      omega
    obtain ⟨g,hg⟩ := exists_equiv_map_plane W (C i).dualCoannihilator (dw.trans dc.symm)
    refine ⟨g,?_⟩
    rw [hq]
    change ((powerPiece W (k+1)).map (exteriorPower.map (k+1) g.toLinearMap)).map D.toLinearMap = _
    rw [powerPiece_map_linear,hg]
    exact (map_cofactor_complementDuality vol _ _ dc).trans
      (congrArg (fun U => wedgePiece U 3) Subspace.dualCoannihilator_dualAnnihilator_eq)

def quarticPrefixRank (n a c : ℕ) : ℕ :=
  a*(1+4*(n-4))+c*(n-3)

private theorem quartic_prefix_transport {K H V : Type u} [Field K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {a c : ℕ} (e : V ≃ₗ[K] H)
    (T : Fin (a+c) → Submodule K V) (dim : ∀ i, finrank K (T i) = 4)
    (indep : iSupIndep (fun i => wedgePiece (T i) 3)) :
    ∃ (A : Fin a → Submodule K H) (C : Fin c → Submodule K H),
      (∀ i, finrank K (A i) = 4) ∧ (∀ i, finrank K (C i) = 3) ∧
      finrank K ↥((⨆ i, wedgePiece (A i) 3) ⊔ ⨆ j, wedgePiece (C j) 3) =
        quarticPrefixRank (finrank K H) a c := by
  let U (i : Fin (a+c)) := (T i).map e.toLinearMap
  have ud (i : Fin (a+c)) : finrank K (U i) = 4 := (e.finrank_map_eq _).trans (dim i)
  apply quartic_tangent_cone_prefix U ud
  have moved := LinearMap.iSupIndep_map (extEquiv 4 e).toLinearMap (extEquiv 4 e).injective indep
  have eq (i : Fin (a+c)) : (wedgePiece (T i) 3).map (extEquiv 4 e).toLinearMap =
      wedgePiece (U i) 3 := RankCertificate.map_wedgePiece_equiv _ _ _
  rw [← funext eq]
  exact moved

set_option maxHeartbeats 850000 in
theorem unmarked_quartic_right {K H : Type u} [Field K] [Infinite K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H]
    {k h a b alpha beta r : ℕ} (hn : finrank K H = k+1+h) (hh : 3 ≤ h)
    (scope : k = 3 ∨ h = 4)
    (initial : ∃ T : Fin (a-alpha+(if k=3 then b-beta else alpha)) → Submodule K (Fin (k+1+h) → K),
      (∀ i, finrank K (T i) = 4) ∧ iSupIndep (fun i => wedgePiece (T i) 3))
    {ops : List (InternalOrbitLabel [] × ℕ)}
    (plan : orbitExtensionPlan (internalOrbitDims (k+2) h []) (Nat.fast_choose (k+1+h) (k+1))
      (quarticStart (k == 3) (a-alpha) (if k=3 then b-beta else alpha))
      (quarticPrefixRank (k+1+h) (a-alpha) (if k=3 then b-beta else alpha)) ops =
      some (internalOrbitCounts (a-alpha) alpha (b-beta) [],r)) :
    ∃ (X Y Z : Submodule K H), finrank K X = k+2 ∧ finrank K Y = k+1 ∧ finrank K Z = k ∧
      ∃ g : SplitSlots a b alpha beta (ProjectionSlots []) → H ≃ₗ[K] H,
        min ((k+1+h).choose (k+1)) (r+beta) ≤ finrank K ↥(orbitSum
          (splitSlots (fun _ => powerPiece X (k+1)) (fun _ => wedgePiece Y k)
            (fun _ => powerPiece Y (k+1)) (fun _ => wedgePiece Z k)
            (fun i : ProjectionSlots [] => i.1.elim0)) g) := by
  apply internal_right_of_orbit_plan_with hn hh (ps := []) (fun i => i.elim0)
    (fun i => i.elim0) _ plan
  intro v hv
  by_cases direct : k=3
  · subst k
    change (∃ T : Fin (a-alpha+(b-beta)) → Submodule K (Fin (3+1+h) → K),
      (∀ i, finrank K (T i) = 4) ∧ iSupIndep (fun i => wedgePiece (T i) 3)) at initial
    obtain ⟨T,dim,indep⟩ := initial
    let e : (Fin (3+1+h) → K) ≃ₗ[K] H := LinearEquiv.ofFinrankEq _ _ (by rw [finrank_coord,hn])
    obtain ⟨A,C,hA,hC,rank⟩ := quartic_prefix_transport e T dim indep
    rw [hn] at rank
    exact quartic_direct_prefix A C hA hC v hv
      (Sum.elim (fun j => RightKind.piece 3 j v) (fun i => i.elim0)) (fun _ => rfl) rank.ge
  · have eq := scope.resolve_left direct
    subst h
    rw [ite_eq_right direct] at initial
    obtain ⟨T,dim,indep⟩ := initial
    let e : (Fin (k+1+4) → K) ≃ₗ[K] Dual K H :=
      LinearEquiv.ofFinrankEq _ _ (by rw [finrank_coord,Subspace.dual_finrank_eq,hn])
    obtain ⟨A,C,hA,hC,rank⟩ := quartic_prefix_transport e T dim indep
    rw [Subspace.dual_finrank_eq,hn] at rank
    have start : quarticStart (k == 3) (a-alpha) (if k=3 then b-beta else alpha) =
        quarticStart false (a-alpha) alpha := by
      rw [beq_eq_false_iff_ne.mpr direct, ite_eq_right direct]
    rw [start,ite_eq_right direct]
    exact quartic_complementary_prefix (by simpa only [show k+1+4 = k+5 by omega] using hn)
      A C hA hC v hv (Sum.elim (fun j => RightKind.piece k j v) (fun i => i.elim0))
      (fun _ => rfl) rank.ge

/-- All data for an unmarked quartic split are recomputed from its scalar
core and the checked independent predecessor. -/
def unmarkedQuarticCheck (s : MixedState) (step : InternalStep)
    (right : RightSystem) (p : PlanLiteral) : Bool :=
  let q := s.degree
  let h := s.height
  let n := q+h-1
  let A := s.tangents-step.insideTangents
  let direct := q == 5
  let C := if direct then s.cones-step.insideCones else step.insideTangents
  let B := if direct then step.insideTangents else s.cones-step.insideCones
  let base := quarticPrefixRank n A C
  let rank := base+5*B
  let label := if direct then RightKind.cofactor else RightKind.cone
  let ops := if B = 0 then [] else [(.inl label,B)]
  decide (s.blocks = [] ∧ 4 ≤ q ∧ (q = 5 ∨ h = 4) ∧
    p.rule = .orbitExtension ∧ p.seed = none ∧ p.child = none ∧
    p.spec = ⟨n,A,C,B,[]⟩ ∧ rank+step.insideCones = right.nominal) &&
  quarticChunkCheck p.H p.t n (A+C) &&
  decide (orbitExtensionPlan (internalOrbitDims q h []) (Nat.fast_choose n (q-1))
    (quarticStart direct A C) base ops =
      some (internalOrbitCounts A step.insideTangents (s.cones-step.insideCones) [],rank))

set_option maxHeartbeats 850000 in
theorem unmarked_quartic_sound {K : Type u} [Field K] [CharZero K]
    (compute : ExtendedComputeOK) {s child : MixedState} {step : InternalStep}
    {right : RightSystem} {p : PlanLiteral}
    (hs : s.correlatedSupported = true) (core : step.checkCore s = some (child,right))
    (ok : unmarkedQuarticCheck s step right p = true)
    (left : CorrelatedAchieves K child) : CorrelatedAchieves K s := by
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  simp only [unmarkedQuarticCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨empty,hq,scope,_,_,_,_,budget⟩,initial⟩,plan⟩ := ok
  obtain ⟨degree,h,a,b,bs,t,d,e⟩ := s
  dsimp only at hq scope empty
  subst bs
  obtain ⟨k,rfl⟩ : ∃ k, degree = k+2 := ⟨degree-2,by omega⟩
  let H := Coord K (k+1+h)
  have hn : finrank K H = k+1+h := finrank_coord K _
  have dim : k+2+h-1 = k+1+h := by omega
  have bot : (⟨k+2,h,a,b,[],t,d,e⟩ : MixedState).projections = some [] := rfl
  obtain ⟨_,_,_,_,_,_,hh,_,_,_,_,_,_⟩ := step.core_facts core
  have hh' : 3 ≤ h := hh
  have iff5 : (k+2 == 5) = (k == 3) := by
    by_cases hk : k=3
    · simp [hk]
    · have eq : k+2 ≠ 5 := by omega
      simp [beq_eq_false_iff_ne.mpr hk,beq_eq_false_iff_ne.mpr eq]
  simp only [dim,iff5,
    beq_iff_eq,show k+2-1 = k+1 by omega] at initial plan budget
  have actual := quartic_prefix_of_checked_chunk (K := K) compute initial
  obtain ⟨X,Y,Z,hX,hY,hZ,g,hg⟩ :=
    unmarked_quartic_right hn hh' (by omega) actual plan
  rw [budget] at hg
  let M (i : Fin (([] : List (BlockMultiplicity × Projection)).length)) : SplitModel K H _ _
      (correlatedTemplateAt K (k+2) h t d (([] : List (BlockMultiplicity × Projection)).get i).1.block)
      (correlatedTemplateAt K (k+2) (h-1) .cone d (([] : List (BlockMultiplicity × Projection)).get i).1.block)
      (([] : List (BlockMultiplicity × Projection)).get i).2.right
      (([] : List (BlockMultiplicity × Projection)).get i).2.continues := i.elim0
  refine InternalStep.sound_correlated_core hn hs bot core M X Y Z hX hY hZ ⟨g,?_⟩ left
  have emptySlots : (fun i : ProjectionSlots [] => (M i.1).right) = (fun i => i.1.elim0) := by
    funext i
    exact i.1.elim0
  rwa [emptySlots]

def unmarkedQuarticOverride (plans : Array PlanLiteral) : OrdinaryArchive.ExtraOverride :=
  fun s step right link => !link.paired && (plans[link.plan]?).any (unmarkedQuarticCheck s step right)

theorem unmarked_quartic_override_sound {K : Type u} [Field K] [CharZero K]
    (compute : ExtendedComputeOK) (plans : Array PlanLiteral)
    {s child : MixedState} {step : InternalStep} {right : RightSystem} {link : PlanLink}
    (hs : s.correlatedSupported = true) (core : step.checkCore s = some (child,right))
    (ok : unmarkedQuarticOverride plans s step right link = true)
    (left : CorrelatedAchieves K child) : CorrelatedAchieves K s := by
  have check := (Bool.and_eq_true_iff.mp ok).2
  cases h : plans[link.plan]? with
  | none => simp [h] at check
  | some p =>
    simp only [h,Option.any] at check
    exact unmarked_quartic_sound compute hs core check left

end
end BDD.GeneralDegree.CubicAlternative
