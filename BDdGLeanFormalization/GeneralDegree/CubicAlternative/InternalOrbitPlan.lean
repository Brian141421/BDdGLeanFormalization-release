module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.PairedOrbitPlan
public import BDdGLeanFormalization.GeneralDegree.Multiway.InternalSoundness
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.OrdinaryAnnotated
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.RetainedPeel
import Mathlib.Tactic

open Module Set exteriorPower ExteriorSquare PolynomialRank.Families

namespace BDD.GeneralDegree.CubicAlternative

open ExteriorOrbit Multiway FixedRectangular PacketData UnitTransfer SmallBlocks

@[expose] public section

universe u

/-- An ordinary direct cubic tangent prefix can be supplied on the
actual right template in any ambient vector space of the right dimension. -/
theorem direct_tangent_prefix_orbit {K H : Type u} [Field K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H] {n t : ℕ}
    (hn : finrank K H = n) (f : Fin 4 → H) (hf : LinearIndependent K f)
    (initial : OrdinaryCubicIndependent K n t 0 0) :
    ∃ g : Fin t → H ≃ₗ[K] H, t*(3*n-8) ≤
      finrank K (orbitSum (fun _ => RightKind.tangent.piece 2 f) g) := by
  let e : (Fin n → K) ≃ₗ[K] H :=
    LinearEquiv.ofFinrankEq _ _ (by rw [finrank_coord,hn])
  have w := initial.map_equiv e
  rw [Submodule.map_bot] at w
  obtain ⟨T,C,B,hT,_,_,rank⟩ := cubicMixedRank_iff_planes.mp w
  rw [iSup_of_empty (fun i : Fin 0 => wedgePiece (C i) 2),
    iSup_of_empty (fun i : Fin 0 => powerPiece (B i) 3),sup_bot_eq,sup_bot_eq] at rank
  simp only [ordinaryCubicNominal,Nat.zero_mul,Nat.mul_zero,Nat.add_zero] at rank
  let W := Submodule.span K (range (f ∘ RightKind.tangent.rows 2 false))
  have hW : finrank K W = 3 :=
    (finrank_span_eq_card (hf.comp _ (RightKind.tangent.rows 2 false).injective)).trans
      (Fintype.card_fin _)
  choose g hg using fun i => exists_equiv_map_plane W (T i) (hW.trans (hT i).symm)
  refine ⟨g,?_⟩
  change _ ≤ finrank K ↥(⨆ i : Fin t, (wedgePiece W 2).map
    (exteriorPower.map 3 (g i).toLinearMap))
  have forms (i : Fin t) :
      (wedgePiece W 2).map (exteriorPower.map 3 (g i).toLinearMap) = wedgePiece (T i) 2 := by
    rw [RankCertificate.map_wedgePiece_equiv,hg]
  rwa [iSup_congr forms]

/-- Obtain genuine split models in the regular scope. The FIVE boundary
models have their own replay rules. -/
theorem regular_replay_models {K H : Type u} [Field K] [CharZero K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H]
    {k h a b : ℕ} {bs : List BlockMultiplicity} {tag : GroupTag} {dual : Bool} {e : ℤ}
    {step : InternalStep} {child : MixedState} {right : RightSystem}
    {ps : List (BlockMultiplicity × Projection)}
    (hn : finrank K H = k+1+h)
    (hs : (⟨k+2,h,a,b,bs,tag,dual,e⟩ : MixedState).correlatedSupported = true)
    (hp : (⟨k+2,h,a,b,bs,tag,dual,e⟩ : MixedState).projections = some ps)
    (core : step.checkCore ⟨k+2,h,a,b,bs,tag,dual,e⟩ = some (child,right))
    (hchild : child.correlatedSupported = true)
    (hf : ∀ i : Fin ps.length, (ps.get i).1.block ≠ .five) :
    ∀ i : Fin ps.length, Nonempty (SplitModel K H _ _
      (correlatedTemplateAt K (k+2) h tag dual (ps.get i).1.block)
      (correlatedTemplateAt K (k+2) (h-1) .cone dual (ps.get i).1.block)
      (ps.get i).2.right (ps.get i).2.continues) := by
  obtain ⟨p,cs,hps,hcs,hvp,hvc,hh,_,_,_,hc,_,_⟩ := step.core_facts core
  have same := Option.some.inj (hps.symm.trans hp)
  subst p
  let s : MixedState := ⟨k+2,h,a,b,bs,tag,dual,e⟩
  have nbd : ¬ BoundaryCone s := by
    rintro ⟨count,_,_,_,_,_,blocks⟩
    have := MixedState.projections_fst hp
    rw [blocks] at this
    obtain ⟨z,hz,hz'⟩ := List.mem_map.mp (show (⟨.five,count⟩ : BlockMultiplicity) ∈ ps.map Prod.fst by simp [this])
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp hz
    have he := hf j
    rw [hj,hz'] at he
    exact he rfl
  intro i
  have pr := MixedState.projections_mem hp (List.get_mem ps i)
  have dispatch := correlated_support_dispatch (s := s) hs hchild nbd
    (by rw [hc]; rfl) (by rw [hc]; exact ⟨rfl,rfl,rfl⟩) hp (List.get_mem ps i)
  obtain ⟨hlabels,valid,room,regular|⟨he,_,_,_,_⟩⟩ := dispatch
  · have hreg : RegularSupport (ps.get i).1.block.shape.degree
        (ps.get i).1.block.shape.height (k+2) h tag dual := regular
    obtain ⟨eq₁,eq₂⟩ := regular_projection_shape hreg pr
    rw [eq₁,eq₂]
    rcases Bool.or_eq_true_iff.mp hlabels with fixed | multi
    · rw [correlatedTemplateAt_eq_fixed _ _ _ _ _ fixed,
        correlatedTemplateAt_eq_fixed _ _ _ _ _ fixed]
      exact fixed_regular_model fixed hh hn hreg (fun h => hf i h.1)
    · exact multi_regular_model multi valid hh hn hreg room
  · exact False.elim (hf i he)

abbrev InternalOrbitLabel (ps : List (BlockMultiplicity × Projection)) :=
  RightKind ⊕ Fin ps.length

def internalOrbitDims (q h : ℕ) (ps : List (BlockMultiplicity × Projection)) :
    InternalOrbitLabel ps → ℕ
  | .inl j => j.dimension (q-2) (q+h-1)
  | .inr i => (ps.get i).2.right

def internalOrbitCounts (a u v : ℕ) (ps : List (BlockMultiplicity × Projection)) :
    InternalOrbitLabel ps → ℕ
  | .inl .tangent => a
  | .inl .cofactor => u
  | .inl .cone => v
  | .inl .paired => 0
  | .inr i => (ps.get i).1.count

set_option maxHeartbeats 1300000 in
/-- Validate exact right rank by orbit extension in the original exterior
degree. The only datum taken from each actual marked model is its dimension. -/
theorem internal_right_of_orbit_plan_with {K H : Type u} [Field K] [Infinite K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H] {k h a b α β r : ℕ}
    (hn : finrank K H = k+1+h) (hh : 3 ≤ h)
    {ps : List (BlockMultiplicity × Projection)}
    (M : Fin ps.length → Submodule K (⋀[K]^(k+1) H))
    (hM : ∀ i, finrank K (M i) = (ps.get i).2.right)
    {start : InternalOrbitLabel ps → ℕ} {prefixRank : ℕ}
    (initial : ∀ (v : Fin (k+2) → H), LinearIndependent K v →
      ∃ g : Slot start → H ≃ₗ[K] H, prefixRank ≤ finrank K (orbitSum
        (Sum.elim (fun j => RightKind.piece k j v) M ∘ Sigma.fst) g))
    {ops : List (InternalOrbitLabel ps × ℕ)}
    (plan : orbitExtensionPlan (internalOrbitDims (k+2) h ps)
      (Nat.fast_choose (k+1+h) (k+1))
      start prefixRank ops =
      some (internalOrbitCounts (a-α) α (b-β) ps,r)) :
    ∃ (X Y Z : Submodule K H),
      finrank K X = k+2 ∧ finrank K Y = k+1 ∧ finrank K Z = k ∧
      ∃ g : SplitSlots a b α β ((Σ i : Fin ps.length, Fin (ps.get i).1.count)) → H ≃ₗ[K] H,
        min ((k+1+h).choose (k+1)) (r+β) ≤ finrank K ↥(orbitSum
          (splitSlots (fun _ => powerPiece X (k+1)) (fun _ => wedgePiece Y k)
            (fun _ => powerPiece Y (k+1)) (fun _ => wedgePiece Z k)
            (fun i => M i.1)) g) := by
  classical
  let basis := finBasis K H
  let row : Fin (k+2) ↪ Fin (finrank K H) := Fin.castLEEmb (by omega)
  let v : Fin (k+2) → H := basis ∘ row
  have hv : LinearIndependent K v := basis.linearIndependent.comp row row.injective
  let Q : InternalOrbitLabel ps → Submodule K (⋀[K]^(k+1) H) :=
    Sum.elim (fun j => j.piece k v) M
  have hd (j : InternalOrbitLabel ps) :
      internalOrbitDims (k+2) h ps j = finrank K (Q j) := by
    cases j with
    | inl j =>
      have eq := j.piece_dimension k v hv (by omega)
      change RightKind.dimension (k+2-2) (k+2+h-1) j = finrank K (j.piece k v)
      rw [show k+2-2 = k by omega,show k+2+h-1 = k+1+h by omega,← hn]
      exact eq.symm
    | inr j => exact (hM j).symm
  have init := initial v hv
  have checked := orbit_extension_plan_sound (p := k+1) basis Q (by omega) hd
    (by simpa only [hn] using plan) init
  obtain ⟨g,hg⟩ := checked
  let X := Submodule.span K (range v)
  let Y := Submodule.span K (range (v ∘ RightKind.tangent.rows k false))
  let Z := Submodule.span K (range (v ∘ RightKind.cone.rows k false))
  have hX : finrank K X = k+2 :=
    (finrank_span_eq_card hv).trans (Fintype.card_fin _)
  have hY : finrank K Y = k+1 :=
    (finrank_span_eq_card (hv.comp _ (RightKind.tangent.rows k false).injective)).trans
      (Fintype.card_fin _)
  have hZ : finrank K Z = k :=
    (finrank_span_eq_card (hv.comp _ (RightKind.cone.rows k false).injective)).trans
      (Fintype.card_fin _)
  obtain ⟨W,hW,hr⟩ := radial_padding (by omega : k+1 ≤ finrank K H)
    (orbitSum (Q ∘ Sigma.fst) g) β
  rw [exteriorPower.finrank_eq,hn] at hr
  choose gr hgr using fun i => exists_equiv_map_plane Y (W i) (hY.trans (hW i).symm)
  let g' : SplitSlots a b α β ((Σ i : Fin ps.length, Fin (ps.get i).1.count)) → H ≃ₗ[K] H :=
    splitSlots (fun i => g ⟨.inl .cofactor,i⟩) (fun i => g ⟨.inl .tangent,i⟩) gr
      (fun i => g ⟨.inl .cone,i⟩) (fun i => g ⟨.inr i.1,i.2⟩)
  let parts : SplitSlots a b α β (Σ i : Fin ps.length, Fin (ps.get i).1.count) →
      Submodule K (⋀[K]^(k+1) H) :=
    splitSlots (fun _ => powerPiece X (k+1)) (fun _ => wedgePiece Y k)
      (fun _ => powerPiece Y (k+1)) (fun _ => wedgePiece Z k) (fun i => M i.1)
  refine ⟨X,Y,Z,hX,hY,hZ,g',?_⟩
  change _ ≤ finrank K ↥(⨆ i, moved (parts i) (g' i))
  apply (min_le_min le_rfl (Nat.add_le_add_right hg _)).trans
  apply hr.ge.trans
  apply Submodule.finrank_mono
  apply sup_le
  · apply iSup_le
    rintro ⟨j,i⟩
    rcases j with j|j
    · cases j with
      | paired => exact i.elim0
      | cofactor => exact le_iSup (fun j => moved (parts j) (g' j)) (.inl i)
      | tangent => exact le_iSup (fun j => moved (parts j) (g' j)) (.inr (.inl i))
      | cone => exact le_iSup (fun j => moved (parts j) (g' j)) (.inr (.inr (.inr (.inl i))))
    · exact le_iSup (fun j => moved (parts j) (g' j)) (.inr (.inr (.inr (.inr ⟨j,i⟩))))
  · apply iSup_le
    intro i
    have eq : moved (powerPiece Y (k+1)) (gr i) = powerPiece (W i) (k+1) := by
      rw [moved,powerPiece_map_linear,hgr]
    rw [← eq]
    exact le_iSup (fun j => moved (parts j) (g' j)) (.inr (.inr (.inl i)))

theorem internal_right_of_orbit_plan {K H : Type u} [Field K] [Infinite K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H] {k h a b α β r : ℕ}
    (hn : finrank K H = k+1+h) (hh : 3 ≤ h) (scope : k = 2 ∨ h = 3)
    {ps : List (BlockMultiplicity × Projection)}
    (M : Fin ps.length → Submodule K (⋀[K]^(k+1) H))
    (hM : ∀ i, finrank K (M i) = (ps.get i).2.right)
    (initial : OrdinaryCubicIndependent K (k+1+h) (a-α) 0 0)
    {ops : List (InternalOrbitLabel ps × ℕ)}
    (plan : orbitExtensionPlan (internalOrbitDims (k+2) h ps)
      (Nat.fast_choose (k+1+h) (k+1))
      (Sum.elim (Pi.single .tangent (a-α)) (fun _ => 0)) ((a-α)*(3*(k+1+h)-8)) ops =
      some (internalOrbitCounts (a-α) α (b-β) ps,r)) :
    ∃ (X Y Z : Submodule K H),
      finrank K X = k+2 ∧ finrank K Y = k+1 ∧ finrank K Z = k ∧
      ∃ g : SplitSlots a b α β ((Σ i : Fin ps.length, Fin (ps.get i).1.count)) → H ≃ₗ[K] H,
        min ((k+1+h).choose (k+1)) (r+β) ≤ finrank K ↥(orbitSum
          (splitSlots (fun _ => powerPiece X (k+1)) (fun _ => wedgePiece Y k)
            (fun _ => powerPiece Y (k+1)) (fun _ => wedgePiece Z k)
            (fun i => M i.1)) g) := by
  apply internal_right_of_orbit_plan_with hn hh M hM _ plan
  intro v hv
  classical
  let Q : InternalOrbitLabel ps → Submodule K (⋀[K]^(k+1) H) :=
    Sum.elim (fun j => j.piece k v) M
  have tangent : ∃ g : Fin (a-α) → H ≃ₗ[K] H, (a-α)*(3*(k+1+h)-8) ≤
      finrank K (orbitSum (fun _ => RightKind.tangent.piece k v) g) := by
    rcases scope with rfl | rfl
    · exact direct_tangent_prefix_orbit hn v hv initial
    · exact complementary_tangent_prefix_orbit hn v hv initial
  obtain ⟨g,hg⟩ := tangent
  let start : InternalOrbitLabel ps → ℕ := Sum.elim (Pi.single .tangent (a-α)) (fun _ => 0)
  have ht : start (.inl .tangent) = a-α := by simp [start]
  let g₀ (s : Slot start) : H ≃ₗ[K] H :=
    if h : s.1 = .inl .tangent then g (Fin.cast (by rw [h,ht]) s.2)
    else LinearEquiv.refl K H
  refine ⟨g₀,hg.trans (Submodule.finrank_mono (iSup_le fun i => ?_))⟩
  have le := le_iSup (fun j : Slot start => moved (Q j.1) (g₀ j))
    ⟨.inl .tangent,Fin.cast ht.symm i⟩
  simpa [g₀,Q,orbitSum,Function.comp_def] using le

/-- Interpret a checked direct cubic plan on the original labelled orbit family. -/
theorem cubic_family_of_orbit_plan {K H : Type u} [Field K] [Infinite K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H] {h t c b r : ℕ}
    (hn : finrank K H = 3+h) (hh : 3 ≤ h)
    (ps : List (BlockMultiplicity × Projection))
    (Q : Fin ps.length → Submodule K (⋀[K]^3 H))
    (rank : ∀ i, finrank K (Q i) = (ps.get i).2.right)
    (initial : OrdinaryCubicIndependent K (3+h) t 0 0)
    {ops : List (InternalOrbitLabel ps × ℕ)}
    (plan : orbitExtensionPlan (internalOrbitDims 4 h ps) (Nat.fast_choose (3+h) 3)
      (Sum.elim (Pi.single .tangent t) (fun _ => 0)) (t*(3*(3+h)-8)) ops =
      some (internalOrbitCounts t b c ps,r)) :
    CubicOrbitRank (fun z : (Σ i : Fin ps.length, Fin (ps.get i).1.count) => Q z.1) t c b (min ((3+h).choose 3) r) := by
  obtain ⟨X,Y,Z,hX,hY,hZ,g,hg⟩ :=
    internal_right_of_orbit_plan (k := 2) (a := t+b) (b := c) (α := b) (β := 0) hn hh
      (Or.inl rfl) Q rank
      (by simpa using initial) (ops := ops) (by simpa using plan)
  change min ((3+h).choose 3) r ≤ _ at hg
  rw [orbitSum_splitSlots] at hg
  rw [iSup_of_empty (fun i : Fin 0 => moved (powerPiece Y 3) (g (.inr (.inr (.inl i))))),
    sup_bot_eq] at hg
  let g' (z : (Σ i : Fin ps.length, Fin (ps.get i).1.count)) := g (.inr (.inr (.inr (.inr z))))
  refine ⟨g',?_⟩
  have m : CubicMixedRank (orbitSum (fun z : (Σ i : Fin ps.length, Fin (ps.get i).1.count) => Q z.1) g') (t+b-b) (c-0) b
      (min ((3+h).choose 3) r) := by
    apply (cubicMixedRank_iff_planes_with_background _).mpr
    let T (i : Fin (t+b-b)) := Y.map (g (.inr (.inl i))).toLinearMap
    let C (i : Fin (c-0)) := Z.map (g (.inr (.inr (.inr (.inl i))))).toLinearMap
    let B (i : Fin b) := X.map (g (.inl i)).toLinearMap
    refine ⟨T,C,B,fun _ => (LinearEquiv.finrank_map_eq _ _).trans hY,
      fun _ => (LinearEquiv.finrank_map_eq _ _).trans hZ,
      fun _ => (LinearEquiv.finrank_map_eq _ _).trans hX,?_⟩
    have eT (i : Fin (t+b-b)) : wedgePiece (T i) 2 = moved (wedgePiece Y 2) (g (.inr (.inl i))) :=
      (RankCertificate.map_wedgePiece_equiv _ _ _).symm
    have eC (i : Fin (c-0)) : wedgePiece (C i) 2 =
        moved (wedgePiece Z 2) (g (.inr (.inr (.inr (.inl i))))) :=
      (RankCertificate.map_wedgePiece_equiv _ _ _).symm
    have eB (i : Fin b) : powerPiece (B i) 3 = moved (powerPiece X 3) (g (.inl i)) :=
      (powerPiece_map_linear _ _ _).symm
    rw [iSup_congr eT,iSup_congr eC,iSup_congr eB]
    have reorder (A B C D : Submodule K (⋀[K]^3 H)) :
        A ⊔ ((B ⊔ C) ⊔ D) = (D ⊔ B ⊔ C) ⊔ A := by ac_rfl
    rw [reorder]
    exact hg
  simpa only [Nat.add_sub_cancel,Nat.sub_zero] using m

def internalPlanOps (ps : List (BlockMultiplicity × Projection)) (direct : Bool) :
    List (List ℕ) → Option (List (InternalOrbitLabel ps × ℕ))
  | [] => some []
  | [0,i,count] :: rest =>
    if h : i < ps.length then (internalPlanOps ps direct rest).map ((.inr ⟨i,h⟩,count) :: ·)
    else none
  | [1,count] :: rest =>
    (internalPlanOps ps direct rest).map ((.inl (if direct then .cone else .cofactor),count) :: ·)
  | [2,count] :: rest =>
    (internalPlanOps ps direct rest).map ((.inl (if direct then .cofactor else .cone),count) :: ·)
  | _ => none

def internalOrbitPlanCheck (s : MixedState) (step : InternalStep)
    (right : RightSystem) (p : PlanLiteral) : Bool :=
  match s.projections with
  | none => false
  | some ps =>
    let q := s.degree
    let h := s.height
    let n := q+h-1
    let t := s.tangents-step.insideTangents
    let r := t*(3*n-8)
    decide (q = 4 ∨ h = 3) && decide (10 ≤ n ∧ 2 ≤ q ∧
      (∀ i : Fin ps.length, (ps.get i).1.block ≠ .five) ∧
      p.rule = .orbitExtension ∧ p.seed = none ∧ p.child = none ∧
      internalCubicSpec s step = some p.spec ∧ p.H = n ∧ p.t = t ∧
      r ≤ Nat.fast_choose n 3 ∧ p.spec.nominal+step.insideCones = right.nominal) &&
      (internalPlanOps ps (q == 4) p.extension).any fun ops =>
        decide (orbitExtensionPlan (internalOrbitDims q h ps) (Nat.fast_choose n (q-1))
          (Sum.elim (Pi.single .tangent t) (fun _ => 0)) r ops =
          some (internalOrbitCounts t step.insideTangents (s.cones-step.insideCones) ps,
            p.spec.nominal))

set_option maxHeartbeats 1300000 in
theorem internal_orbit_plan_sound {K : Type u} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) {s child : MixedState} {step : InternalStep}
    {right : RightSystem} {p : PlanLiteral}
    (hs : s.correlatedSupported = true) (core : step.checkCore s = some (child,right))
    (ok : internalOrbitPlanCheck s step right p = true)
    (left : CorrelatedAchieves K child) : CorrelatedAchieves K s := by
  classical
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  cases hp : s.projections with
  | none => simp [internalOrbitPlanCheck,hp] at ok
  | some ps =>
    cases hOps : internalPlanOps ps (s.degree == 4) p.extension with
    | none => simp [internalOrbitPlanCheck,hp,hOps] at ok
    | some ops =>
      simp only [internalOrbitPlanCheck,hp,hOps,Option.any,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨⟨scope,hn,hq,hf,_,_,_,_,_,_,room,budget⟩,plan⟩ := ok
      obtain ⟨degree,h,a,b,bs,tag,d,e⟩ := s
      dsimp only at hq scope hn room
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hq
      simp only [Nat.add_comm 2 k] at hs core hp scope hn room plan ⊢
      let H := Coord K (k+1+h)
      have hd : finrank K H = k+1+h := finrank_coord K _
      obtain ⟨_,_,_,_,_,_,hh,_,_,_,_,_,_⟩ := step.core_facts core
      change 3 ≤ h at hh
      have hchild : child.correlatedSupported = true := by
        obtain ⟨_,_,_,hchild,_⟩ := left
        exact hchild
      let M (i : Fin ps.length) := (regular_replay_models hd hs hp core hchild hf i).some
      have hM (i : Fin ps.length) : finrank K (M i).right = (ps.get i).2.right := (M i).right_dim
      have dim : k+2+h-1 = k+1+h := by omega
      have pref : OrdinaryCubicIndependent K (k+1+h) (a-step.insideTangents) 0 0 := by
        apply ordinary_cubic_prefix_of_computations hc (by omega) _ (Or.inl rfl)
        simpa [dim,Nat.choose_eq_fast_choose] using room
      have plan' : orbitExtensionPlan (internalOrbitDims (k+2) h ps) (Nat.fast_choose (k+1+h) (k+1))
          (Sum.elim (Pi.single .tangent (a-step.insideTangents)) (fun _ => 0))
          ((a-step.insideTangents)*(3*(k+1+h)-8)) ops =
          some (internalOrbitCounts (a-step.insideTangents) step.insideTangents
            (b-step.insideCones) ps,p.spec.nominal) := by
        simpa only [dim,show k+2-1 = k+1 by omega] using plan
      obtain ⟨X,Y,Z,hX,hY,hZ,g,hg⟩ := internal_right_of_orbit_plan hd hh (by omega)
        (fun i => (M i).right) hM pref plan'
      exact InternalStep.sound_correlated_core hd hs hp core M X Y Z hX hY hZ
        ⟨g,by simpa only [← budget,capacity] using hg⟩ left

def internalOrbitOverride (ps : Array PlanLiteral) : OrdinaryArchive.ExtraOverride :=
  fun s step right link => !link.paired && (ps[link.plan]?).any (internalOrbitPlanCheck s step right)

theorem internal_orbit_override_sound {K : Type u} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) (ps : Array PlanLiteral)
    {s child : MixedState} {step : InternalStep} {right : RightSystem} {link : PlanLink}
    (hs : s.correlatedSupported = true) (core : step.checkCore s = some (child,right))
    (ok : internalOrbitOverride ps s step right link = true)
    (left : CorrelatedAchieves K child) : CorrelatedAchieves K s := by
  have check := (Bool.and_eq_true_iff.mp ok).2
  cases h : ps[link.plan]? with
  | none => simp [h] at check
  | some p =>
    simp only [h,Option.any] at check
    exact internal_orbit_plan_sound hc hs core check left

end
end BDD.GeneralDegree.CubicAlternative
