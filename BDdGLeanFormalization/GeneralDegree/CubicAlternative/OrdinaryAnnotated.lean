module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.OrdinaryCore
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.Gr253Plans
public import BDdGLeanFormalization.GeneralDegree.Multiway.RootSoundness
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.DirectPairedReplay
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.PairedOrbitPlan
import Mathlib.Tactic

namespace BDD.GeneralDegree.CubicAlternative

open PacketData Multiway

@[expose] public section

namespace OrdinaryArchive

variable (ps : Array PlanLiteral)

/-- A cubic override must refer to an in-range plan for the exact checked
right descriptor and nominal budget. -/
def ordinaryOverrideCheck (eligible : ℕ → Bool) (s : MixedState) (step : InternalStep)
    (right : RightSystem) (link : PlanLink) : Bool :=
  !link.paired && decide (link.plan < ps.size) && eligible link.plan &&
    decide (internalCubicSpec s step = some ps[link.plan]!.spec ∧
      ps[link.plan]!.spec.nominal+step.insideCones = right.nominal)

theorem ordinary_override_sound {K : Type*} [Field K] [CharZero K]
    {eligible : ℕ → Bool}
    (plans : ∀ i, eligible i = true → OrdinaryCubicIndependent K ps[i]!.spec.n
      ps[i]!.spec.a ps[i]!.spec.c ps[i]!.spec.b)
    {s child : MixedState} {step : InternalStep} {right : RightSystem} {link : PlanLink}
    (hb : s.blocks = []) (core : step.checkCore s = some (child,right))
    (checked : ordinaryOverrideCheck ps eligible s step right link = true)
    (left : CorrelatedAchieves K child) : CorrelatedAchieves K s := by
  simp only [ordinaryOverrideCheck,Bool.and_eq_true,decide_eq_true_eq] at checked
  obtain ⟨⟨⟨_,_⟩,hel⟩,hs,ht⟩ := checked
  have hplan := plans link.plan hel
  have eqn (n a c b : ℕ) :
      (⟨n,a,c,b,[]⟩ : CubicSpecLiteral).nominal = ordinaryCubicNominal n a c b := by
    simp [CubicSpecLiteral.nominal,ordinaryCubicNominal,Nat.mul_comm 4]
  by_cases hd : s.degree = 4
  · have hs' : (⟨s.degree+s.height-1,s.tangents-step.insideTangents,
        s.cones-step.insideCones,step.insideTangents,[]⟩ : CubicSpecLiteral) =
        ps[link.plan]!.spec := by
      apply Option.some.inj
      simpa [internalCubicSpec,hb,hd] using hs
    rw [← hs',eqn] at ht
    rw [← hs'] at hplan
    exact ordinary_core_of_cubic hb core (Or.inl hd) ht (by rw [ite_eq_left hd]; exact hplan) left
  · have hh : s.height = 3 := by
      by_contra hn
      simp [internalCubicSpec,hd,hn] at hs
    have hs' : (⟨s.degree+s.height-1,s.tangents-step.insideTangents,
        step.insideTangents,s.cones-step.insideCones,[]⟩ : CubicSpecLiteral) =
        ps[link.plan]!.spec := by
      apply Option.some.inj
      simpa [internalCubicSpec,hb,hd,hh] using hs
    rw [← hs',eqn] at ht
    rw [← hs'] at hplan
    exact ordinary_core_of_cubic hb core (Or.inr hh) ht (by rw [ite_eq_right hd]; exact hplan) left

/-- The annotated paired terminals of the ordinary fragment have no
paired flags; their actual frames come from the archived cubic plan. -/
def ordinaryPairedOverrideCheck (eligible : ℕ → Bool) (s : MixedState) (t : Terminal)
    (link : PlanLink) : Bool :=
  match t with
  | .paired beta 0 c =>
    link.paired && decide (link.plan < ps.size) && eligible link.plan &&
      Terminal.pairedCore s beta 0 c &&
      decide (pairedCubicSpec s 0 c = some ps[link.plan]!.spec)
  | _ => false

theorem ordinary_paired_override_sound {K : Type*} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) {eligible : ℕ → Bool}
    (plans : ∀ i, eligible i = true → OrdinaryCubicIndependent K ps[i]!.spec.n
      ps[i]!.spec.a ps[i]!.spec.c ps[i]!.spec.b)
    {s : MixedState} {t : Terminal} {link : PlanLink}
    (checked : ordinaryPairedOverrideCheck ps eligible s t link = true) : CorrelatedAchieves K s := by
  cases t with
  | paired beta m c =>
    cases m with
    | succ _ => contradiction
    | zero =>
      simp only [ordinaryPairedOverrideCheck,Bool.and_eq_true,decide_eq_true_eq] at checked
      obtain ⟨⟨⟨⟨_,_⟩,hel⟩,hcore⟩,hs⟩ := checked
      have hp := plans link.plan hel
      by_cases hd : s.degree = 4
      · have hspec : (⟨s.degree+s.height-1,s.tangents,c,0,[]⟩ : CubicSpecLiteral) = ps[link.plan]!.spec := by
          apply Option.some.inj
          simpa [pairedCubicSpec,hd] using hs
        rw [← hspec] at hp
        exact paired_zero_direct_achieves hc hd hcore hp
      · have hh : s.height = 3 := by
          by_contra h
          simp [pairedCubicSpec,hd,h] at hs
        have hspec : (⟨s.degree+2,s.tangents,0,c,[]⟩ : CubicSpecLiteral) = ps[link.plan]!.spec := by
          apply Option.some.inj
          simpa [pairedCubicSpec,hd,hh,show s.degree+3-1=s.degree+2 by omega] using hs
        rw [← hspec] at hp
        exact paired_zero_dual_achieves hc hh hcore hp
  | cone | square | funnel4 | groupedSquare => contradiction

def linkedOrdinaryPrefix (eligible : ℕ → Bool) (j : ℕ) (p : PlanLiteral)
    (spec : CubicSpecLiteral) : Bool :=
  p.child.any fun i => i < j && eligible i && (ps[i]?).any (fun c => c.spec == spec)

theorem linked_ordinary_prefix_sound {K : Type*} [Field K] [CharZero K]
    {eligible : ℕ → Bool}
    (plans : ∀ i, eligible i = true → OrdinaryCubicIndependent K ps[i]!.spec.n
      ps[i]!.spec.a ps[i]!.spec.c ps[i]!.spec.b)
    {j : ℕ} {p : PlanLiteral} (z : CubicSpecLiteral)
    (checked : linkedOrdinaryPrefix ps eligible j p z = true) :
    OrdinaryCubicIndependent K z.n z.a z.c z.b := by
  cases hi : p.child with
  | none => simp [linkedOrdinaryPrefix,hi] at checked
  | some i =>
    cases hp : ps[i]? with
    | none => simp [linkedOrdinaryPrefix,hi,hp] at checked
    | some c =>
      simp only [linkedOrdinaryPrefix,hi,hp,Option.any,Bool.and_eq_true,beq_iff_eq] at checked
      have rwplan : ps[i]! = c := by
        simpa [getElem!_pos, (getElem?_eq_some_iff.mp hp).1] using (getElem?_eq_some_iff.mp hp).2
      have witness := plans i checked.1.2
      rw [rwplan,checked.2] at witness
      exact witness

def annotatedPairedCheck (eligible : ℕ → Bool) (s : MixedState) (t : Terminal)
    (l : PlanLink) : Bool :=
  l.paired && (ps[l.plan]?).any (fun p =>
    positivePairedDirectCheck s t p ||
      (positivePairedWithPrefixCheck (linkedOrdinaryPrefix ps eligible l.plan p) s t p ||
        complementaryPairedPlanCheck s t p))

theorem annotated_paired_sound {K : Type*} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) {eligible : ℕ → Bool}
    (plans : ∀ i, eligible i = true → OrdinaryCubicIndependent K ps[i]!.spec.n
      ps[i]!.spec.a ps[i]!.spec.c ps[i]!.spec.b)
    {s : MixedState} {t : Terminal} {l : PlanLink}
    (checked : annotatedPairedCheck ps eligible s t l = true) : CorrelatedAchieves K s := by
  have ok := (Bool.and_eq_true_iff.mp checked).2
  cases h : ps[l.plan]? with
  | none => simp [h] at ok
  | some p =>
    simp only [h,Option.any,Bool.or_eq_true_iff] at ok
    rcases ok with direct | linked | complementary
    · exact positive_paired_direct_sound hc direct
    · apply positive_paired_with_prefix_sound hc _ linked
      exact linked_ordinary_prefix_sound ps plans
    · exact complementary_paired_plan_sound hc complementary

/-- An annotated correlated path with original scalar checks at every
unannotated step and ordinary cubic semantics at each listed override. -/
abbrev ExtraOverride := MixedState → InternalStep → RightSystem → PlanLink → Bool

def annotatedCheck (extra : ExtraOverride) (eligible : ℕ → Bool) (links : List PlanLink) :
    MixedPath → ℕ → Bool
  | .rankInput _, _ => false
  | .terminal s t, index =>
    (links.all fun l => decide (l.index ≤ index)) &&
      match links.filter (fun l => l.index == index) with
      | [] => (MixedPath.terminal s t).correlatedFullRectClosed && t.check s
      | [l] => ordinaryPairedOverrideCheck ps eligible s t l ||
          annotatedPairedCheck ps eligible s t l
      | _ => false
  | .split s step next, index =>
    let here := links.filter (fun l => l.index == index)
    let accepted := match here with
      | [] => (step.check s).any (fun (child,_) => decide (child = next.state))
      | [l] => (step.checkCore s).any (fun (child,right) =>
          decide (child = next.state) &&
            ((s.blocks.isEmpty && ordinaryOverrideCheck ps eligible s step right l) ||
              extra s step right l))
      | _ => false
    s.correlatedSupported && accepted &&
      annotatedCheck extra eligible links next (index+1)

theorem annotated_sound {K : Type*} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) {extra : ExtraOverride} {eligible : ℕ → Bool}
    (extraSound : ∀ {s step child right link}, s.correlatedSupported = true →
      step.checkCore s = some (child,right) → extra s step right link = true →
      CorrelatedAchieves K child → CorrelatedAchieves K s)
    (plans : ∀ i, eligible i = true → OrdinaryCubicIndependent K ps[i]!.spec.n
      ps[i]!.spec.a ps[i]!.spec.c ps[i]!.spec.b)
    {links : List PlanLink} {p : MixedPath} {index : ℕ}
    (checked : annotatedCheck ps extra eligible links p index = true) : CorrelatedAchieves K p.state := by
  induction p generalizing index with
  | rankInput _ => contradiction
  | terminal s t =>
    simp only [annotatedCheck,Bool.and_eq_true] at checked
    obtain ⟨_,ht⟩ := checked
    cases hl : links.filter (fun l => l.index == index) with
    | nil =>
      rw [hl] at ht
      obtain ⟨hs,hc'⟩ := Bool.and_eq_true_iff.mp ht
      exact MixedPath.sound_correlated_full_rectangular_closed hc
        (p := .terminal s t) hs (show t.check s = true from hc')
    | cons l rest =>
      rcases rest with _|⟨l',ls⟩ <;> rw [hl] at ht
      · rcases Bool.or_eq_true_iff.mp ht with ordinary | marked
        · exact ordinary_paired_override_sound ps hc plans ordinary
        · exact annotated_paired_sound ps hc plans marked
      · contradiction
  | split s step next ih =>
    simp only [annotatedCheck,Bool.and_eq_true] at checked
    obtain ⟨⟨hs,ha⟩,hn⟩ := checked
    have child := ih hn
    cases hl : links.filter (fun l => l.index == index) with
    | nil =>
      rw [hl] at ha
      cases he : step.check s with
      | none => simp [he] at ha
      | some pair =>
        obtain ⟨c,right⟩ := pair
        simp only [he,Option.any,decide_eq_true_eq] at ha
        exact InternalStep.sound_correlated_rectangular hs he (ha ▸ child)
    | cons l rest =>
      rcases rest with _|⟨l',ls⟩
      · rw [hl] at ha
        cases he : step.checkCore s with
        | none => simp [he] at ha
        | some pair =>
          obtain ⟨c,right⟩ := pair
          simp only [he,Option.any,Bool.and_eq_true,decide_eq_true_eq] at ha
          rcases Bool.or_eq_true_iff.mp ha.2 with ho | hm
          · obtain ⟨hb,hp⟩ := Bool.and_eq_true_iff.mp ho
            exact ordinary_override_sound ps plans (List.isEmpty_iff.mp hb) he hp (ha.1 ▸ child)
          · exact extraSound hs he hm (ha.1 ▸ child)
      · rw [hl] at ha
        contradiction


/-- Check the two correlated paths, including their starting states
and choice of left and right annotations. -/
def annotatedRootCheck (extra : ExtraOverride) (eligible : ℕ → Bool) (root : RootLiteral) : Bool :=
  (root.step.check root.key).any
    (fun p => decide (p.1 = root.leftPath.state ∧ p.2 = root.rightPath.state)) &&
    annotatedCheck ps extra eligible (root.links.filter PlanLink.leftSide) root.leftPath 0 &&
    annotatedCheck ps extra eligible (root.links.filter (fun l => !l.leftSide)) root.rightPath 0

theorem annotated_root_sound {K : Type*} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) {extra : ExtraOverride} {eligible : ℕ → Bool}
    (extraSound : ∀ {s step child right link}, s.correlatedSupported = true →
      step.checkCore s = some (child,right) → extra s step right link = true →
      CorrelatedAchieves K child → CorrelatedAchieves K s)
    (plans : ∀ i, eligible i = true → OrdinaryCubicIndependent K ps[i]!.spec.n
      ps[i]!.spec.a ps[i]!.spec.c ps[i]!.spec.b)
    {root : RootLiteral} (checked : annotatedRootCheck ps extra eligible root = true) :
    AchievesRoot K root.key := by
  simp only [annotatedRootCheck,Bool.and_eq_true] at checked
  obtain ⟨⟨hr,hl⟩,hu⟩ := checked
  cases he : root.step.check root.key with
  | none => simp [he] at hr
  | some pair =>
    obtain ⟨l,r⟩ := pair
    simp only [he,Option.any,decide_eq_true_eq] at hr
    exact RootStep.sound_correlated he
      (hr.1 ▸ annotated_sound ps hc extraSound plans hl)
      (hr.2 ▸ annotated_sound ps hc extraSound plans hu)

abbrev ordinaryAnnotatedCheck := @annotatedCheck ps (fun _ _ _ _ => false)
abbrev ordinaryRootCheck := @annotatedRootCheck ps (fun _ _ _ _ => false)

theorem ordinary_annotated_sound {K : Type*} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) {eligible : ℕ → Bool}
    (plans : ∀ i, eligible i = true → OrdinaryCubicIndependent K ps[i]!.spec.n
      ps[i]!.spec.a ps[i]!.spec.c ps[i]!.spec.b)
    {links : List PlanLink} {p : MixedPath} {index : ℕ}
    (checked : ordinaryAnnotatedCheck ps eligible links p index = true) : CorrelatedAchieves K p.state :=
  annotated_sound ps hc (fun _ _ h _ => by contradiction) plans checked

theorem ordinary_root_sound {K : Type*} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) {eligible : ℕ → Bool}
    (plans : ∀ i, eligible i = true → OrdinaryCubicIndependent K ps[i]!.spec.n
      ps[i]!.spec.a ps[i]!.spec.c ps[i]!.spec.b)
    {root : RootLiteral} (checked : ordinaryRootCheck ps eligible root = true) :
    AchievesRoot K root.key :=
  annotated_root_sound ps hc (fun _ _ h _ => by contradiction) plans checked

/-- Follow only in-range, strictly earlier predecessor references. -/
def ordinaryPlanSeedDeps : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel+1, j =>
    match ps[j]? with
    | none => []
    | some p => p.seed.toList ++
      (match p.child with
      | some c => if c < j then ordinaryPlanSeedDeps fuel c else []
      | none => [])

def ordinaryRootSeedDeps (root : RootLiteral) : List ℕ :=
  let used := root.links.flatMap fun l => ordinaryPlanSeedDeps ps (l.plan+1) l.plan
  (List.range 54).filter fun i => used.contains i

end OrdinaryArchive

abbrev ordinaryOverrideCheck := @OrdinaryArchive.ordinaryOverrideCheck allPlans
abbrev ordinary_override_sound := @OrdinaryArchive.ordinary_override_sound allPlans
abbrev ordinaryPairedOverrideCheck := @OrdinaryArchive.ordinaryPairedOverrideCheck allPlans
abbrev ordinary_paired_override_sound := @OrdinaryArchive.ordinary_paired_override_sound allPlans
abbrev ordinaryAnnotatedCheck := @OrdinaryArchive.ordinaryAnnotatedCheck allPlans
abbrev ordinary_annotated_sound := @OrdinaryArchive.ordinary_annotated_sound allPlans

end
end BDD.GeneralDegree.CubicAlternative
