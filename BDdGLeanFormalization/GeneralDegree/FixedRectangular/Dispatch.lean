module

public import BDdGLeanFormalization.GeneralDegree.FixedRectangular.FiveBoundary
import Mathlib.Tactic

/-! Turning the original per-block support bounds into placed split models. -/

open Module exteriorPower ExteriorSquare

namespace BDD.GeneralDegree.FixedRectangular

open UnitTransfer SmallBlocks

@[expose] public section

def RegularSupport (d c q h : ℕ) (tag : GroupTag) (dual : Bool) : Prop :=
  match tag,dual with
  | .tangent,false => d+1 ≤ q ∧ c ≤ h
  | .tangent,true => c+2 ≤ q ∧ d ≤ h
  | .cone,false => d+2 ≤ q ∧ c ≤ h+1
  | .cone,true => c+2 ≤ q ∧ d ≤ h+1
  | .enhanced,false => d+2 ≤ q ∧ c ≤ h
  | .enhanced,true => False

def projectedRight (s l k h : ℕ) : GroupTag → ℕ
  | .tangent => s*tangentSize (k+1) h-l
  | .cone => s*(h+1)
  | .enhanced => s*(h+1)+l

def continuesRegular : GroupTag → Bool
  | .tangent => true
  | _ => false

universe u
variable {K X H : Type u} [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup H] [Module K H] [FiniteDimensional K H]

set_option maxHeartbeats 1800000 in
theorem Configuration.regular_split {t s c l k h : ℕ}
    (S : Configuration K X (t+1) s c l) {tag : GroupTag} {dual : Bool}
    (hs : RegularSupport (t+2) c (k+2) h tag dual) (hh : 3 ≤ h)
    (hn : finrank K H = (k+1)+h) :
    Nonempty (SplitModel K H _ _
      (S.template (k+2) h tag dual) (S.template (k+2) (h-1) .cone dual)
      (projectedRight (s+1) l k h tag) (continuesRegular tag)) := by
  cases tag <;> cases dual
  · obtain ⟨hd,hc⟩ := hs
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (show t+1 ≤ k by omega)
    have he : k = t+a+1 := by omega
    clear ha
    subst k
    let b := h-c
    have eb : c+b=h := by omega
    let E := S.extended a b
    let m := S.tangent_split a b h (by omega) eb
    let e : Coordinates K X (a+b) ≃ₗ[K] H :=
      LinearEquiv.ofFinrankEq _ _ (by rw [E.ambient, hn]; omega)
    have h₁ : t+2 ≤ t+a+1+2 := by omega
    have h₂ : t+3 ≤ t+a+1+2 := by omega
    have h₃ : c ≤ h-1+1 := by omega
    simpa only [Configuration.template, dite_eq_left h₁, dite_eq_left h₂, dite_eq_left hc,
      dite_eq_left h₃, projectedRight, continuesRegular, tangentSize] using
      (show Nonempty _ from ⟨m.place e⟩)
  · obtain ⟨hd,hc⟩ := hs
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (show c ≤ k by omega)
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hc
    have eh : h=t+a+2 := by omega
    clear ha
    subst h
    let E := S.extended a (b+1)
    let m := S.dualTangent_split a b
    let e : Dual K (Coordinates K X (a+(b+1))) ≃ₗ[K] H :=
      LinearEquiv.ofFinrankEq _ _ (by rw [Subspace.dual_finrank_eq, E.ambient, hn]; omega)
    rw [show t+a+2-1 = t+a+1 by omega]
    simpa only [Configuration.template, dite_eq_left (show c+1 ≤ c+b+2 by omega),
      dite_eq_left (show c+2 ≤ c+b+2 by omega), dite_eq_left (show t+2 ≤ t+a+2 by omega),
      projectedRight, continuesRegular, tangentSize] using
      (show Nonempty _ from ⟨m.place e⟩)
  · obtain ⟨hd,hc⟩ := hs
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (show t+2 ≤ k by omega)
    have ek : k=t+a+2 := by omega
    clear ha
    subst k
    let b := h+1-c
    let E := S.extended a b
    let m := S.cone_split (W := Coord K (t+a+4+(h-1))) a b h (by omega)
    let e : Coordinates K X (a+b) ≃ₗ[K] H :=
      LinearEquiv.ofFinrankEq _ _ (by rw [E.ambient, hn]; omega)
    have h₁ : t+3 ≤ t+a+2+2 := by omega
    rw [Configuration.template, dite_eq_left h₁, dite_eq_left hc]
    exact ⟨⟨(m.place e).left,(m.place e).right,(m.place e).parentOrbit,
      (m.place e).right_dim, by simp [continuesRegular]⟩⟩
  · obtain ⟨hd,hc⟩ := hs
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (show c ≤ k by omega)
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (show t+1 ≤ h by omega)
    have eh : h=t+a+1 := by omega
    clear ha
    subst h
    let E := S.extended a b
    let m := S.dualCone_split (W := Coord K (c+b+2+(t+a+1-1))) a b
    let e : Dual K (Coordinates K X (a+b)) ≃ₗ[K] H :=
      LinearEquiv.ofFinrankEq _ _ (by rw [Subspace.dual_finrank_eq, E.ambient, hn]; omega)
    rw [Configuration.template, dite_eq_left (show c+2 ≤ c+b+2 by omega),
      dite_eq_left (show t+2 ≤ t+a+1+1 by omega)]
    exact ⟨⟨(m.place e).left,(m.place e).right,(m.place e).parentOrbit,
      (m.place e).right_dim, by simp [continuesRegular]⟩⟩
  · obtain ⟨hd,hc⟩ := hs
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (show t+2 ≤ k by omega)
    have ek : k=t+a+2 := by omega
    clear ha
    subst k
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hc
    let E := S.extended a b
    let m := S.enhanced_split (W := Coord K (t+a+4+(c+b-1))) a b
    let e : (Coordinates K X (a+b) × K) ≃ₗ[K] H :=
      LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_prod, Module.finrank_self, E.ambient, hn]; omega)
    simp only [Configuration.template, dite_eq_left (show t+3 ≤ t+a+2+2 by omega),
      dite_eq_left (show c ≤ c+b by omega)]
    exact ⟨⟨(m.place e).left,(m.place e).right,(m.place e).parentOrbit,
      (m.place e).right_dim, by simp [continuesRegular]⟩⟩
  · exact False.elim hs


/-- The canonical ordered primal seed for each supported fixed label. -/
noncomputable def fixedSeed (L : Type*) [Field L] [CharZero L] (label : LocalBlock)
    (hf : label.fixed = true) :
    Configuration L (Fin (label.shape.degree+label.shape.height) → L)
      (label.shape.degree-2+1) (label.shape.planes-1) label.shape.height label.shape.loss :=
  match label with
  | .unit => ofUnit (seedConfiguration L)
  | .five => ofThree (SmallBlocks.Five.configuration L)
  | .two => ofThree (SmallBlocks.Two.configuration L)
  | .four => four L
  | .multi _ | .reverseMulti _ => False.elim (by contradiction)

theorem fixedSeed_template (L : Type*) [Field L] [CharZero L] {label : LocalBlock}
    (hf : label.fixed = true) {q h : ℕ} {tag : GroupTag} {dual : Bool}
    (hh : ¬ (label = .five ∧ q = 4 ∧ 5 ≤ h ∧ tag = .cone ∧ dual = false)) :
    fixedTemplateAt L q h tag dual label = (fixedSeed L label hf).template q h tag dual := by
  cases label with
  | unit | two | four => rfl
  | five =>
    simp only [true_and] at hh
    rw [fixedTemplateAt, dite_eq_right hh]
    rfl
  | multi _ | reverseMulti _ => contradiction

theorem fixedSeed_cone_orbit (L : Type*) [Field L] [CharZero L] {label : LocalBlock}
    (hf : label.fixed = true) (q h : ℕ) (dual : Bool) :
    OrbitRelated (p := q) ((fixedSeed L label hf).template q h .cone dual)
      (fixedTemplateAt L q h .cone dual label) := by
  by_cases hb : label = .five ∧ q = 4 ∧ 5 ≤ h ∧ GroupTag.cone = .cone ∧ dual = false
  · obtain ⟨rfl,rfl,hh,_,rfl⟩ := hb
    exact fiveCone_related L hh
  · rw [fixedSeed_template L hf hb]
    exact ⟨LinearEquiv.refl L _, by simp⟩

/-- Place a regular supported label by its certified seed, with the original
retained cone representative where the FIVE boundary requires it. -/
theorem fixed_regular_model {L U : Type u} [Field L] [CharZero L] [AddCommGroup U] [Module L U]
    [FiniteDimensional L U] {k h : ℕ} {label : LocalBlock} {tag : GroupTag} {dual : Bool}
    (hf : label.fixed = true) (hh : 3 ≤ h) (hn : finrank L U = k+1+h)
    (hs : RegularSupport label.shape.degree label.shape.height (k+2) h tag dual)
    (hb : ¬ (label = .five ∧ k+2 = 4 ∧ 5 ≤ h ∧ tag = .cone ∧ dual = false)) :
    Nonempty (SplitModel L U _ _ (fixedTemplateAt L (k+2) h tag dual label)
      (fixedTemplateAt L (k+2) (h-1) .cone dual label)
      (projectedRight label.shape.planes label.shape.loss k h tag) (continuesRegular tag)) := by
  have hd : label.shape.degree-2+2 = label.shape.degree := by
    cases label <;> (first | rfl | contradiction)
  have hm : label.shape.planes-1+1 = label.shape.planes := by
    cases label <;> (first | rfl | contradiction)
  let S := fixedSeed L label hf
  have hs' : RegularSupport (label.shape.degree-2+2) label.shape.height (k+2) h tag dual :=
    hd.symm ▸ hs
  obtain ⟨M⟩ := S.regular_split hs' hh hn
  rw [fixedSeed_template L hf hb]
  refine ⟨⟨M.left,M.right,M.parentOrbit,?_,?_⟩⟩
  · simpa only [hm] using M.right_dim
  · intro h'
    exact (M.childOrbit h').trans (fixedSeed_cone_orbit L hf (k+2) (h-1) dual)


theorem regular_projection_shape {k h : ℕ} {label : LocalBlock} {tag : GroupTag}
    {dual : Bool} {P : Projection}
    (hs : RegularSupport label.shape.degree label.shape.height (k+2) h tag dual)
    (hp : localProjection (k+2) h tag dual label = some P) :
    P.right = projectedRight label.shape.planes label.shape.loss k h tag ∧
    P.continues = continuesRegular tag := by
  cases tag <;> cases dual <;> simp only [RegularSupport] at hs
  all_goals
    simp only [localProjection, Bool.false_eq_true, ite_false, ite_true] at hp
  · repeat' split at hp <;> try contradiction
    cases Option.some.inj hp
    exact ⟨rfl,rfl⟩
  · repeat' split at hp <;> try contradiction
    cases Option.some.inj hp
    exact ⟨rfl,rfl⟩
  · repeat' split at hp <;> try contradiction
    cases Option.some.inj hp
    exact ⟨rfl,rfl⟩
  · repeat' split at hp <;> try contradiction
    cases Option.some.inj hp
    exact ⟨rfl,rfl⟩
  · have hd := hs.1
    simp only [hd, ite_true] at hp
    repeat' split at hp <;> try contradiction
    cases Option.some.inj hp
    exact ⟨rfl,rfl⟩

/-- Actual admitted FIVE motion-boundary projection, including the retained
old cone. The right subspace has dimension eight. -/
theorem five_boundary_model {L U : Type u} [Field L] [CharZero L] [AddCommGroup U] [Module L U]
    [FiniteDimensional L U] {h : ℕ} {P : Projection} (hh : 6 ≤ h)
    (hn : finrank L U = 3+h) (hp : localProjection 4 h .enhanced false .five = some P) :
    Nonempty (SplitModel L U _ _ (k := 2) (fixedTemplateAt L 4 h .enhanced false .five)
      (fixedTemplateAt L 4 (h-1) .cone false .five) P.right P.continues) := by
  have he : localProjection 4 h .enhanced false .five = some (enhancedProjection .five h) :=
    localProjection_enhanced .five hh
  obtain rfl := Option.some.inj (hp.symm.trans he)
  let e : Coordinates L (Fin 7 → L) (0+(h-4)) ≃ₗ[L] U :=
    LinearEquiv.ofFinrankEq _ _ (by
      rw [((ofThree (SmallBlocks.Five.configuration L)).extended 0 (h-4)).ambient, hn]
      omega)
  exact ⟨(fiveEnhanced_boundary L hh).place e⟩

end
end BDD.GeneralDegree.FixedRectangular
