module

public import BDdGLeanFormalization.GeneralDegree.DegreeFive.TailEntry
public import BDdGLeanFormalization.GeneralDegree.DegreeFive.BridgeRank
public import BDdGLeanFormalization.GeneralDegree.UniformRoot
import Mathlib.Tactic

/-! # Uniform degree-five root entry and all-order affine rank -/

namespace BDD.GeneralDegree.DegreeFive
open UniformRoot UnitTransfer
open UniformMixed (N L Balanced)

@[expose] public section

private theorem empty_balanced {q h a b : ℕ}
    (hb : (unitNominal q h a b 0 .cone : ℤ) = capacity q h) :
    Balanced q h a b := by
  unfold unitNominal at hb
  simp only [Nat.zero_mul,Nat.add_zero] at hb
  exact_mod_cast hb

private theorem tail_left_reserve {d b : ℕ} (hd : 200 ≤ d)
    (F : TailMargins d) (hb : (tailLeft2 d).bl ≤ (b : ℚ)) :
    UniformMixed.Reserve 5 (d-1-1-1) b := by
  have hcap : d-1-1-1=d-3 := by omega
  rw [hcap]
  have hh : ((d-3+1 : ℕ) : ℚ) = (d : ℚ)-2 := by
    rw [Nat.cast_add,Nat.cast_sub (by omega)]
    push_cast
    ring
  have hdq : (200:ℚ) ≤ (d:ℚ) := by exact_mod_cast hd
  have hp : 0 < 8*((d : ℚ)-2)^2 := by
    have hh' : 0 < (d : ℚ)-2 := by linarith only [hdq]
    positivity
  have hr := F.left2.2.2.2.2.1
  have hineq : 7*(capacity 5 (d-3) : ℚ)/(8*((d:ℚ)-2)^2) ≤ b := by linarith only [hr,hb]
  have hr' := (div_le_iff₀ hp).mp hineq
  unfold UniformMixed.Reserve
  apply Nat.cast_le (α := ℚ) |>.mp
  push_cast [hh]
  linarith only [hr']

private theorem tail_left_tangents {d a : ℕ} (hd : 200 ≤ d)
    (F : TailMargins d) (ha : (tailLeft2 d).al ≤ (a : ℚ)) : 2*(d-1-1-1)^2 ≤ a := by
  have hcast : ((d-1-1-1 : ℕ) : ℚ) = (d : ℚ)-2-1 := by
    rw [show d-1-1-1=d-3 by omega,Nat.cast_sub (by omega)]
    push_cast
    ring
  apply (Nat.cast_le (α := ℚ)).mp
  push_cast [hcast]
  linarith only [F.left2.2.2.2.1,ha]

private theorem square_checked {d a b : ℕ} (hd : 200 ≤ d) (ha : a ≤ 1)
    (hb : Balanced d 2 a b) (he : 3*b = (d+2-2*a).choose 2) :
    Terminal.check (UniformMixed.state d 2 a b .cone true) .square = true := by
  have hv := UniformMixed.valid_state (dual := true) (tag := .cone) (by omega : 2 ≤ d) (le_refl 2) hb
  have hp : (UniformMixed.state d 2 a b .cone true).projections = some [] := by
    simp [MixedState.projections,UniformMixed.state]
  simp only [Terminal.check,hp,pure,Id.run,hv]
  simp [UniformMixed.state,ha,he,← Nat.choose_eq_fast_choose,
    show 3 ≤ d+2-2*a by omega,show d+2-2*a ≠ 4 by omega]

/-- Scalar data for the four original checker transitions and both ordinary endpoints. -/
structure DegreeFiveEntry (d r : ℕ) where
  counts : RootCounts 5 d r
  left1 : CheckedSplit 5 (d-1) counts.inside (counts.outside-3*counts.units) counts.units
    .enhanced false (fiveEnhanced (d-1)) (rootOffset 5 d r)
  left2 : CheckedSplit 5 (d-1-1) left1.alpha (counts.inside-left1.alpha+left1.beta)
    counts.units .cone false (removalProjection 5 (d-1-1) .cone) 0
  right1 : CheckedSplit d 4 (counts.outside-3*counts.units) counts.inside counts.units
    .tangent true (removalProjection d 4 .tangent) 0
  right2 : CheckedSplit d 3 right1.alpha (counts.outside-3*counts.units-right1.alpha+right1.beta)
    counts.units .cone true (removalProjection d 3 .cone) 0
  leftTangents : 2*(d-1-1-1)^2 ≤ left2.alpha
  leftReserve : UniformMixed.Reserve 5 (d-1-1-1) (left1.alpha-left2.alpha+left2.beta)
  rightSmall : right2.alpha ≤ 1
  rightSquare : Terminal.check
    (UniformMixed.state d 2 right2.alpha (right1.alpha-right2.alpha+right2.beta) .cone true) .square = true

set_option maxHeartbeats 1500000 in
theorem tail_entry {d r : ℕ} (hd : 200 ≤ d) (hr : (RootKey.mk 5 d r).critical) :
    Nonempty (DegreeFiveEntry d r) := by
  let F := tail_margins hd
  let I := fiveIntervals d
  let c := tailBlockBound d
  let E := rootOffset 5 d r
  let D := tailOffsetBound d
  let A : ℚ := (rootInside 5 d r : ℤ)
  let B : ℚ := (r : ℚ)-A
  let M : ℚ := (rootUnits 5 d r : ℤ)
  have hI : I.Contains A (B-3*M) := five_root_intervals (by omega) hr
  have hA : 0 ≤ A := (F.rootInside.trans_le hI.1).le
  have hB : 3*M ≤ B := by linarith only [F.rootOutside,hI.2.2.1]
  have ha : 0 ≤ rootInside 5 d r := by dsimp [A] at hA; exact_mod_cast hA
  have hb : 3*rootUnits 5 d r ≤ (r : ℤ)-rootInside 5 d r := by dsimp [B,A,M] at hB; exact_mod_cast hB
  obtain ⟨C⟩ := rootCounts_of_available_ge_five (by decide) (by omega) hr ha hb
  have hA' : (C.inside : ℚ) = A := by dsimp [A]; exact_mod_cast C.inside_eq
  have hM' : (C.units : ℚ) = M := by dsimp [M]; exact_mod_cast C.units_eq
  have hB' : (C.outside : ℚ) = B := by dsimp [B,A]; exact_mod_cast C.outside_eq
  have hO' : ((C.outside-3*C.units : ℕ) : ℚ) = B-3*M := by
    rw [Nat.cast_sub C.enough]
    push_cast
    rw [hB',hM']
  rw [← hA',← hO'] at hI
  have hI' : I.swap.Contains ((C.outside-3*C.units : ℕ) : ℚ) C.inside :=
    ⟨hI.2.2.1,hI.2.2.2,hI.1,hI.2.1⟩
  have hm : (C.units : ℚ) ≤ c := by
    rw [hM']
    dsimp [M,c,tailBlockBound]
    exact_mod_cast (rootUnits_bounds (q := 5) (h := d) (r := r) (by decide) (by omega)).2.le
  have he : -D ≤ (E : ℚ) ∧ (E : ℚ) ≤ D := by
    dsimp [D,E,tailOffsetBound]
    have h := critical_offset hr
    exact ⟨by exact_mod_cast h.1.le, by exact_mod_cast h.2.le⟩
  let step : RootStep := ⟨false,C.inside,C.outside,unitBlocks C.units,E,0⟩
  have G := rootFacts (key := ⟨5,d,r⟩) (step := step)
    (by decide : 5 ≤ 5) (show 5 ≤ d by omega) rfl C.checked
  have bl : (unitNominal 5 (d-1) C.inside (C.outside-3*C.units) C.units .enhanced : ℤ) =
      N 5 (d-1)+E := G.left_balance
  have br : (unitNominal d 4 (C.outside-3*C.units) C.inside C.units .tangent : ℤ) =
      N d 4+0 := G.right_balance
  obtain ⟨L₁,hlAl,hlAu,hlB⟩ := tail_left_first hd F hI hm he bl
  have bl₂ : (unitNominal 5 (d-1-1) L₁.alpha (C.inside-L₁.alpha+L₁.beta) C.units .cone : ℤ) =
      N 5 (d-1-1)+0 := L₁.budgets.next
  obtain ⟨L₂,hl₂A,hl₂B⟩ := tail_left_second hd F hlAl hlAu hlB hm bl₂
  obtain ⟨R₁,hrAl,hrAu,hrB⟩ := tail_right_first hd F hI' hm br
  have br₂ : (unitNominal d 3 R₁.alpha (C.outside-3*C.units-R₁.alpha+R₁.beta) C.units .cone : ℤ) =
      N d 3+0 := R₁.budgets.next
  obtain ⟨R₂,hrα,hrB'⟩ := tail_right_second hd F hrAl hrAu hrB hm br₂
  exact ⟨⟨C,L₁,L₂,R₁,R₂,tail_left_tangents hd F hl₂A,tail_left_reserve hd F hl₂B,hrα,
    square_checked hd hrα (empty_balanced R₂.budgets.next) hrB'⟩⟩

theorem tail_achieves_of_computations {K : Type*} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) {d r : ℕ} (hd : 200 ≤ d)
    (hr : (RootKey.mk 5 d r).critical) : AchievesRoot K ⟨5,d,r⟩ := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  obtain ⟨⟨C,L₁,L₂,R₁,R₂,_,hLres,_,hrSquare⟩⟩ := tail_entry hd hr
  let step : RootStep := ⟨false,C.inside,C.outside,unitBlocks C.units,rootOffset 5 d r,0⟩
  let AL := L₂.alpha
  let BL := L₁.alpha-L₂.alpha+L₂.beta
  let AR := R₂.alpha
  let BR := R₁.alpha-R₂.alpha+R₂.beta
  have hLb : Balanced 5 (d-1-1-1) AL BL := empty_balanced L₂.budgets.next
  have hRb : Balanced d 2 AR BR := empty_balanced R₂.budgets.next
  have left : UnitAchieves K (UniformMixed.state 5 (d-1-1-1) AL BL .cone false) := by
    apply (unitAchieves_iff_ordinary K rfl (UniformMixed.valid_state (by decide) (by omega) hLb)).mpr
    exact UniformMixed.achieves_of_computations hc (.inr (.inl ⟨rfl,by omega⟩)) hLb
      hLres
  have right : UnitAchieves K (UniformMixed.state d 2 AR BR .cone true) := by
    apply (unitAchieves_iff_ordinary K rfl (UniformMixed.valid_state (by omega) (by decide) hRb)).mpr
    exact (Terminal.square_fills (K := K) _ hrSquare).achieves rfl
  have left₂ := InternalStep.sound_unit_five_cone (K := K) rfl (show 3 ≤ d-1-1 by omega)
    rfl rfl ⟨C.units,rfl⟩ L₂.checked left
  have left₁ := InternalStep.sound_unit_five_enhanced (K := K) rfl (show 4 ≤ d-1 by omega)
    rfl rfl ⟨C.units,rfl⟩ L₁.checked left₂
  have right₂ := InternalStep.sound_unit_cone (K := K) (show 6 ≤ d by omega) (show 3 ≤ 3 by decide)
    rfl ⟨C.units,rfl⟩ R₂.checked right
  have right₁ := InternalStep.sound_unit (K := K) (show 6 ≤ d by omega) (show 4 ≤ 4 by decide)
    ⟨C.units,rfl⟩ R₁.checked right₂
  exact RootStep.sound_unit (step := step) (by decide : 5 ≤ 5) (by omega : 5 ≤ d)
    rfl C.checked left₁ right₁

theorem critical_achieves_of_computations {K : Type*} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) {d r : ℕ} (hd : 75 ≤ d)
    (hr : (RootKey.mk 5 d r).critical) : AchievesRoot K ⟨5,d,r⟩ := by
  by_cases h : d < 200
  · exact bridge_achieves_of_computations hc hd h hr
  · exact tail_achieves_of_computations hc (by omega) hr

theorem achieves_of_computations {K : Type*} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) {key : RootKey} (hk : key.degree = 5)
    (hu : InUniformRange key) : AchievesRoot K key := by
  obtain ⟨k,d,r⟩ := key
  change k = 5 at hk
  subst k
  have h : 75 ≤ d ∧ (RootKey.mk 5 d r).critical := by
    have h' : 5 ≤ d ∧ 75 ≤ d ∧ (RootKey.mk 5 d r).critical := by
      simpa [InUniformRange,finiteCutoff] using hu
    exact h'.2
  exact critical_achieves_of_computations hc h.1 h.2

theorem profile_of_computations {K : Type*} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) {d : ℕ} (hd : 75 ≤ d) (r : ℕ) :
    fullGenericRank K 4 (5+d) r = min (r*tangentSize 5 d) (capacity 5 d) :=
  ordinary_profile_of_checkpoints K (k := 5) (d := d) (by decide)
    (critical_achieves_of_computations hc hd (Or.inl rfl))
    (critical_achieves_of_computations hc hd (Or.inr rfl)) r

end
end BDD.GeneralDegree.DegreeFive


namespace BDD.GeneralDegree.UniformRoot

public theorem achieves_ge_five_of_computations {K : Type*} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) {key : RootKey} (hk : 5 ≤ key.degree)
    (hu : InUniformRange key) : AchievesRoot K key := by
  by_cases h : key.degree = 5
  · exact DegreeFive.achieves_of_computations hc h hu
  · exact achieves_of_computations hc (by omega) hu

/-- Under the original finite computations, the uniform premise of the
classifier reduces to its normalized degree-four branch. -/
public theorem uniform_premise_iff_degree_four {K : Type*} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) :
    (∀ key, InUniformRange key → AchievesRoot K key) ↔
      ∀ key, key.degree = 4 → InUniformRange key → AchievesRoot K key := by
  constructor
  · exact fun h key _ hu => h key hu
  · intro h key hu
    have hk : 4 ≤ key.degree := hu.1
    by_cases h4 : key.degree = 4
    · exact h key h4 hu
    · exact achieves_ge_five_of_computations hc (by omega) hu

end BDD.GeneralDegree.UniformRoot
