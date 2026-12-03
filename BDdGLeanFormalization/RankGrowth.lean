module

public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.Data.Nat.Basic

/-!
# Numerical rank growth from stationarity
-/

@[expose] public section

namespace RankGrowth

variable {I : Type*} [DecidableEq I]

/-- Add one slot of label `i` to the multiplicity vector. -/
def step (d : I → ℕ) (i : I) : I → ℕ := d + Pi.single i 1

/-- Overlap with an independent new slot of dimension `p`, expressed in terms of ranks. -/
def overlap (f : (I → ℕ) → ℕ) (j : I) (p : ℕ) (d : I → ℕ) : ℕ :=
  f d + p - f (step d j)

/-- The stationarity hypothesis at threshold `m`, restricted to active labels. -/
def StationaryThreshold (f a : (I → ℕ) → ℕ) (m : ℕ) : Prop :=
  ∀ d, 0 < a d → (∀ i, 0 < d i → a (step d i) = a d) → m ≤ f d

theorem le_step (d : I → ℕ) (i : I) : d ≤ step d i :=
  fun k => Nat.le_add_right (d k) _

theorem step_eq_zero_of_eq_zero {d : I → ℕ} {i k : I} (hi : 0 < d i) (hk : d k = 0) :
    step d i k = 0 := by
  have hki : k ≠ i := by rintro rfl; omega
  simp [step, Pi.single_eq_of_ne hki, hk]

/-- A uniform increment bound on allowed labels gives the quantitative growth inequality.
The bound is only required on states above the starting multiplicities. -/
theorem le_rank_add_mul_of_stationarity {f a : (I → ℕ) → ℕ} {p m P : ℕ}
    (hmono : Monotone a) (hcap : ∀ d, a d ≤ p) (hstat : StationaryThreshold f a m)
    (d : I → ℕ) (J : Set I) (hJ : ∀ i, 0 < d i → i ∈ J)
    (hstep : ∀ e ≥ d, ∀ i ∈ J, f (step e i) ≤ f e + P)
    (hpos : 0 < a d) : m ≤ f d + P * (p - a d) := by
  have aux (n : ℕ) (e : I → ℕ) (he : d ≤ e) (heJ : ∀ i, 0 < e i → i ∈ J)
      (hep : 0 < a e) (hn : p - a e = n) : m ≤ f e + P * n := by
    induction n using Nat.strong_induction_on generalizing e with
    | ind n ih =>
      by_cases hs : ∀ i, 0 < e i → a (step e i) = a e
      · exact (hstat e hep hs).trans (Nat.le_add_right _ _)
      · push Not at hs
        obtain ⟨i, hi, hne⟩ := hs
        have hle := le_step e i
        have hincr : a e < a (step e i) := lt_of_le_of_ne (hmono hle) (Ne.symm hne)
        have hr : p - a (step e i) < n := by
          have := hcap (step e i)
          omega
        have hnext : ∀ k, 0 < step e i k → k ∈ J := by
          intro k hk
          apply heJ
          by_contra! hz
          rw [step_eq_zero_of_eq_zero hi (Nat.eq_zero_of_le_zero hz)] at hk
          omega
        have hb := ih _ hr (step e i) (he.trans hle) hnext (hep.trans hincr) rfl
        have hmult : P * (p - a (step e i) + 1) ≤ P * n :=
          Nat.mul_le_mul_left _ (by omega)
        rw [Nat.mul_add, Nat.mul_one] at hmult
        have hf := hstep e he i (heJ i hi)
        omega
  exact aux _ d le_rfl hJ hpos rfl

/-- Diminishing marginal ranks make a bound at the starting state valid at every later state. -/
theorem le_rank_add_mul_of_diminishing_returns {f a : (I → ℕ) → ℕ} {p m P : ℕ}
    (hf : Monotone f) (hmono : Monotone a) (hcap : ∀ d, a d ≤ p)
    (hstat : StationaryThreshold f a m)
    (hdimin : ∀ d e : I → ℕ, d ≤ e → ∀ i, f (step e i) - f e ≤ f (step d i) - f d)
    (d : I → ℕ) (hP : ∀ i, 0 < d i → f (step d i) - f d ≤ P) (hpos : 0 < a d) :
    m ≤ f d + P * (p - a d) := by
  refine le_rank_add_mul_of_stationarity hmono hcap hstat d {i | 0 < d i} (fun _ h => h) ?_ hpos
  intro e he i hi
  have hm := (hdimin d e he i).trans (hP i hi)
  have hle := hf (le_step e i)
  omega

/-- One certified extension step. The actual rank of the initial configuration may exceed
the supplied lower bound `R`. -/
theorem le_rank_step_of_certified_bound {f : (I → ℕ) → ℕ} {j : I} {p m P R : ℕ}
    (hf : Monotone f) (hmono : Monotone (overlap f j p))
    (hstat : StationaryThreshold f (overlap f j p) m) (hP : 1 ≤ P)
    (d : I → ℕ) (J : Set I) (hJ : ∀ i, 0 < d i → i ∈ J)
    (hstep : ∀ e ≥ d, ∀ i ∈ J, f (step e i) ≤ f e + P)
    (hR : R ≤ f d) (hcut : R + P * (p - 1) < m) :
    R + p ≤ f (step d j) := by
  have hcap (e : I → ℕ) : overlap f j p e ≤ p := by
    have h := hf (le_step e j)
    unfold overlap
    omega
  by_contra! hfail
  let b := f (step d j) - f d
  have hb : f d + b = f (step d j) := Nat.add_sub_of_le (hf (le_step d j))
  have hbp : b ≤ p - 1 := by omega
  have ha : overlap f j p d = p - b := by unfold overlap; omega
  have hapos : 0 < overlap f j p d := by omega
  have hg := le_rank_add_mul_of_stationarity hmono hcap hstat d J hJ hstep hapos
  have hrem : p - overlap f j p d = b := by omega
  rw [hrem] at hg
  have hmul := Nat.mul_le_mul_left (P - 1) hbp
  have heP : P - 1 + 1 = P := by omega
  have hmul' (z : ℕ) : P * z = (P - 1) * z + z := by
    calc
      _ = (P - 1 + 1) * z := by rw [heP]
      _ = _ := by rw [Nat.add_mul, Nat.one_mul]
  rw [hmul' b] at hg
  rw [hmul' (p - 1)] at hcut
  omega

/-- The certified extension bound, using the cutoff for the last step of the extension. -/
theorem le_rank_add_of_certified_bound {f : (I → ℕ) → ℕ} {j : I} {p m P R t : ℕ}
    (hf : Monotone f) (hmono : Monotone (overlap f j p))
    (hstat : StationaryThreshold f (overlap f j p) m) (hP : 1 ≤ P)
    (d : I → ℕ) (J : Set I) (hj : j ∈ J) (hJ : ∀ i, 0 < d i → i ∈ J)
    (hstep : ∀ e ≥ d, ∀ i ∈ J, f (step e i) ≤ f e + P)
    (hR : R ≤ f d) (ht : 0 < t) (hcut : R + (t - 1) * p + P * (p - 1) < m) :
    R + t * p ≤ f (d + Pi.single j t) := by
  cases t with
  | zero => omega
  | succ t =>
    have hiter (n : ℕ) (h : R + n * p + P * (p - 1) < m) :
        R + (n + 1) * p ≤ f (d + Pi.single j (n + 1)) := by
      induction n with
      | zero =>
        simpa [step] using le_rank_step_of_certified_bound hf hmono hstat hP d J hJ hstep hR
          (by simpa using h)
      | succ n ih =>
        have h' : R + n * p + P * (p - 1) < m := by
          rw [Nat.succ_mul] at h
          omega
        let e := d + Pi.single j (n + 1)
        have he : d ≤ e := fun k => Nat.le_add_right (d k) _
        have heJ (i) (hi : 0 < e i) : i ∈ J := by
          by_cases hij : i = j
          · exact hij ▸ hj
          · apply hJ
            simpa [e, Pi.single_eq_of_ne hij] using hi
        have hb := le_rank_step_of_certified_bound hf hmono hstat hP e J heJ
          (fun x hx => hstep x (he.trans hx)) (ih h') h
        have hs : step e j = d + Pi.single j (n + 1 + 1) := by
          ext i
          by_cases hi : i = j
          · subst i; simp [step, e, Nat.add_assoc]
          · simp [step, e, Pi.single_eq_of_ne hi]
        rw [hs] at hb
        simpa [Nat.succ_mul, Nat.add_assoc] using hb
    exact hiter t hcut

theorem step_add (d : I → ℕ) (i : I) (t : ℕ) :
    step (d + Pi.single i t) i = d + Pi.single i (t + 1) := by
  ext j
  by_cases hj : j = i
  · subst j
    simp [step, Nat.add_assoc]
  · simp [step, Pi.single_eq_of_ne hj]

/-- The sum of the nominal dimensions bounds the gain from repeated additions. -/
theorem rank_add_le {f : (I → ℕ) → ℕ} {dims : I → ℕ}
    (h : ∀ d i, f (step d i) ≤ f d + dims i) (d : I → ℕ) (i : I) (t : ℕ) :
    f (d + Pi.single i t) ≤ f d + t * dims i := by
  induction t with
  | zero =>
    have hz : d + Pi.single i 0 = d := by
      ext j
      simp [Pi.add_apply]
    rw [hz, Nat.zero_mul, Nat.add_zero]
  | succ t ih =>
    rw [← step_add]
    calc
      _ ≤ f (d + Pi.single i t) + dims i := h _ _
      _ ≤ f d + (t + 1) * dims i := by
        rw [Nat.succ_mul, ← Nat.add_assoc]
        exact Nat.add_le_add_right ih _

/-- Multiplicities after the first `n` batches of an ordered sequence. -/
def prefixCounts (label : ℕ → I) (count : ℕ → ℕ) : ℕ → I → ℕ
  | 0 => 0
  | n + 1 => prefixCounts label count n + Pi.single (label n) (count n)

/-- Nominal total dimension of the first `n` batches. -/
def prefixDimension (label : ℕ → I) (count : ℕ → ℕ) (dims : I → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => prefixDimension label count dims n + count n * dims (label n)

/-- Ordered extension cutoffs imply that the final rank equals the nominal sum. -/
theorem rank_eq_prefixDimension {f : (I → ℕ) → ℕ} {dims : I → ℕ} {P n : ℕ}
    (hf : Monotone f) (hzero : f 0 = 0) (hP : 1 ≤ P) (hbound : ∀ i, dims i ≤ P)
    (hstep : ∀ d i, f (step d i) ≤ f d + dims i) (label : ℕ → I)
    (count threshold : ℕ → ℕ)
    (hmono : ∀ k < n, Monotone (overlap f (label k) (dims (label k))))
    (hstat : ∀ k < n, StationaryThreshold f (overlap f (label k) (dims (label k))) (threshold k))
    (hcut : ∀ k < n, 0 < count k → prefixDimension label count dims k +
      (count k - 1) * dims (label k) + P * (dims (label k) - 1) < threshold k) :
    f (prefixCounts label count n) = prefixDimension label count dims n := by
  have aux (k : ℕ) (hk : k ≤ n) :
      f (prefixCounts label count k) = prefixDimension label count dims k := by
    induction k with
    | zero => exact hzero
    | succ k ih =>
      have hk' : k < n := hk
      have he := ih hk'.le
      by_cases hc : count k = 0
      · have hz : prefixCounts label count k + Pi.single (label k) 0 = prefixCounts label count k := by
          ext j
          simp [Pi.add_apply]
        simpa only [prefixCounts, prefixDimension, hc, hz, Nat.zero_mul, Nat.add_zero] using he
      · have hc' := Nat.pos_of_ne_zero hc
        have hlo := le_rank_add_of_certified_bound hf (hmono k hk') (hstat k hk') hP
          (prefixCounts label count k) Set.univ (Set.mem_univ _) (fun _ _ => Set.mem_univ _)
          (fun d _ i _ => (hstep d i).trans (Nat.add_le_add_left (hbound i) _))
          he.ge hc' (hcut k hk' hc')
        have hhi := rank_add_le hstep (prefixCounts label count k) (label k) (count k)
        rw [he] at hhi
        exact hhi.antisymm hlo
  exact aux n le_rfl

theorem overlap_add_const (f : (I → ℕ) → ℕ) (b : ℕ) (j : I) (p : ℕ) :
    overlap (fun d => b + f d) j p = overlap f j p := by
  funext d
  change b + f d + p - (b + f (step d j)) = f d + p - f (step d j)
  omega

/-- A fixed background shifts both the rank and the stationarity threshold by its dimension. -/
theorem StationaryThreshold.add_const {f a : (I → ℕ) → ℕ} {m : ℕ}
    (h : StationaryThreshold f a m) (b : ℕ) :
    StationaryThreshold (fun d => b + f d) a (b + m) :=
  fun d hp hs => Nat.add_le_add_left (h d hp hs) b

end RankGrowth
