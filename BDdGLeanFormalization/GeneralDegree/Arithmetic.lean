module

public import BDdGLeanFormalization.GeneralDegree.Replay
import Mathlib.Tactic

/-! # Finite-band enumeration and exact arithmetic bounds -/

namespace BDD.GeneralDegree

@[expose] public section

/-- Height at which the analytic theorem must take over. The separate degree-five
bridge begins at this boundary. -/
def finiteCutoff (k : ℕ) : ℕ :=
  if k = 4 then 5000 else if k = 5 then 75 else 260

def InFiniteBand (z : RootKey) : Prop :=
  4 ≤ z.degree ∧ z.degree ≤ z.height ∧ z.height < finiteCutoff z.degree ∧ z.critical

def InUniformRange (z : RootKey) : Prop :=
  4 ≤ z.degree ∧ z.degree ≤ z.height ∧ finiteCutoff z.degree ≤ z.height ∧ z.critical

/-- One entry at a coincident critical order, two otherwise. -/
def criticalKeys (k d : ℕ) : List RootKey :=
  let lo := floorOrder k d
  let hi := ceilOrder k d
  ⟨k,d,lo⟩ :: if lo = hi then [] else [⟨k,d,hi⟩]

theorem mem_criticalKeys (z : RootKey) (k d : ℕ) :
    z ∈ criticalKeys k d ↔ z.degree = k ∧ z.height = d ∧ z.critical := by
  obtain ⟨k',d',r⟩ := z
  dsimp [criticalKeys, RootKey.critical]
  by_cases hk : k' = k <;> by_cases hd : d' = d <;> split <;> simp_all [RootKey.mk.injEq]

def finiteKeys : List RootKey :=
  ((List.range 260).filter (4 ≤ ·)).flatMap fun k =>
    ((List.range (finiteCutoff k)).filter (k ≤ ·)).flatMap (criticalKeys k)

theorem criticalKeys_nodup (k d : ℕ) : (criticalKeys k d).Nodup := by
  unfold criticalKeys
  dsimp only
  split <;> simp_all

theorem finiteKeys_nodup : finiteKeys.Nodup := by
  unfold finiteKeys
  apply List.nodup_flatMap.mpr
  constructor
  · intro k _
    apply List.nodup_flatMap.mpr
    constructor
    · exact fun d _ => criticalKeys_nodup k d
    · apply (List.nodup_range.filter _).imp
      intro d d' h
      apply List.disjoint_left.mpr
      intro z hz hz'
      exact h (((mem_criticalKeys z k d).mp hz).2.1.symm.trans
        ((mem_criticalKeys z k d').mp hz').2.1)
  · apply (List.nodup_range.filter _).imp
    intro k k' h
    apply List.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨d,_,hd⟩ := List.mem_flatMap.mp hz
    obtain ⟨d',_,hd'⟩ := List.mem_flatMap.mp hz'
    exact h (((mem_criticalKeys z k d).mp hd).1.symm.trans
      ((mem_criticalKeys z k' d').mp hd').1)

theorem finiteBand_degree_lt (z : RootKey) (hz : InFiniteBand z) : z.degree < 260 := by
  by_cases h4 : z.degree = 4
  · omega
  by_cases h5 : z.degree = 5
  · omega
  obtain ⟨_,hkd,hd,_⟩ := hz
  simp [finiteCutoff,h4,h5] at hd
  omega

theorem mem_finiteKeys (z : RootKey) : z ∈ finiteKeys ↔ InFiniteBand z := by
  simp only [finiteKeys, List.mem_flatMap, List.mem_filter, List.mem_range, decide_eq_true_eq,
    mem_criticalKeys, InFiniteBand]
  constructor
  · rintro ⟨k,⟨_,hk⟩,d,⟨hd,hkd⟩,rfl,rfl,hcrit⟩
    exact ⟨hk,hkd,hd,hcrit⟩
  · intro h
    exact ⟨z.degree,⟨finiteBand_degree_lt z h,h.1⟩,z.height,⟨h.2.2.1,h.2.1⟩,
      rfl,rfl,h.2.2.2⟩

/-- Exhaustive dispatch for normalized critical keys of exterior degree at least four. -/
theorem critical_dispatch (z : RootKey) (hk : 4 ≤ z.degree) (hd : z.degree ≤ z.height)
    (hr : z.critical) : z ∈ finiteKeys ∨ InUniformRange z := by
  rcases lt_or_ge z.height (finiteCutoff z.degree) with h | h
  · exact Or.inl ((mem_finiteKeys z).2 ⟨hk,hd,h,hr⟩)
  · exact Or.inr ⟨hk,hd,h,hr⟩

/-- Use a proved cover of the enumerated keys to dispatch a finite registry. -/
theorem finite_dispatch {P : RootKey → Prop} (done : ∀ z ∈ finiteKeys, P z)
    (tail : ∀ z, InUniformRange z → P z) (z : RootKey)
    (hk : 4 ≤ z.degree) (hd : z.degree ≤ z.height) (hr : z.critical) : P z :=
  (critical_dispatch z hk hd hr).elim (done z) (tail z)

def fixedDegreeBound (k d : ℕ) : Prop :=
  40*k^3*(k-2).factorial < d^(k-5)

instance (k d : ℕ) : Decidable (fixedDegreeBound k d) := Nat.decLt _ _

private theorem fixedDegreeBound260 : ∀ i : Fin 252, fixedDegreeBound (8+i.val) 260 := by
  decide +kernel

/-- The fixed-degree root power inequality, with the full unbounded height range. -/
theorem fixed_degree_root_bound {k d : ℕ} (hk : 8 ≤ k) (hk' : k ≤ 259) (hd : 260 ≤ d) :
    fixedDegreeBound k d := by
  let i : Fin 252 := ⟨k-8, by omega⟩
  have he : 8+i.val = k := by dsimp [i]; omega
  have hb := fixedDegreeBound260 i
  rw [he] at hb
  exact hb.trans_le (Nat.pow_le_pow_left hd _)

/-- Horner evaluation of exact integer coefficients in ascending degree. -/
def evalCoefficients (x : ℤ) : List ℤ → ℤ
  | [] => 0
  | c :: cs => c + x * evalCoefficients x cs

theorem evalCoefficients_nonneg {x : ℤ} (hx : 0 ≤ x) {cs : List ℤ}
    (hc : ∀ c ∈ cs, 0 ≤ c) : 0 ≤ evalCoefficients x cs := by
  induction cs with
  | nil => simp [evalCoefficients]
  | cons c cs ih =>
    exact add_nonneg (hc c List.mem_cons_self)
      (mul_nonneg hx (ih fun a ha => hc a (List.mem_cons_of_mem c ha)))

theorem evalCoefficients_pos {x c : ℤ} (hx : 0 ≤ x) (hc : 0 < c) {cs : List ℤ}
    (hs : ∀ a ∈ cs, 0 ≤ a) : 0 < evalCoefficients x (c :: cs) :=
  add_pos_of_pos_of_nonneg hc (mul_nonneg hx (evalCoefficients_nonneg hx hs))

/-- Any positive coefficient gives strict positivity at every positive integer
when all the coefficients are nonnegative. -/
theorem evalCoefficients_pos_of_mem {x : ℤ} (hx : 0 < x) {cs : List ℤ}
    (hn : ∀ a ∈ cs, 0 ≤ a) (hp : ∃ a ∈ cs, 0 < a) :
    0 < evalCoefficients x cs := by
  induction cs with
  | nil => simp at hp
  | cons c cs ih =>
    have ht (a) (ha : a ∈ cs) := hn a (List.mem_cons_of_mem c ha)
    obtain ⟨a,ha,hapos⟩ := hp
    rcases List.mem_cons.mp ha with rfl | h
    · exact evalCoefficients_pos hx.le hapos ht
    · exact add_pos_of_nonneg_of_pos (hn c List.mem_cons_self)
        (mul_pos hx (ih ht ⟨a,h,hapos⟩))

private theorem six_mul_choose_three (h : ℕ) :
    6 * ((h+3).choose 3 : ℤ) = ((h : ℤ)+3)*(h+2)*(h+1) := by
  have e := Nat.descFactorial_eq_factorial_mul_choose (h+3) 3
  have he : (h+3).descFactorial 3 = (h+3)*(h+2)*(h+1) := by
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one]
    rw [show h+3-2 = h+1 by omega, show h+3-1 = h+2 by omega, Nat.sub_zero]
    ring
  rw [he] at e
  norm_num [Nat.factorial] at e
  exact_mod_cast e.symm

/-- The quartic paired-endpoint margin holds at every height from 212 onward.
The proof checks an exact polynomial identity after shifting the height. -/
theorem quartic_endpoint_margin {h : ℕ} (hh : 212 ≤ h) :
    ((h+3).choose 3 : ℤ)*((h : ℤ)^2-h-4) >
      4*((h : ℤ)^2-1)*(3*(h : ℤ)+1)*(3*(h : ℤ)) := by
  let x : ℤ := (h : ℤ)-212
  have hx : 0 ≤ x := by dsimp [x]; omega
  have hpos : 0 < evalCoefficients x [1351875216,2048581886,38337207,270441,849,1] := by
    apply evalCoefficients_pos hx (by decide)
    simp
  have he :
      6 * (((h+3).choose 3 : ℤ)*((h : ℤ)^2-h-4) -
        4*((h : ℤ)^2-1)*(3*(h : ℤ)+1)*(3*(h : ℤ))) =
        evalCoefficients x [1351875216,2048581886,38337207,270441,849,1] := by
    rw [mul_sub, ← mul_assoc, six_mul_choose_three]
    simp only [evalCoefficients, x]
    ring
  rw [← he] at hpos
  linarith

end

end BDD.GeneralDegree
