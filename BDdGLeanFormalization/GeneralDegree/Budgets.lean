module

public import BDdGLeanFormalization.HyperplaneBudgets
public import BDdGLeanFormalization.Trivector.SupportQuotient
public import BDdGLeanFormalization.PolynomialRank
import Mathlib.Tactic

/-! # Signed root budgets and rank gluing -/

namespace BDD.GeneralDegree

@[expose] public section

def capacity (q h : ℕ) : ℕ := (q+h).choose q
def tangentSize (q h : ℕ) : ℕ := q*h+1
def floorOrder (q h : ℕ) : ℕ := capacity q h / tangentSize q h
def ceilOrder (q h : ℕ) : ℕ := (capacity q h + tangentSize q h - 1) / tangentSize q h

/-- The two offsets are on the same side of zero as their sum. -/
def Compatible (e el er : ℤ) : Prop :=
  el + er = e ∧ min 0 e ≤ el ∧ el ≤ max 0 e ∧ min 0 e ≤ er ∧ er ≤ max 0 e

instance (e el er : ℤ) : Decidable (Compatible e el er) := inferInstanceAs (Decidable (_ ∧ _))

theorem signed_min_add (l r e el er : ℤ) (hc : Compatible e el er) :
    min l (l+el) + min r (r+er) = min (l+r) (l+r+e) := by
  rcases hc with ⟨he, hl, hlu, hr, hru⟩
  by_cases hn : e ≤ 0
  · rw [max_eq_left hn] at hlu hru
    rw [min_eq_right (by omega : l+el ≤ l), min_eq_right (by omega : r+er ≤ r),
      min_eq_right (by omega : l+r+e ≤ l+r)]
    omega
  · rw [min_eq_left (by omega : 0 ≤ e)] at hl hr
    rw [min_eq_left (by omega : l ≤ l+el), min_eq_left (by omega : r ≤ r+er),
      min_eq_left (by omega : l+r ≤ l+r+e)]

theorem target_split {l r pl pr : ℕ}
    (hc : Compatible ((pl : ℤ)+pr-l-r) ((pl : ℤ)-l) ((pr : ℤ)-r)) :
    min l pl + min r pr = min (l+r) (pl+pr) := by
  have he := signed_min_add l r _ _ _ hc
  rw [show (l : ℤ) + (pl-l) = pl by ring, show (r : ℤ) + (pr-r) = pr by ring,
    show (l : ℤ) + r + (pl+pr-l-r) = pl+pr by ring] at he
  exact_mod_cast he

/-- Dimension conservation for a root, including a signed transfer from right to left. -/
theorem root_offset_sum {q h : ℕ} (hq : 1 ≤ q)
    (a b c : ℤ) :
    let l := ((q+h-1).choose q : ℤ)
    let r := ((q+h-1).choose (q-1) : ℤ)
    (a*((q : ℤ)*(h-1)+1)+b*h+c-l) +
      (b*(((q : ℤ)-1)*h+1)+a*q-c-r) =
        (a+b)*(q*(h : ℤ)+1) - capacity q h := by
  dsimp
  have hc := HyperplaneBudgets.capacity_sum q h hq
  unfold capacity
  have he : (((q+h-1).choose q : ℕ) : ℤ) + ((q+h-1).choose (q-1) : ℤ) =
      ((q+h).choose q : ℤ) := by exact_mod_cast hc
  rw [← he]
  ring

/-- The proposed UNIT transfer uses Euclidean division even for negative imbalance. -/
def rootInside (q h r : ℕ) : ℤ :=
  ((r : ℤ)*(((q : ℤ)-1)*h+1) - (q+h-1).choose (q-1)) /
    (((q : ℤ)-1)*(h-1))

def rootUnits (q h r : ℕ) : ℤ :=
  ((r : ℤ)*(((q : ℤ)-1)*h+1) - (q+h-1).choose (q-1)) %
    (((q : ℤ)-1)*(h-1))

theorem rootUnits_bounds {q h r : ℕ} (hq : 2 ≤ q) (hh : 2 ≤ h) :
    0 ≤ rootUnits q h r ∧ rootUnits q h r < ((q : ℤ)-1)*(h-1) := by
  have hp : 0 < ((q : ℤ)-1)*(h-1) := mul_pos (by omega) (by omega)
  exact ⟨Int.emod_nonneg _ hp.ne', Int.emod_lt_of_pos _ hp⟩

theorem rootUnits_balance (q h r : ℕ) :
    ((r : ℤ)-rootInside q h r)*(((q : ℤ)-1)*h+1) + rootInside q h r*q -
      rootUnits q h r = (q+h-1).choose (q-1) := by
  let u : ℤ := r*(((q : ℤ)-1)*h+1) - (q+h-1).choose (q-1)
  let g : ℤ := ((q : ℤ)-1)*(h-1)
  have he := Int.emod_add_mul_ediv u g
  change u % g + g * rootInside q h r = u at he
  unfold rootUnits
  change (r-rootInside q h r)*(((q : ℤ)-1)*h+1) + rootInside q h r*q -
    u % g = _
  rw [show u % g = u - g * rootInside q h r by omega]
  dsimp [u,g]
  ring

open Module PolynomialRank

/-- Glue two bounds already lifted to the same polynomial parameter space. The trace may
be a proper subspace of the actual kernel of the quotient map on the sum. -/
theorem generic_rank_glue {K V W σ : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [AddCommGroup W] [Module K W]
    (f : V →ₗ[K] W) (S T : (σ → K) → Submodule K V) {l r pl pr : ℕ}
    (hc : Compatible ((pl : ℤ)+pr-l-r) ((pl : ℤ)-l) ((pr : ℤ)-r))
    (hT : ∀ x, T x ≤ S x ⊓ f.ker)
    (hl : Generic (fun x => min l pl ≤ finrank K (T x)))
    (hr : Generic (fun x => min r pr ≤ finrank K ((S x).map f))) :
    Generic (fun x => min (l+r) (pl+pr) ≤ finrank K (S x)) := by
  apply (hl.and hr).mono
  intro x hx
  rw [← target_split hc, add_comm]
  exact (Nat.add_le_add hx.2 hx.1).trans (Trivector.rank_glue f (S x) (T x) (hT x))

end

end BDD.GeneralDegree
