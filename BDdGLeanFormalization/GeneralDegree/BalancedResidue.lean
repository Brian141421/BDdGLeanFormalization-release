module

public import BDdGLeanFormalization.GeneralDegree.CongruenceSelector
public import BDdGLeanFormalization.GeneralDegree.Arithmetic
import Mathlib.Tactic

/-! # Exact residue condition for a balanced internal hyperplane step -/

namespace BDD.GeneralDegree

@[expose] public section

private theorem coprime_predecessor {n : ℕ} (hn : 1 ≤ n) : Nat.Coprime (n-1) n := by
  have he : (n-1)+1 = n := Nat.sub_add_cancel hn
  exact he ▸ (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (n-1)))

/-- The residue modulus for the unaugmented left budget. -/
theorem balanced_split_gcd (q h : ℕ) (hh : 1 ≤ h) :
    Nat.gcd ((q-1)*(h-1)) h = Nat.gcd (q-1) h := by
  let g := Nat.gcd ((q-1)*(h-1)) h
  have gh : g ∣ h := Nat.gcd_dvd_right _ _
  have cop : Nat.Coprime g (h-1) := (coprime_predecessor hh).symm.coprime_dvd_left gh
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (cop.dvd_mul_right.mp (Nat.gcd_dvd_left _ _)) gh
  · exact Nat.dvd_gcd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _) (Nat.gcd_dvd_right _ _)

/-- The left exterior capacity is always divisible by the actual residue modulus.
This argument is uniform in both degree and height. -/
theorem balanced_split_capacity_dvd {q h : ℕ} (hq : 1 ≤ q) (hh : 1 ≤ h) :
    Nat.gcd ((q-1)*(h-1)) h ∣ capacity q (h-1) := by
  let L := capacity q (h-1)
  let g := Nat.gcd (q-1) h
  rw [balanced_split_gcd q h hh]
  have hcop : Nat.Coprime g q :=
    (coprime_predecessor hq).coprime_dvd_left (Nat.gcd_dvd_left _ _)
  apply hcop.dvd_mul_right.mp
  have he := Nat.choose_succ_right_eq (q+(h-1)) (q-1)
  rw [Nat.sub_add_cancel hq, show q+(h-1)-(q-1)=h by omega] at he
  change g ∣ L * q
  rw [show L*q = _ from he]
  exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _

/-- A balanced left split always has an exact signed integer solution within
one modulus of any given lower bound. Availability and reserve estimates may
therefore work from the rounded value without an extra congruence premise. -/
theorem balanced_split_exact_residue {q h a : ℕ} (hq : 1 ≤ q) (hh : 1 ≤ h)
    (lo : ℤ) :
    let g := (q-1)*(h-1)
    ∃ α β : ℤ, lo ≤ α ∧ α < lo + (h : ℤ)/Nat.gcd (q-1) h ∧
      (g : ℤ)*α+h*β = (capacity q (h-1) : ℤ)-(a : ℤ)*h := by
  intro g
  have hg : ((g : ℤ).gcd (h : ℤ)) = Nat.gcd (q-1) h := by
    change Nat.gcd g h = _
    exact balanced_split_gcd _ _ hh
  have hd₁ : (Nat.gcd (q-1) h : ℤ) ∣ (capacity q (h-1) : ℤ) := by
    exact_mod_cast (balanced_split_gcd q h hh) ▸ balanced_split_capacity_dvd hq hh
  have hd₂ : (Nat.gcd (q-1) h : ℤ) ∣ (h : ℤ) := by exact_mod_cast Nat.gcd_dvd_right (q-1) h
  have hd : (((g : ℤ).gcd (h : ℤ)) : ℤ) ∣
      (capacity q (h-1) : ℤ)-(a : ℤ)*h := by
    rw [hg]
    exact dvd_sub hd₁ (dvd_mul_of_dvd_right hd₂ _)
  simpa only [hg] using exists_budget_split_in_period (g := (g : ℤ)) (lo := lo)
    (by exact_mod_cast (show 0 < h by omega)) hd

end

end BDD.GeneralDegree
