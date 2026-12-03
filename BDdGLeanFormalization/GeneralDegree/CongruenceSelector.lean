module

public import Mathlib.Data.Int.GCD
import Mathlib.Tactic

/-! # Exact congruence selection for a two-part budget -/

namespace BDD.GeneralDegree

@[expose] public section

/-- Least integer at least `lo` in the residue class of `a` modulo `period`. -/
def firstInResidue (lo a period : ℤ) : ℤ :=
  lo + (a-lo) % period

theorem firstInResidue_spec {lo a period : ℤ} (hp : 0 < period) :
    let x := firstInResidue lo a period
    lo ≤ x ∧ x < lo+period ∧ period ∣ a-x ∧
      (∀ y, lo ≤ y → period ∣ a-y → x ≤ y) := by
  dsimp
  have h0 := Int.emod_nonneg (a-lo) hp.ne'
  have h1 := Int.emod_lt_of_pos (a-lo) hp
  have he := Int.emod_add_mul_ediv (a-lo) period
  have hd : period ∣ a-firstInResidue lo a period :=
    ⟨(a-lo)/period, by unfold firstInResidue; omega⟩
  refine ⟨by unfold firstInResidue; omega, by unfold firstInResidue; omega, hd, ?_⟩
  intro y hy hyres
  by_contra! ht
  obtain ⟨z,hz⟩ := dvd_sub hd hyres
  have hz' : y-firstInResidue lo a period = period*z := by omega
  have hn : z < 0 := by
    apply lt_of_not_ge
    intro h
    have hm := mul_nonneg hp.le h
    omega
  have hm := mul_le_mul_of_nonneg_left (show z ≤ -1 by omega) hp.le
  rw [mul_neg_one] at hm
  unfold firstInResidue at hz' ht
  omega

/-- Bézout supplies a starting solution for a signed split budget. The
congruence selector puts its first count next to the required lower bound. -/
theorem exists_budget_split_in_period {g h budget lo : ℤ} (hh : 0 < h)
    (divides : (Int.gcd g h : ℤ) ∣ budget) :
    ∃ a b : ℤ, lo ≤ a ∧ a < lo + h/(Int.gcd g h : ℤ) ∧ g*a+h*b = budget := by
  let d : ℤ := Int.gcd g h
  have hd : 0 < d := by
    have he : (Int.gcd g h : ℤ) ∣ h := Int.gcd_dvd_right g h
    obtain ⟨c,hc⟩ := he
    have hn : d ≠ 0 := by
      intro hn
      rw [show (Int.gcd g h : ℤ) = 0 from hn, zero_mul] at hc
      omega
    exact lt_of_le_of_ne (Int.natCast_nonneg _) hn.symm
  let period := h/d
  let slope := g/d
  have hp : d * period = h := by
    rw [mul_comm]
    exact Int.ediv_mul_cancel (Int.gcd_dvd_right g h)
  have hg : d * slope = g := by
    rw [mul_comm]
    exact Int.ediv_mul_cancel (Int.gcd_dvd_left g h)
  have hpos : 0 < period := by
    by_contra! hz
    have hn := mul_nonpos_of_nonneg_of_nonpos hd.le hz
    omega
  obtain ⟨c, hc⟩ := divides
  let a0 := Int.gcdA g h * c
  let b0 := Int.gcdB g h * c
  have hbase : g*a0+h*b0 = budget := by
    rw [hc, Int.gcd_eq_gcd_ab]
    dsimp [a0,b0]
    ring
  let a := firstInResidue lo a0 period
  obtain ⟨ha,hap,⟨t,ht⟩,_⟩ := firstInResidue_spec (lo := lo) (a := a0) hpos
  have he : a + period*t = a0 := by
    change a0-a = period*t at ht
    omega
  refine ⟨a,b0+slope*t,ha,hap,?_⟩
  calc
    g*a+h*(b0+slope*t) = g*(a+period*t) + h*b0 := by
      have heq : h*slope = g*period := by rw [← hp, ← hg]; ring
      rw [mul_add, ← mul_assoc h slope t, heq]
      ring
    _ = budget := by rw [he,hbase]

end

end BDD.GeneralDegree
