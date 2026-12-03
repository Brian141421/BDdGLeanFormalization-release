module

public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod

/-! # Numerical dispatch for pure-cone interpolation -/

namespace PureCone

@[expose] public section

def ambientDim (q h : ℕ) := (q+h).choose q
def leftDim (q h : ℕ) := (q+h-1).choose q
def rightDim (q h : ℕ) := (q+h-1).choose (q-1)
def lower (q h : ℕ) := ambientDim q h / (h+1)
def upper (q h : ℕ) := (ambientDim q h + h) / (h+1)
def overshoot (q h : ℕ) := upper q h * (h+1) - ambientDim q h
def insideCount (q h : ℕ) := leftDim q h / h
def pairCount (q h : ℕ) := leftDim q h % h
def outsideCount (q h : ℕ) := upper q h - (insideCount q h + 2 * pairCount q h)
def projectedBudget (q h : ℕ) :=
  pairCount q h * (2*h+1) + outsideCount q h * (h+1)

def Admissible (q h : ℕ) : Prop := insideCount q h + 2 * pairCount q h ≤ lower q h

instance (q h : ℕ) : Decidable (Admissible q h) := inferInstanceAs (Decidable (_ ≤ _))

def maxPiece (q h : ℕ) := if pairCount q h = 0 then h+1 else 2*h+1

/-- The two nonempty-prefix inequalities for the strengthened stationarity rule. -/
def Sharp (q h : ℕ) : Prop :=
  (pairCount q h ≠ 0 → pairCount q h * (2*h+1) - (2*h+1) +
    maxPiece q h * (2*h) < rightDim q h) ∧
  (outsideCount q h ≠ 0 → projectedBudget q h - (h+1) +
    maxPiece q h * h < rightDim q h)

instance (q h : ℕ) : Decidable (Sharp q h) := by unfold Sharp; infer_instance

def LowerDegree (q h : ℕ) : Prop :=
  5 ≤ q ∧ pairCount q h = 0 ∧ projectedBudget q h ≤ rightDim q h

instance (q h : ℕ) : Decidable (LowerDegree q h) := by unfold LowerDegree; infer_instance

def witnessStates : List (ℕ × ℕ) :=
  ([3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,20,24,26,28,32,34,36,40].map
    (fun h => (4,h))) ++ [(5,5),(6,3)]

theorem witnessStates_length : witnessStates.length = 26 := by decide

def Sufficient (q h : ℕ) : Prop :=
  (q-1)*rightDim q h ≥ (2*h-1)*q*(h+1) ∧
  rightDim q h > (3*h-1)*(2*h+1) ∧
  leftDim q h ≥ h*(h*(2*h+1)+h+1)

instance (q h : ℕ) : Decidable (Sufficient q h) := by unfold Sufficient; infer_instance

private theorem finite_dispatch_check (x : Fin 7 × Fin 41) :
    Admissible (x.1+4) (x.2+3) ∧
      (Sharp (x.1+4) (x.2+3) ∨ LowerDegree (x.1+4) (x.2+3) ∨
        ((x.1 : ℕ)+4, (x.2 : ℕ)+3) ∈ witnessStates) := by
  revert x
  decide +kernel

theorem finite_dispatch {q h : ℕ} (hq : 4 ≤ q) (hq' : q ≤ 10)
    (hh : 3 ≤ h) (hh' : h ≤ 43) :
    Admissible q h ∧ (Sharp q h ∨ LowerDegree q h ∨ (q,h) ∈ witnessStates) := by
  have he := finite_dispatch_check
    (⟨q-4, by omega⟩, ⟨h-3, by omega⟩)
  simpa only [Nat.sub_add_cancel hq, Nat.sub_add_cancel hh] using he

private theorem finite_witness_census (x : Fin 7 × Fin 41) :
    ((x.1 : ℕ)+4, (x.2 : ℕ)+3) ∈ witnessStates ↔
      ¬ Sharp (x.1+4) (x.2+3) ∧ ¬ LowerDegree (x.1+4) (x.2+3) := by
  revert x
  decide +kernel

/-- In the bounded search region the reduced list contains exactly the states
that require a finite auxiliary witness. -/
theorem witness_census {q h : ℕ} (hq : 4 ≤ q) (hq' : q ≤ 10)
    (hh : 3 ≤ h) (hh' : h ≤ 43) :
    (q,h) ∈ witnessStates ↔ ¬ Sharp q h ∧ ¬ LowerDegree q h := by
  simpa only [Nat.sub_add_cancel hq, Nat.sub_add_cancel hh] using
    finite_witness_census (⟨q-4, by omega⟩, ⟨h-3, by omega⟩)

private theorem sufficient_eleven_check (x : Fin 41) : Sufficient 11 (x+3) := by
  revert x
  decide +kernel

theorem sufficient_eleven {h : ℕ} (hh : 3 ≤ h) (hh' : h ≤ 43) : Sufficient 11 h := by
  simpa only [Nat.sub_add_cancel hh] using sufficient_eleven_check ⟨h-3, by omega⟩

theorem pascal {q h : ℕ} (hq : 0 < q) :
    ambientDim q h = leftDim q h + rightDim q h := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq)
  simp only [ambientDim, leftDim, rightDim, Nat.succ_sub_one]
  rw [show q.succ + h - 1 = q+h by omega, show q.succ+h=(q+h).succ by omega,
    Nat.choose_succ_succ, add_comm]

theorem ratio {q h : ℕ} (hq : 0 < q) : q * leftDim q h = h * rightDim q h := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq)
  simp only [leftDim, rightDim, Nat.succ_sub_one]
  rw [show q.succ+h-1=q+h by omega, mul_comm q.succ, mul_comm h]
  simpa [Nat.add_sub_cancel_left] using Nat.choose_succ_right_eq (q+h) q

theorem inside_remainder (q h : ℕ) : insideCount q h * h + pairCount q h = leftDim q h := by
  rw [insideCount, pairCount, mul_comm, add_comm, Nat.mod_add_div]

theorem lower_le_upper (q h : ℕ) : lower q h ≤ upper q h :=
  Nat.div_le_div_right (Nat.le_add_right _ _)

theorem ambient_le_upper (q h : ℕ) : ambientDim q h ≤ upper q h * (h+1) := by
  have hp := Nat.mod_add_div (ambientDim q h+h) (h+1)
  have hr := Nat.mod_lt (ambientDim q h+h) (show 0 < h+1 by omega)
  unfold upper
  rw [mul_comm]
  omega

theorem upper_mul_eq (q h : ℕ) :
    upper q h * (h+1) = ambientDim q h + overshoot q h := by
  unfold overshoot
  have he := ambient_le_upper q h
  omega

theorem overshoot_le (q h : ℕ) : overshoot q h ≤ h := by
  have he := Nat.div_mul_le_self (ambientDim q h+h) (h+1)
  unfold overshoot upper
  omega

theorem lower_eq_upper_of_overshoot_zero {q h : ℕ} (he : overshoot q h = 0) :
    lower q h = upper q h := by
  have hu := upper_mul_eq q h
  rw [he, add_zero] at hu
  unfold lower
  rw [← hu, Nat.mul_div_cancel _ (by omega : 0 < h+1)]

theorem lower_add_one_eq_upper_of_overshoot_pos {q h : ℕ} (he : 0 < overshoot q h) :
    lower q h + 1 = upper q h := by
  have hb : upper q h ≤ lower q h + 1 := by
    unfold upper lower
    exact (Nat.div_le_div_right (show ambientDim q h + h ≤ ambientDim q h+(h+1) by omega)).trans_eq
      (Nat.add_div_right _ (by omega))
  have hn : lower q h ≠ upper q h := by
    intro heq
    have hi := Nat.div_mul_le_self (ambientDim q h) (h+1)
    change lower q h * (h+1) ≤ ambientDim q h at hi
    rw [heq, upper_mul_eq] at hi
    omega
  have hl := lower_le_upper q h
  omega

theorem budget_eq {q h : ℕ} (hq : 0 < q) (ha : Admissible q h) :
    projectedBudget q h + insideCount q h = rightDim q h + overshoot q h := by
  have hc : outsideCount q h + (insideCount q h + 2 * pairCount q h) = upper q h :=
    Nat.sub_add_cancel (ha.trans (lower_le_upper q h))
  have he := congrArg (fun x : ℕ => x * (h+1)) hc
  have hm := inside_remainder q h
  have hu := upper_mul_eq q h
  rw [pascal hq] at hu
  unfold projectedBudget
  nlinarith only [he, hm, hu]

theorem sufficient_admissible {q h : ℕ} (hq : 4 ≤ q) (hh : 3 ≤ h)
    (hs : Sufficient q h) : Admissible q h := by
  have hb := inside_remainder q h
  have hr := ratio (h := h) (show 0 < q by omega)
  have hp := pascal (h := h) (show 0 < q by omega)
  have hbr : insideCount q h * q ≤ rightDim q h := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < h)
    have he := Nat.mul_le_mul_right q (show insideCount q h * h ≤ leftDim q h by omega)
    calc
      insideCount q h * q * h = insideCount q h * h * q := by ring
      _ ≤ leftDim q h * q := he
      _ = rightDim q h * h := by rw [mul_comm (leftDim q h), hr, mul_comm]
  have hm := Nat.mod_lt (leftDim q h) (show 0 < h by omega)
  have h2 : 2 * pairCount q h * (h+1) * q ≤ (q-1)*rightDim q h := by
    calc
      _ = (2 * pairCount q h) * q * (h+1) := by ring
      _ ≤ (2*h-1)*q*(h+1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by
          change pairCount q h < h at hm
          omega))
      _ ≤ _ := hs.1
  have h3 : insideCount q h + 2 * pairCount q h * (h+1) ≤ rightDim q h := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < q)
    have he : (q-1)*rightDim q h + rightDim q h = rightDim q h*q := by
      calc
        _ = ((q-1)+1)*rightDim q h := by ring
        _ = _ := by rw [Nat.sub_add_cancel (show 1 ≤ q by omega), mul_comm]
    rw [add_mul]
    omega
  change _ ≤ ambientDim q h / (h+1)
  apply (Nat.le_div_iff_mul_le (by omega : 0 < h+1)).mpr
  rw [hp]
  nlinarith only [hb,h3]

theorem sufficient_sharp {q h : ℕ} (hq : 4 ≤ q) (hh : 3 ≤ h) (hs : Sufficient q h) :
    Sharp q h := by
  have hb := budget_eq (show 0 < q by omega) (sufficient_admissible hq hh hs)
  have hm := Nat.mod_lt (leftDim q h) (show 0 < h by omega)
  change pairCount q h < h at hm
  have he := overshoot_le q h
  have hi : h*(2*h+1)+h+1 ≤ insideCount q h := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < h)).mpr
    exact (mul_comm _ _).le.trans hs.2.2
  unfold Sharp maxPiece
  constructor
  · intro hne
    rw [ite_eq_right hne]
    have hj := Nat.mul_le_mul_right (2*h+1) (show pairCount q h ≤ h-1 by omega)
    exact lt_of_le_of_lt (Nat.add_le_add (Nat.sub_le _ _) le_rfl) (by
      have hh' : (h-1)*(2*h+1)+(2*h+1)*(2*h) = (3*h-1)*(2*h+1) := by
        rw [mul_comm (2*h+1) (2*h), ← add_mul,
          show h-1+2*h=3*h-1 by omega]
      linarith only [hj,hh',hs.2.1])
  · intro _
    have hmax : (if pairCount q h = 0 then h+1 else 2*h+1)*h ≤ h*(2*h+1) := by
      rw [mul_comm h]
      apply Nat.mul_le_mul_right
      split <;> omega
    omega

theorem leftDim_mono_degree {q q' h : ℕ} (hh : 0 < h) (hqq : q ≤ q') :
    leftDim q h ≤ leftDim q' h := by
  unfold leftDim
  rw [← Nat.choose_symm (show q ≤ q+h-1 by omega),
    ← Nat.choose_symm (show q' ≤ q'+h-1 by omega)]
  rw [show q+h-1-q=h-1 by omega, show q'+h-1-q'=h-1 by omega]
  exact Nat.choose_le_choose _ (by omega)

theorem rightDim_mono_degree {q q' h : ℕ} (hq : 0 < q) (hqq : q ≤ q') :
    rightDim q h ≤ rightDim q' h := by
  unfold rightDim
  rw [← Nat.choose_symm (show q-1 ≤ q+h-1 by omega),
    ← Nat.choose_symm (show q'-1 ≤ q'+h-1 by omega)]
  rw [show q+h-1-(q-1)=h by omega, show q'+h-1-(q'-1)=h by omega]
  exact Nat.choose_le_choose _ (by omega)

theorem sufficient_succ {q h : ℕ} (hq : 0 < q) (hh : 0 < h) (hs : Sufficient q h) :
    Sufficient (q+1) h := by
  let B := (2*h-1)*(h+1)
  let R := rightDim q h
  have hd : B*q ≤ (q-1)*R := by
    calc
      _ = (2*h-1)*q*(h+1) := by ring
      _ ≤ _ := hs.1
  have hBR : B ≤ R := by
    apply Nat.le_of_mul_le_mul_right _ hq
    exact hd.trans (by
      rw [mul_comm R q]
      exact Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  have hq' : q-1+1=q := Nat.sub_add_cancel hq
  have hR := rightDim_mono_degree (h := h) hq (Nat.le_succ q)
  refine ⟨?_, hs.2.1.trans_le hR, hs.2.2.trans (leftDim_mono_degree hh (Nat.le_succ q))⟩
  rw [Nat.add_sub_cancel]
  calc
    (2*h-1)*(q+1)*(h+1) = B*q+B := by unfold B; ring
    _ ≤ (q-1)*R + R := Nat.add_le_add hd hBR
    _ = q*R := by
      calc
        _ = (q-1+1)*R := by ring
        _ = _ := by rw [hq']
    _ ≤ q*rightDim (q+1) h := Nat.mul_le_mul_left _ hR

theorem sufficient_mono {q q' h : ℕ} (hq : 0 < q) (hh : 0 < h)
    (hqq : q ≤ q') (hs : Sufficient q h) : Sufficient q' h := by
  induction q', hqq using Nat.le_induction with
  | base => exact hs
  | succ n hn ih => exact sufficient_succ (hq.trans_le hn) hh ih

private theorem right_four_mul (h : ℕ) :
    6*rightDim 4 h = (h+3)*(h+2)*(h+1) := by
  have h2 := Nat.choose_succ_right_eq (h+3) 1
  rw [Nat.choose_one_right, show h+3-1=h+2 by omega] at h2
  have h3 := Nat.choose_succ_right_eq (h+3) 2
  rw [show h+3-2=h+1 by omega] at h3
  unfold rightDim
  rw [show 4+h-1=h+3 by omega, show 4-1=3 by decide]
  calc
    _ = 2*((h+3).choose 3*3) := by ring
    _ = ((h+3).choose 2*2)*(h+1) := by rw [h3]; ring
    _ = _ := by rw [h2]

theorem sufficient_four_large {h : ℕ} (hh : 44 ≤ h) : Sufficient 4 h := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hh
  let h := 44+x
  let R := rightDim 4 h
  let L := leftDim 4 h
  let T := (h+3)*(h+2)*(h+1)
  have hR : 6*R = T := right_four_mul h
  have hL : 24*L = h*T := by
    calc
      _ = 6*(4*L) := by ring
      _ = h*(6*R) := by rw [ratio (q := 4) (h := h) (by decide)]; ring
      _ = _ := by rw [hR]
  have ha : 6*(2*h)*4*(h+1) ≤ 3*T := by
    dsimp only [h, T]
    nlinarith [Nat.zero_le (x^2), Nat.zero_le (x^3)]
  have hb : 6*(3*h)*(2*h+1) < T := by
    dsimp only [h, T]
    nlinarith [Nat.zero_le (x^2), Nat.zero_le (x^3)]
  have hc : 24*(h*(2*h+1)+h+1) ≤ T := by
    dsimp only [h, T]
    nlinarith [Nat.zero_le (x^2), Nat.zero_le (x^3)]
  change Sufficient 4 h
  refine ⟨?_, ?_, ?_⟩
  · change (2*h-1)*4*(h+1) ≤ 3*R
    have hd := Nat.mul_le_mul_right (h+1) (Nat.mul_le_mul_right 4 (Nat.sub_le (2*h) 1))
    have he : 2*h*4*(h+1) ≤ 3*R := by
      rw [← hR] at ha
      nlinarith only [ha]
    exact hd.trans he
  · have hd := Nat.mul_le_mul_right (2*h+1) (Nat.sub_le (3*h) 1)
    change (3*h-1)*(2*h+1) < R
    rw [← hR] at hb
    exact hd.trans_lt (by nlinarith only [hb])
  · change h*(h*(2*h+1)+h+1) ≤ L
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 24)
    calc
      _ = h*(24*(h*(2*h+1)+h+1)) := by ring
      _ ≤ h*T := Nat.mul_le_mul_left h hc
      _ = _ := hL.symm

/-- Every state is admissible and is dispatched to the sharper criterion,
the lower exterior degree, or the explicit 26-state list. -/
theorem arithmetic_dispatch {q h : ℕ} (hq : 4 ≤ q) (hh : 3 ≤ h) :
    Admissible q h ∧ (Sharp q h ∨ LowerDegree q h ∨ (q,h) ∈ witnessStates) := by
  suffices Sufficient q h ∨
      (Admissible q h ∧ (Sharp q h ∨ LowerDegree q h ∨ (q,h) ∈ witnessStates)) by
    rcases this with hs | hs
    · exact ⟨sufficient_admissible hq hh hs, Or.inl (sufficient_sharp hq hh hs)⟩
    · exact hs
  by_cases hl : 44 ≤ h
  · exact Or.inl (sufficient_mono (by decide) (by omega) hq (sufficient_four_large hl))
  by_cases hd : 11 ≤ q
  · exact Or.inl (sufficient_mono (by decide) (by omega) hd (sufficient_eleven hh (by omega)))
  · exact Or.inr (finite_dispatch hq (by omega) hh (by omega))

end

end PureCone
