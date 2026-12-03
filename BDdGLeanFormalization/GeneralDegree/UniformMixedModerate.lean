module

public import BDdGLeanFormalization.GeneralDegree.UniformMixedEndpoint
public import BDdGLeanFormalization.GeneralDegree.UniformMixedEntry
public import BDdGLeanFormalization.GeneralDegree.OrdinarySoundness
public import BDdGLeanFormalization.Computations

/-! # Balanced descent in the moderate degree ranges -/

namespace BDD.GeneralDegree.UniformMixed

@[expose] public section

variable {K : Type*} [Field K] [Infinite K]

theorem moderate_achieves_of_invariant {q H : ℕ} (hi : ∀ j, PureCone.Interpolates K q j)
    (hq : 5 ≤ q) (hH : 4 ≤ H) (hLocal : ∀ j, H-1 ≤ j → LocalSize q j) :
    ∀ h a b (tag : GroupTag) (dual : Bool), H ≤ h → Balanced q h a b →
      q*(q-1)*h ≤ b → potential q H h ≤ 2*(q : ℤ)*((a : ℤ)+b) →
      OrdinaryAchieves K (state q h a b tag dual) := by
  intro h
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    intro a b tag dual hh hbal hreserve hpot
    by_cases ha : a ≤ h+1
    · exact endpoint_achieves hi hq (by omega) (hLocal h (by omega)) ha hbal
    obtain ⟨α,β,checked,hchild,hreg,hboundary⟩ :=
      moderate_split (tag := tag) (dual := dual) hq (by omega) (by omega)
        (hLocal h (by omega)) hbal (fun _ => hreserve)
    apply InternalStep.sound_ordinary rfl checked
    by_cases hr : 0 < slack q h a b
    · have hne : h ≠ H := by
        intro eq
        subst h
        have hl := (capacities (by omega : 1 ≤ q) (by omega : 1 ≤ H)).2.1
        have hQ : 0 < (q : ℤ) := by exact_mod_cast (show 0 < q by omega)
        have hZ : 0 < (H : ℤ) := by exact_mod_cast (show 0 < H by omega)
        have hz := mul_lt_mul_of_pos_left hr hQ
        change 0 < (q : ℤ)*(L q H-(H : ℤ)*((a : ℤ)+b)) at hz
        unfold potential at hpot
        have hpot' : R q H ≤ (q : ℤ)*((a : ℤ)+b) := by linarith only [hpot]
        have hm := mul_le_mul_of_nonneg_left hpot' hZ.le
        linarith only [hl,hz,hm]
      obtain ⟨hb,hp⟩ := hreg hr
      have hc : q*(q-1)*(h-1) ≤ a-α+β := by
        have he := Nat.mul_le_mul_left (q*(q-1)) (Nat.sub_le h 1)
        omega
      have hpot' : potential q H (h-1) ≤ 2*(q : ℤ)*((α : ℤ)+(a-α+β : ℕ)) := by
        have hd : (0 : ℤ) ≤ 2*(q : ℤ) := by positivity
        have hZ : (a : ℤ)+b < (α : ℤ)+(a-α+β : ℕ)+((q-1 : ℕ) : ℤ)*(h : ℤ) := by
          exact_mod_cast hp
        rw [Nat.cast_sub (by omega : 1 ≤ q)] at hZ
        push_cast at hZ
        have hm := mul_le_mul_of_nonneg_left hZ.le hd
        have he := potential_step (q := q) (H := H) (by omega : 1 ≤ h)
        push_cast
        linarith only [he,hm,hpot]
      exact ih (h-1) (by omega) α (a-α+β) .cone dual (by omega) hchild hc hpot'
    · have hb := hboundary (le_of_not_gt hr)
      exact endpoint_achieves hi hq (by omega) (hLocal (h-1) (by omega)) (by omega) hchild

private theorem moderate_of_entry {q H h a b : ℕ} {tag : GroupTag} {dual : Bool}
    (hi : ∀ j, PureCone.Interpolates K q j) (hq : 5 ≤ q) (hH : 4 ≤ H)
    (hLocal : ∀ j, H-1 ≤ j → LocalSize q j) (hh : H ≤ h)
    (bal : Balanced q h a b) (res : Reserve q h b)
    (hpot : EntryPotential q H h) (hres : EntryReserve q h) :
    OrdinaryAchieves K (state q h a b tag dual) := by
  have hqZ : (1 : ℤ) ≤ (q : ℤ) := by exact_mod_cast (show 1 ≤ q by omega)
  have hres' : (7 : ℤ)*N q h ≤ 8*(b : ℤ)*((h : ℤ)+1)^2 := by
    unfold Reserve at res
    exact_mod_cast res
  have he : (q : ℤ)*((q : ℤ)-1)*(h : ℤ) ≤ (b : ℤ) := by
    apply le_of_mul_le_mul_right _ (show (0 : ℤ) < 8*((h : ℤ)+1)^2 by positivity)
    unfold EntryReserve at hres
    linarith only [hres,hres']
  have hz : ((q*(q-1)*h : ℕ) : ℤ) ≤ (b : ℤ) := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ q)]
    exact he
  let t := (q : ℤ)*h+1
  have ht : 0 < t := by dsimp [t]; positivity
  have hb : N q h ≤ t*((a : ℤ)+b) := by
    have hm := mul_le_mul_of_nonneg_right hqZ (show (0 : ℤ) ≤ (h : ℤ) by positivity)
    have hl := mul_le_mul_of_nonneg_left (show (h : ℤ)+1 ≤ t by dsimp [t]; linarith only [hm])
      (show (0 : ℤ) ≤ (b : ℤ) by positivity)
    have bal := signed_balance bal
    change (a : ℤ)*t+(b : ℤ)*((h : ℤ)+1) = N q h at bal
    linarith only [hl,bal]
  have hP : potential q H h ≤ 2*(q : ℤ)*((a : ℤ)+b) := by
    apply le_of_mul_le_mul_left _ ht
    have hi := mul_le_mul_of_nonneg_left hb (show (0 : ℤ) ≤ 2*(q : ℤ) by positivity)
    change t*potential q H h ≤ 2*(q : ℤ)*N q h at hpot
    linarith only [hpot,hi]
  exact moderate_achieves_of_invariant hi hq hH hLocal h a b tag dual hh bal (by exact_mod_cast hz) hP

theorem moderate_achieves_of_interpolates {q h a b : ℕ} {tag : GroupTag} {dual : Bool}
    (hi : ∀ j, PureCone.Interpolates K q j)
    (range : (q = 5 ∧ 64 ≤ h) ∨ (6 ≤ q ∧ q ≤ 259 ∧ 88 ≤ h))
    (bal : Balanced q h a b) (res : Reserve q h b) :
    OrdinaryAchieves K (state q h a b tag dual) := by
  rcases range with ⟨rfl, hh⟩ | ⟨hq,hQ,hh⟩
  · have e := entry_propagates (by decide : 5 ≤ 5) (by decide : 4 ≤ 41)
      (by decide : 41 ≤ 64) (local_five (by decide)) hh entry_five.1 entry_five.2
    exact moderate_of_entry hi (by decide) (by decide) (fun _ hs => local_five hs) (by omega) bal res e.1 e.2
  · have H := entry_common hq hQ
    have e := entry_propagates (by omega : 5 ≤ q) (by decide : 4 ≤ 61)
      (by decide : 61 ≤ 88) (local_moderate (by omega) hQ (by decide)) hh H.1 H.2
    exact moderate_of_entry hi (by omega) (by decide)
      (fun _ hs => local_moderate (by omega) hQ hs) (by omega) bal res e.1 e.2

omit [Infinite K] in
theorem moderate_achieves_of_computations [CharZero K]
    (hc : BDD.Computations.ComputeOK) {q h a b : ℕ} {tag : GroupTag} {dual : Bool}
    (range : (q = 5 ∧ 64 ≤ h) ∨ (6 ≤ q ∧ q ≤ 259 ∧ 88 ≤ h))
    (bal : Balanced q h a b) (res : Reserve q h b) :
    OrdinaryAchieves K (state q h a b tag dual) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hq : 4 ≤ q := by rcases range with h|h <;> have := h.1 <;> omega
  exact moderate_achieves_of_interpolates
    (fun j => PureCone.Archived.interpolates_of_matrix_ranks (BDD.Computations.computeOK_iff.mp hc).2 q j hq)
    range bal res

end
end BDD.GeneralDegree.UniformMixed
