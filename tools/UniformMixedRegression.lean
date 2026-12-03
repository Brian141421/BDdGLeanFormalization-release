import BDdGLeanFormalization.GeneralDegree.UniformMixed

open BDD.GeneralDegree BDD.GeneralDegree.UniformMixed

section
variable (K : Type*) [Field K] [CharZero K] (hc : BDD.Computations.ComputeOK)

example : OrdinaryAchieves K (state 5 64 13 172836 .cone false) :=
  achieves_of_computations hc (Or.inr (Or.inl ⟨rfl, by decide⟩))
    (by rw [UniformMixed.Balanced, ← replayCapacity_eq]; decide +kernel)
    (by rw [Reserve, ← replayCapacity_eq]; decide +kernel)

example : OrdinaryAchieves K (state 5 64 78 172515 .cone true) :=
  achieves_of_computations hc (Or.inr (Or.inl ⟨rfl, by decide⟩))
    (by rw [UniformMixed.Balanced, ← replayCapacity_eq]; decide +kernel)
    (by rw [Reserve, ← replayCapacity_eq]; decide +kernel)

example : OrdinaryAchieves K (state 5 64 17563 86166 .cone false) :=
  achieves_of_computations hc (Or.inr (Or.inl ⟨rfl, by decide⟩))
    (by rw [UniformMixed.Balanced, ← replayCapacity_eq]; decide +kernel)
    (by rw [Reserve, ← replayCapacity_eq]; decide +kernel)

example : OrdinaryAchieves K (state 6 88 769583 4574240 .cone false) :=
  achieves_of_computations hc (Or.inr (Or.inr (Or.inl (by decide))))
    (by rw [UniformMixed.Balanced, ← replayCapacity_eq]; decide +kernel)
    (by rw [Reserve, ← replayCapacity_eq]; decide +kernel)

example : OrdinaryAchieves K (state 260 3 19 745643 .cone false) :=
  achieves_of_computations hc (Or.inr (Or.inr (Or.inr (by decide))))
    (by rw [UniformMixed.Balanced, ← replayCapacity_eq]; decide +kernel)
    (by rw [Reserve, ← replayCapacity_eq]; decide +kernel)

example : OrdinaryAchieves K (state 261 3 18 754438 .cone false) :=
  achieves_of_computations hc (Or.inr (Or.inr (Or.inr (by decide))))
    (by rw [UniformMixed.Balanced, ← replayCapacity_eq]; decide +kernel)
    (by rw [Reserve, ← replayCapacity_eq]; decide +kernel)

example : OrdinaryAchieves K (state 260 4 36 39558330 .cone true) :=
  achieves_of_computations hc (Or.inr (Or.inr (Or.inr (by decide))))
    (by rw [UniformMixed.Balanced, ← replayCapacity_eq]; decide +kernel)
    (by rw [Reserve, ← replayCapacity_eq]; decide +kernel)

end

example : (RightSystem.mk 1000 [(1,17),(2,5),(3,5)] 958 0).rect = true :=
  rect_three_of_margins false (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

example : (RightSystem.mk 1000 [(0,17),(0,5),(0,5)] 1000 0).rect = true := by decide +kernel

example : ¬UniformMixed.Balanced 5 64 14 172836 := by rw [UniformMixed.Balanced, ← replayCapacity_eq]; decide +kernel

example : ¬LocalSize 260 3 := by
  unfold LocalSize
  rw [show R 260 3 = (replayCapacity 259 3 : ℤ) by rw [replayCapacity_eq]]
  decide +kernel

example : slack 5 64 78 172515 ≤ 0 := by
  change ((capacity 5 63 : ℕ) : ℤ)-64*(78+172515) ≤ 0
  rw [← replayCapacity_eq]
  decide +kernel

example : 0 < slack 5 64 17563 86166 := by
  change (0 : ℤ) < ((capacity 5 63 : ℕ) : ℤ)-64*(17563+86166)
  rw [← replayCapacity_eq]
  decide +kernel
