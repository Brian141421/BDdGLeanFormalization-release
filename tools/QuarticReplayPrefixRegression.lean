import BDdGLeanFormalization.GeneralDegree.CubicAlternative.QuarticReplayPrefix
import Mathlib.Tactic

open Module exteriorPower BDD.GeneralDegree BDD.GeneralDegree.CubicAlternative

set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

-- The two dependencies named at L2 and R0 of (5,39,5540).
example : quarticChunkCheck 34 538 40 523 = true := by decide +kernel
example : quarticChunkCheck 36 630 42 629 = true := by decide +kernel

-- The adjacent filling order cannot serve as an independent prefix.
example : quarticChunkCheck 34 539 40 523 = false := by decide +kernel
example : quarticChunkCheck 34 538 37 523 = false := by decide +kernel
example : quarticChunkCheck 36 630 42 631 = false := by decide +kernel

example {K : Type} [Field K] [CharZero K] (h : ExtendedComputeOK) :
    ∃ T : Fin 523 → Submodule K (Fin 40 → K), (∀ i, finrank K (T i) = 4) ∧
      iSupIndep (fun i => wedgePiece (T i) 3) :=
  quartic_prefix_of_checked_chunk h (height := 34) (order := 538) (by decide +kernel)

example {K : Type} [Field K] [CharZero K] (h : ExtendedComputeOK) :
    ∃ T : Fin 629 → Submodule K (Fin 42 → K), (∀ i, finrank K (T i) = 4) ∧
      iSupIndep (fun i => wedgePiece (T i) 3) :=
  quartic_prefix_of_checked_chunk h (height := 36) (order := 630) (by decide +kernel)
