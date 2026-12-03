module

public import BDdGLeanFormalization.Trivector.ExceptionRanks
public import BDdGLeanFormalization.Trivector.HistoricalEight
public import BDdGLeanFormalization.Trivector.HistoricalCheckpoints
public import BDdGLeanFormalization.Rank.Historical.Rect6
public import BDdGLeanFormalization.Rank.Historical.Rect7
import Mathlib.Algebra.CharZero.Infinite

/-! # The cubic rank classification from the remaining finite rank inputs -/

namespace Trivector

@[expose] public section

variable {K : Type*} [Field K] [CharZero K]

/-- The cubic classification in every ambient dimension at least six. The exceptional
ranks, the small ordinary checkpoints and the two larger rectangles are already supplied. -/
theorem classification_of_finite_ranks
    (rect : ∀ d, 4 ≤ d → d ≤ 5 → Rect K d)
    (b54 : B K 54)
    (fBases : ∀ n, 31 ≤ n → n ≤ 57 → ∀ e, F K n e)
    (ordinaryBases : ∀ n, 14 ≤ n → n ≤ 43 → OrdinaryCheckpoints K n) :
    ∀ n r, 6 ≤ n → fullGenericRank K n r = expectedRank n r := by
  refine classification_with_checked_exceptions ?_ b54 fBases ?_
  · intro d hlo hhi
    by_cases h6 : d = 6
    · subst d
      exact HistoricalRect6.fills K
    by_cases h7 : d = 7
    · subst d
      exact HistoricalRect7.fills K
    exact rect d hlo (by omega)
  · intro n hn h43 h9
    by_cases h8 : n = 8
    · subst n
      exact historical_eight_checkpoints K
    by_cases h13 : n ≤ 13
    · exact historical_checkpoints K n (by omega) h13
    exact ordinaryBases n (by omega) h43

end

end Trivector
