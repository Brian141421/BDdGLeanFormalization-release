module

public import BDdGLeanFormalization.Trivector.Classification
public import BDdGLeanFormalization.Rank.Historical.Gr3_10
public import BDdGLeanFormalization.Rank.Historical.Gr3_11
public import BDdGLeanFormalization.Rank.Historical.Gr3_12
public import BDdGLeanFormalization.Rank.Historical.Gr3_13

/-! # Closed ordinary cubic checkpoints from archived frames -/

namespace Trivector

@[expose] public section

open BDD.GeneralDegree

theorem historical_checkpoints_ten (K : Type*) [Field K] [CharZero K] :
    OrdinaryCheckpoints K 10 :=
  ⟨Gr3_10.Order5.rank_lower K, Gr3_10.Order6.rank_lower K⟩

theorem historical_checkpoints_eleven (K : Type*) [Field K] [CharZero K] :
    OrdinaryCheckpoints K 11 :=
  ⟨Gr3_11.Order6.rank_lower K, Gr3_11.Order7.rank_lower K⟩

theorem historical_checkpoints_twelve (K : Type*) [Field K] [CharZero K] :
    OrdinaryCheckpoints K 12 :=
  ⟨Gr3_12.Order7.rank_lower K, Gr3_12.Order8.rank_lower K⟩

theorem historical_checkpoints_thirteen (K : Type*) [Field K] [CharZero K] :
    OrdinaryCheckpoints K 13 :=
  ⟨Gr3_13.Order9.rank_lower K, Gr3_13.Order10.rank_lower K⟩

theorem historical_checkpoints (K : Type*) [Field K] [CharZero K] (n : ℕ)
    (hn : 10 ≤ n) (hb : n ≤ 13) : OrdinaryCheckpoints K n := by
  interval_cases n
  · exact historical_checkpoints_ten K
  · exact historical_checkpoints_eleven K
  · exact historical_checkpoints_twelve K
  · exact historical_checkpoints_thirteen K

end

end Trivector
