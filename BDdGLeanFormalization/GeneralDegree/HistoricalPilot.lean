module

public import BDdGLeanFormalization.GeneralDegree.Classification

/-! # A reflected historical pilot

Main reduced-finite-remainder archive, `certificates/k4_260_4999.jsonl.gz`, line 134.
The payload is checked by the same kernel-visible checker as the imported
records. The theorem exposes the local-rule dependencies.
-/

namespace BDD.GeneralDegree

@[expose] public section

def pilot376Key : RootKey := ⟨4,376,568209⟩

def pilot376 : RootRecord :=
  ⟨pilot376Key, ⟨false,562228,5981,[],-42,-168⟩,
    .split ⟨4,375,562228,5981,[],.enhanced,false,-42⟩ ⟨556375,5692,0⟩
      (.terminal ⟨4,374,556375,11545,[],.cone,false,0⟩ .funnel4),
    .split ⟨376,3,5981,562228,[],.tangent,true,-168⟩ ⟨0,17770,0⟩
      (.terminal ⟨376,2,0,23751,[],.cone,true,0⟩ .cone)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem checked_pilot376 : pilot376.check pilot376Key [] = true := by
  norm_num [pilot376, pilot376Key, RootRecord.check, MixedPath.check, RootStep.check,
    RootKey.wellFormed, RootKey.nominal, InternalStep.check, MixedState.projections,
    MixedState.validBudget, blocksValid, Compatible, HyperplaneBudgets.leftBudget,
    RightSystem.rect, RightSystem.nominal, prefixMargins, Terminal.check,
    replayCapacity, tangentSize, Nat.fast_choose, Nat.descFactorial, Nat.factorial, min_def] ; decide +kernel

theorem replay_pilot376 (K : Type*) [Field K]
    {mixed : MixedState → Prop} {right : MixedState → InternalStep → RightSystem → Prop}
    (rules : RuleSoundness mixed (AchievesRoot K) right) : AchievesRoot K pilot376Key :=
  RootRecord.sound rules (fun _ h => (List.not_mem_nil h).elim) checked_pilot376

end

end BDD.GeneralDegree
