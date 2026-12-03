import BDdGLeanFormalization.GeneralDegree.CubicAlternative.Seed53VirtualChain
import Mathlib.Tactic

open BDD.GeneralDegree.CubicAlternative PacketData

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

example : seed53ChainCheck seed53HistoricalPlans 8 7 55 130 0 1356 = true :=
  seed53_historical_chain_checked

private def corrupted := seed53HistoricalPlans.set! 7
  { seed53HistoricalPlans[7]! with rightRank := 1432 }

example : seed53ChainCheck corrupted 8 7 55 130 0 1356 = false := by decide +kernel
