module

public import BDdGLeanFormalization.GeneralDegree.SmallBlocks.Witness
public import BDdGLeanFormalization.GeneralDegree.SmallBlocks.PilotData
public import BDdGLeanFormalization.GeneralDegree.FunnelReplay
import Mathlib.Tactic

/-! # Actual child ranks at the sixteen leaves of the literal quartic pilots -/

namespace BDD.GeneralDegree.SmallBlocks.Pilots

@[expose] public section

def endpoint : MixedPath → MixedState
  | .terminal s _ => s
  | .split _ _ next => endpoint next
  | .rankInput s => s

variable {K : Type*} [Field K] [CharZero K]

private theorem funnel_endpoint (hc : BDD.Computations.ComputeOK) {s : MixedState}
    (hs : Terminal.check s .funnel4 = true) (hb : s.blocks = [])
    (hv : s.validBudget [] = true) : SmallAchieves K s :=
  (smallAchieves_iff_ordinary K hb hv).mpr (Terminal.funnel4_achieves_of_computations hc hs)

theorem root_5000_1304624092_left_leaf (hc : BDD.Computations.ComputeOK) :
    SmallAchieves K (endpoint root_5000_1304624092.left) :=
  funnel_endpoint hc (by decide +kernel) rfl (by decide +kernel)

theorem root_5000_1304624092_right_leaf :
    SmallAchieves K (endpoint root_5000_1304624092.right) :=
  Terminal.groupedSquare_five_two_achieves (u := 54) (v := 1) (allocation := [54, 1])
    (by decide) rfl (by decide +kernel)

theorem root_5000_1304624093_left_leaf (hc : BDD.Computations.ComputeOK) :
    SmallAchieves K (endpoint root_5000_1304624093.left) :=
  funnel_endpoint hc (by decide +kernel) rfl (by decide +kernel)

theorem root_5000_1304624093_right_leaf :
    SmallAchieves K (endpoint root_5000_1304624093.right) :=
  Terminal.groupedSquare_five_two_achieves (u := 54) (v := 3) (allocation := [54, 3])
    (by decide) rfl (by decide +kernel)

theorem root_5001_1305406514_left_leaf (hc : BDD.Computations.ComputeOK) :
    SmallAchieves K (endpoint root_5001_1305406514.left) :=
  funnel_endpoint hc (by decide +kernel) rfl (by decide +kernel)

theorem root_5001_1305406514_right_leaf :
    SmallAchieves K (endpoint root_5001_1305406514.right) :=
  Terminal.groupedSquare_five_two_achieves (u := 210) (v := 1) (allocation := [210, 1])
    (by decide) rfl (by decide +kernel)

theorem root_5001_1305406515_left_leaf (hc : BDD.Computations.ComputeOK) :
    SmallAchieves K (endpoint root_5001_1305406515.left) :=
  funnel_endpoint hc (by decide +kernel) rfl (by decide +kernel)

theorem root_5001_1305406515_right_leaf :
    SmallAchieves K (endpoint root_5001_1305406515.right) :=
  Terminal.groupedSquare_five_two_achieves (u := 210) (v := 3) (allocation := [210, 3])
    (by decide) rfl (by decide +kernel)

theorem root_5002_1306189249_left_leaf (hc : BDD.Computations.ComputeOK) :
    SmallAchieves K (endpoint root_5002_1306189249.left) :=
  funnel_endpoint hc (by decide +kernel) rfl (by decide +kernel)

theorem root_5002_1306189249_right_leaf :
    SmallAchieves K (endpoint root_5002_1306189249.right) :=
  Terminal.groupedSquare_five_two_achieves (u := 115) (v := 4) (allocation := [115, 4])
    (by decide) rfl (by decide +kernel)

theorem root_5002_1306189250_left_leaf (hc : BDD.Computations.ComputeOK) :
    SmallAchieves K (endpoint root_5002_1306189250.left) :=
  funnel_endpoint hc (by decide +kernel) rfl (by decide +kernel)

theorem root_5002_1306189250_right_leaf :
    SmallAchieves K (endpoint root_5002_1306189250.right) :=
  Terminal.groupedSquare_five_two_achieves (u := 117) (v := 1) (allocation := [117, 1])
    (by decide) rfl (by decide +kernel)

theorem root_5004_1307755658_left_leaf (hc : BDD.Computations.ComputeOK) :
    SmallAchieves K (endpoint root_5004_1307755658.left) :=
  funnel_endpoint hc (by decide +kernel) rfl (by decide +kernel)

theorem root_5004_1307755658_right_leaf :
    SmallAchieves K (endpoint root_5004_1307755658.right) :=
  Terminal.groupedSquare_five_two_achieves (u := 2179) (v := 4) (allocation := [1660, 4])
    (by decide) rfl (by decide +kernel)

theorem root_5004_1307755659_left_leaf (hc : BDD.Computations.ComputeOK) :
    SmallAchieves K (endpoint root_5004_1307755659.left) :=
  funnel_endpoint hc (by decide +kernel) rfl (by decide +kernel)

theorem root_5004_1307755659_right_leaf :
    SmallAchieves K (endpoint root_5004_1307755659.right) :=
  Terminal.groupedSquare_five_two_achieves (u := 2181) (v := 1) (allocation := [1664, 1])
    (by decide) rfl (by decide +kernel)

end
end BDD.GeneralDegree.SmallBlocks.Pilots
