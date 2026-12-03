import BDdGLeanFormalization.GeneralDegree.SmallBlocks.PilotData
import BDdGLeanFormalization.GeneralDegree.SmallBlocks.Witness

open BDD.GeneralDegree BDD.GeneralDegree.SmallBlocks BDD.GeneralDegree.SmallBlocks.Pilots

example : root_5000_1304624092.check root_5000_1304624092.key [] = true :=
  root_5000_1304624092_checked
example : root_5000_1304624093.check root_5000_1304624093.key [] = true :=
  root_5000_1304624093_checked
example : root_5001_1305406514.check root_5001_1305406514.key [] = true :=
  root_5001_1305406514_checked
example : root_5001_1305406515.check root_5001_1305406515.key [] = true :=
  root_5001_1305406515_checked
example : root_5002_1306189249.check root_5002_1306189249.key [] = true :=
  root_5002_1306189249_checked
example : root_5002_1306189250.check root_5002_1306189250.key [] = true :=
  root_5002_1306189250_checked
example : root_5004_1307755658.check root_5004_1307755658.key [] = true :=
  root_5004_1307755658_checked
example : root_5004_1307755659.check root_5004_1307755659.key [] = true :=
  root_5004_1307755659_checked

private def square (q a b u v : ℕ) : MixedState :=
  ⟨q,2,a,b,blocks u v,.cone,true,0⟩

example : Terminal.check (square 10 0 15 1 1) (.groupedSquare [1,0]) = true := by decide +kernel
example : Terminal.check (square 12 1 15 1 1) (.groupedSquare [1,0]) = true := by decide +kernel
example : Terminal.check (square 10 0 19 1 0) (.groupedSquare [1]) = true := by decide +kernel
example : Terminal.check (square 10 0 18 0 1) (.groupedSquare [0]) = true := by decide +kernel
example : Terminal.check (square 10 0 22 0 0) (.groupedSquare []) = true := by decide +kernel

private def changePacking (p : MixedPath) (toggle : Bool) : MixedPath :=
  match p with
  | .split s x next => .split s x (changePacking next toggle)
  | .terminal s (.groupedSquare _) =>
    if toggle then .terminal {s with dual := false} (.groupedSquare [1660,4])
    else .terminal s (.groupedSquare [2179,4])
  | p => p

private def changeFirstStep (p : MixedPath) : MixedPath :=
  match p with
  | .split s x next => .split s {x with insideTangents := x.insideTangents+1} next
  | p => p

private def badAllocation : RootRecord :=
  {root_5004_1307755658 with right := changePacking root_5004_1307755658.right false}
private def badDual : RootRecord :=
  {root_5004_1307755658 with right := changePacking root_5004_1307755658.right true}
private def badGroup : RootRecord :=
  {root_5004_1307755658 with split := {root_5004_1307755658.split with blocks := blocks 2180 4}}
private def badInternal : RootRecord :=
  {root_5004_1307755658 with left := changeFirstStep root_5004_1307755658.left}

example : badAllocation.check badAllocation.key [] = false := by decide +kernel
example : badDual.check badDual.key [] = false := by decide +kernel
example : badGroup.check badGroup.key [] = false := by decide +kernel
example : badInternal.check badInternal.key [] = false := by decide +kernel

section

variable (K : Type*) [Field K] [CharZero K]

private theorem fills (q a b u v : ℕ) (l : List ℕ) (hq : 8 ≤ q)
    (hc : Terminal.check (square q a b u v) (.groupedSquare l) = true) :
    DualConeFills (q-1) a b u v (includeCoordinates K 7 (q+2)) (includeCoordinates K 9 (q+2)) :=
  Terminal.groupedSquare_five_two_fills (s := square q a b u v) hq rfl hc

example : DualConeFills 9 0 15 1 1 (includeCoordinates K 7 12) (includeCoordinates K 9 12) :=
  fills K 10 0 15 1 1 [1,0] (by decide) (by decide +kernel)
example : DualConeFills 11 1 15 1 1 (includeCoordinates K 7 14) (includeCoordinates K 9 14) :=
  fills K 12 1 15 1 1 [1,0] (by decide) (by decide +kernel)
example : DualConeFills 9 0 19 1 0 (includeCoordinates K 7 12) (includeCoordinates K 9 12) :=
  fills K 10 0 19 1 0 [1] (by decide) (by decide +kernel)
example : DualConeFills 9 0 18 0 1 (includeCoordinates K 7 12) (includeCoordinates K 9 12) :=
  fills K 10 0 18 0 1 [0] (by decide) (by decide +kernel)
example : DualConeFills 9 0 22 0 0 (includeCoordinates K 7 12) (includeCoordinates K 9 12) :=
  fills K 10 0 22 0 0 [] (by decide) (by decide +kernel)

end

section

variable (K : Type*) [Field K] [CharZero K]

example : SmallAchieves K (square 10 0 15 1 1) :=
  Terminal.groupedSquare_five_two_achieves (allocation := [1,0]) (u := 1) (v := 1)
    (by decide) rfl (by decide +kernel)
example : SmallAchieves K (square 12 1 15 1 1) :=
  Terminal.groupedSquare_five_two_achieves (allocation := [1,0]) (u := 1) (v := 1)
    (by decide) rfl (by decide +kernel)
example : SmallAchieves K (square 10 0 19 1 0) :=
  Terminal.groupedSquare_five_two_achieves (allocation := [1]) (u := 1) (v := 0)
    (by decide) rfl (by decide +kernel)
example : SmallAchieves K (square 10 0 18 0 1) :=
  Terminal.groupedSquare_five_two_achieves (allocation := [0]) (u := 0) (v := 1)
    (by decide) rfl (by decide +kernel)
example : SmallAchieves K (square 10 0 22 0 0) :=
  Terminal.groupedSquare_five_two_achieves (allocation := []) (u := 0) (v := 0)
    (by decide) rfl (by decide +kernel)

private def terminalState (p : MixedPath) : Option (MixedState × Terminal) :=
  match p with
  | .split _ _ next => terminalState next
  | .terminal s t => some (s,t)
  | .rankInput _ => none

private def terminal5004Lower : MixedState :=
  ((terminalState root_5004_1307755658.right).getD (square 10 0 22 0 0,.square)).1
private def terminal5004Upper : MixedState :=
  ((terminalState root_5004_1307755659.right).getD (square 10 0 22 0 0,.square)).1

example : SmallAchieves K terminal5004Lower :=
  Terminal.groupedSquare_five_two_achieves (allocation := [1660,4]) (u := 2179) (v := 4)
    (by decide) rfl (by decide +kernel)
example : SmallAchieves K terminal5004Upper :=
  Terminal.groupedSquare_five_two_achieves (allocation := [1664,1]) (u := 2181) (v := 1)
    (by decide) rfl (by decide +kernel)

example : Module.finrank K ((Five.configuration K).tilted) = 63 :=
  (Five.configuration K).tilted_ranks.2.2
example : Module.finrank K ((Two.configuration K).tilted) = 116 :=
  (Two.configuration K).tilted_ranks.2.2

end
