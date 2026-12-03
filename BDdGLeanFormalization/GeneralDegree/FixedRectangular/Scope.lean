module

public import BDdGLeanFormalization.GeneralDegree.Replay

/-! The field-independent scope of fixed rectangular replay. -/

namespace BDD.GeneralDegree

@[expose] public section

def LocalBlock.fixed : LocalBlock → Bool
  | .unit | .five | .two | .four => true
  | _ => false

def LocalBlock.groupedFixed : LocalBlock → Bool
  | .five | .two | .four => true
  | _ => false

/-- Each listed group has a fixed ordered seed with enough room for its
common-factor model, or lies in one of the primal FIVE boundary cases. -/
def MixedState.fixedSupported (s : MixedState) : Bool :=
  s.blocks.isEmpty ||
    (decide (2 ≤ s.degree ∧ 2 ≤ s.height) && blocksValid s.blocks &&
      s.blocks.all fun x =>
        let u := x.block.shape
        let d := if s.dual then u.height else u.degree
        let c := if s.dual then u.degree else u.height
        x.block.fixed && decide (d+1 ≤ s.degree) &&
          match s.tag with
          | .tangent => decide (c ≤ s.height)
          | .cone => decide (c ≤ s.height+1) &&
              (decide (d+2 ≤ s.degree) ||
                (!s.dual && decide (s.degree = 4 ∧ 5 ≤ s.height ∧ s.blocks = [⟨.five, x.count⟩])))
          | .enhanced => !s.dual && decide (c ≤ s.height) &&
              (decide (d+2 ≤ s.degree) ||
                decide (x.block = .five ∧ s.degree = 4 ∧ 6 ≤ s.height)))

/-- Check the supported labels along the recorded path. The original checker
still verifies every transition, offset and allocation. -/
def MixedPath.fixedRectClosed : MixedPath → Bool
  | .split s _ next => s.fixedSupported && next.fixedRectClosed
  | .terminal s (.groupedSquare _) =>
      s.fixedSupported && s.dual && decide (s.tag = .cone ∧ s.height = 2) &&
        s.blocks.all (fun x => x.block.groupedFixed)
  | .terminal s .cone | .terminal s .square | .terminal s (.paired ..) | .terminal s .funnel4 =>
      s.blocks.isEmpty
  | .rankInput _ => false

def RootRecord.fixedRectClosedCheck (z : RootRecord) (key : RootKey) : Bool :=
  z.split.blocks.all (fun x => x.block.fixed) && z.left.fixedRectClosed &&
    z.right.fixedRectClosed && z.check key []

end
end BDD.GeneralDegree
