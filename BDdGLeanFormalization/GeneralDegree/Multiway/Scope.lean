module

public import BDdGLeanFormalization.GeneralDegree.FixedRectangular.Scope

/-! Numerical support for the additional ordered labels. -/

namespace BDD.GeneralDegree

@[expose] public section

def LocalBlock.multiway : LocalBlock → Bool
  | .multi _ | .reverseMulti _ => true
  | _ => false

def LocalBlock.groupedCorrelated : LocalBlock → Bool
  | .multi _ => true
  | b => b.groupedFixed

/-- Scope for the fixed and multiway geometries. A retained tangent needs
only the present tangent guard. The next cone state's guard supplies the
additional common line when one is required. -/
def MixedState.correlatedSupported (s : MixedState) : Bool :=
  if s.blocks.all (fun b => b.block.fixed) then s.fixedSupported
  else
    decide (2 ≤ s.degree ∧ 2 ≤ s.height) && blocksValid s.blocks &&
      s.blocks.all fun x =>
        let u := x.block.shape
        let d := if s.dual then u.height else u.degree
        let c := if s.dual then u.degree else u.height
        let forwardRoom := match x.block with
          | .multi m => decide (3*m-3 ≤ s.height)
          | _ => true
        (x.block.fixed || x.block.multiway) && decide (d+1 ≤ s.degree) &&
          match s.tag with
          | .tangent => decide (c ≤ s.height)
          | .cone => decide (c ≤ s.height+1 ∧ d+2 ≤ s.degree)
          | .enhanced => !s.dual && decide (c ≤ s.height) && forwardRoom &&
              (decide (d+2 ≤ s.degree) ||
                decide (x.block = .five ∧ s.degree = 4 ∧ 6 ≤ s.height))

theorem MixedState.correlatedSupported_eq_fixed {s : MixedState}
    (h : s.blocks.all (fun b => b.block.fixed) = true) :
    s.correlatedSupported = s.fixedSupported := by
  simp [MixedState.correlatedSupported,h]

end
end BDD.GeneralDegree
