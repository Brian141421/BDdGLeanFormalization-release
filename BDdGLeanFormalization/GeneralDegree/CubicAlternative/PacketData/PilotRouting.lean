module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.PacketData.PlanData
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.PacketData.RootData
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.PairedCore
public import BDdGLeanFormalization.GeneralDegree.Multiway.Core
import Mathlib.Tactic
import all BDdGLeanFormalization.GeneralDegree.Replay
import all Mathlib.Data.List.Sort

/-! Scalar checks on the literal pilot routing. A plan reference checked here
certifies its position and kind. The check also matches the complete right descriptor and its signed budget.
Semantic checking requires the cubic rank rules. -/

namespace BDD.GeneralDegree.CubicAlternative.PacketData

@[expose] public section

def checkReferences (planCount seedCount : ℕ) (nodes : List PlanLiteral) (index : ℕ := 0) : Bool :=
  match nodes with
  | [] => true
  | p :: rest =>
    p.child.all (fun i => decide (i < index ∧ i < planCount)) &&
      p.seed.all (fun i => decide (i < seedCount)) &&
      checkReferences planCount seedCount rest (index+1)

def CubicSpecLiteral.nominal (s : CubicSpecLiteral) : ℕ :=
  s.a*(3*s.n-8)+s.c*(s.n-2)+4*s.b+(s.groups.map fun g => g.count*g.rank).sum

/-- Compute the ordered cubic descriptor from the actual block labels and orientation. -/
def internalCubicSpec (s : MixedState) (step : InternalStep) : Option CubicSpecLiteral := do
  if s.degree != 4 && s.height != 3 then none else
  let gs ← s.blocks.mapM fun b => do
    match b.block with
    | .four | .multi _ | .reverseMulti _ =>
      let t := b.block.shape
      let shape := [t.planes,t.loss,t.degree,t.height]
      let d := if s.dual then t.height else t.degree
      let c := if s.dual then t.degree else t.height
      let extra := if s.tag = .enhanced then t.loss else 0
      if s.tag = .tangent then
        some ⟨.tangentGroup,t.planes*tangentSize (s.degree-1) s.height-t.loss,
          b.count,2*t.planes+1,shape⟩
      else if s.degree = 4 then
        if d = 2 then some ⟨.radials,t.planes*(s.height+1)+extra,b.count,t.planes,shape⟩ else none
      else if c = 2 then
        some ⟨.localCube,4*t.planes+extra,b.count,2*t.planes+2,shape⟩
      else none
    | _ => none
  let a := s.tangents-step.insideTangents
  let x := s.cones-step.insideCones
  let y := step.insideTangents
  let n := s.degree+s.height-1
  return if s.degree = 4 then ⟨n,a,x,y,gs⟩ else ⟨n,a,y,x,gs⟩

def pairedCubicSpec (s : MixedState) (m c : ℕ) : Option CubicSpecLiteral :=
  let n := s.degree+s.height-1
  if s.degree = 4 then
    some ⟨n,s.tangents,c,0,if m = 0 then [] else [⟨.absorb,2*s.height+1,m,1,[]⟩]⟩
  else if s.height = 3 then
    some ⟨n,s.tangents,0,c,if m = 0 then [] else [⟨.small,7,m,0,[]⟩]⟩
  else none

def matchesCubicSpec (plan : ℕ) (spec : Option CubicSpecLiteral)
    (right : RightSystem) : Bool :=
  spec.any fun z => (allPlans[plan]?).any fun p =>
    decide (p.spec = z ∧ replayCapacity 3 (z.n-3) = right.ambient ∧
      z.nominal ≤ right.ambient ∧
      (z.nominal : ℤ)+right.radial = (right.ambient : ℤ)+right.offset)

def routePath (links : List PlanLink) (path : MixedPath) (index : ℕ := 0) : Bool :=
  let here := links.filter (fun l => l.index == index)
  match path with
  | .rankInput _ => false
  | .split s step next =>
    let accepted := match here with
      | [] => (step.check s).any (fun (child,_) => decide (child = next.state))
      | [l] => !l.paired && (step.checkCore s).any (fun (child,right) =>
        decide (child = next.state) && matchesCubicSpec l.plan (internalCubicSpec s step) right)
      | _ => false
    accepted && routePath links next (index+1)
  | .terminal s t =>
    (links.all (fun l => decide (l.index ≤ index))) &&
    match here,t with
    | [],_ => t.check s
    | [l],.paired beta m c => l.paired && Terminal.pairedCore s beta m c &&
      matchesCubicSpec l.plan (pairedCubicSpec s m c) (Terminal.pairedRight s beta m c)
    | _,_ => false

def checkPilotRouting (r : RootLiteral) : Bool :=
  r.quarticNodes.isEmpty &&
  r.links.all (fun l => decide (l.plan < allPlans.size)) &&
  decide (r.target = min (replayCapacity r.key.degree r.key.height) r.key.nominal) &&
  (r.step.check r.key).any (fun (left,right) =>
    decide (left = r.leftPath.state ∧ right = r.rightPath.state)) &&
  routePath (r.links.filter PlanLink.leftSide) r.leftPath &&
  routePath (r.links.filter (fun l => !l.leftSide)) r.rightPath

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem pilotPlanReferences : checkReferences 190 54 allPlans.toList = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem pilotRoutingChecked : allRoots.toList.all checkPilotRouting = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem pilotLinksCount : (allRoots.toList.map (fun r => r.links.length)).sum = 153 := by
  decide +kernel

end
end BDD.GeneralDegree.CubicAlternative.PacketData
