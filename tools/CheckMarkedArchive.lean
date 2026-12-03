import BDdGLeanFormalization.GeneralDegree.CubicAlternative.QuarticMarkedPilot
import BDdGLeanFormalization.GeneralDegree.HistoricalReplay

open Lean BDD.GeneralDegree BDD.GeneralDegree.Historical
open BDD.GeneralDegree.CubicAlternative BDD.GeneralDegree.CubicAlternative.PacketData

private structure WireGroup where
  mode : String
  rank : Nat
  count : Nat
  reserve : Nat
  shape : List Nat
  deriving FromJson

private structure WirePlan where
  n : Nat
  a : Nat
  c : Nat
  b : Nat
  groups : List WireGroup
  rule : String
  base : String
  H : Nat
  t : Nat
  used : Nat
  x : Nat
  allocation : List Nat
  extension : List (List Nat)
  child : Option Nat
  seed : Option Nat := none
  removed : Option Nat := none
  group : Option Nat := none
  quotient : Option Nat := none
  leftRank : Option Nat := none
  rightRank : Option Nat := none
  deriving FromJson

private structure WireLink where
  side : Bool
  index : Nat
  paired : Bool
  plan : Nat
  deriving FromJson

private structure WireRoute where
  root : RawRoot
  plans : Array WirePlan
  links : List WireLink
  deriving FromJson

private def group (g : WireGroup) : Except String CubicGroupLiteral := do
  let mode ← match g.mode with
    | "tangent_group" => pure CubicMode.tangentGroup
    | "radials" => pure CubicMode.radials
    | "absorb" => pure CubicMode.absorb
    | "local" => pure CubicMode.localCube
    | "small" => pure CubicMode.small
    | _ => throw s!"unsupported marked mode {g.mode}"
  return ⟨mode,g.rank,g.count,g.reserve,g.shape⟩

private def plan (p : WirePlan) : Except String PlanLiteral := do
  let rule ← match p.rule with
    | "prefix" => pure PlanRule.prefix
    | "frozen_prefix" => pure PlanRule.frozenPrefix
    | "peel" => pure PlanRule.peel
    | "seed" => pure PlanRule.seed
    | "common_line" => pure PlanRule.commonLine
    | "virtual" => pure PlanRule.virtual
    | "orbit_extension" => pure PlanRule.orbitExtension
    | _ => throw s!"unsupported plan rule {p.rule}"
  let base ← match p.base with
    | "absorb" => pure PrefixBase.absorb
    | "mixed" => pure PrefixBase.mixed
    | "empty" => pure PrefixBase.empty
    | "seed" => pure PrefixBase.seed
    | "absent" | "" => pure PrefixBase.absent
    | _ => throw s!"unsupported prefix base {p.base}"
  let gs ← p.groups.mapM group
  return {
    sourceId := 0, spec := ⟨p.n,p.a,p.c,p.b,gs⟩, rule := rule, base := base
    H := p.H, t := p.t, used := p.used, x := p.x, allocation := p.allocation, extension := p.extension, child := p.child,
    seed := p.seed, removed := p.removed.getD 0, group := p.group,
    quotient := p.quotient.getD 0, leftRank := p.leftRank.getD 0, rightRank := p.rightRank.getD 0 }

private def path (s : MixedState) : List (Array Json) → Except String MixedPath
  | [] => throw "truncated path"
  | row :: rest => do
    let some head := row[0]? | throw "empty node"
    let tag ← head.getStr?
    if ["split","offset_split","dualA","dualT","gadget"].contains tag then
      let step ← decodeStep s tag row
      let some (child,_) := step.checkCore s | throw s!"{tag} scalar core"
      return .split s step (← path child rest)
    else
      ensure rest.isEmpty "trailing nodes"
      return .terminal s (← decodeTerminal s tag row)

private def route (z : WireRoute) : Except String (Array PlanLiteral × RootLiteral) := do
  let raw := z.root
  let normal := raw.q == raw.k && raw.h == raw.d
  ensure (normal || (raw.q == raw.d && raw.h == raw.k)) "root orientation"
  let step : RootStep := ⟨!normal,raw.a,raw.b,← decodeBlocks raw.blocks,raw.el,raw.er⟩
  let some (ls,rs) := step.check raw.key | throw "root step"
  let left ← path ls raw.left
  let right ← path rs raw.right
  let links := z.links.map fun l => (⟨l.side,l.index,l.paired,l.plan⟩ : PlanLink)
  return (← z.plans.mapM plan, ⟨raw.key,step,left,right,0,links,[]⟩)

private structure NormalNode where
  q : Nat
  h : Nat
  a : Nat
  b : Nat
  blocks : Array Json
  tag : String
  dual : Bool
  offset : Int
  step : Option (Nat × Nat × Int)
  terminal : Option (Array Json)
  deriving FromJson

private structure NormalRoute where
  key : Nat × Nat × Nat
  swap : Bool
  inside : Nat
  outside : Nat
  el : Int
  er : Int
  blocks : Array Json
  left : List NormalNode
  right : List NormalNode
  plans : Array WirePlan
  links : List WireLink
  deriving FromJson

private def normalPath : List NormalNode → Nat → Except String MixedPath
  | [], i => throw s!"missing terminal at {i}"
  | n :: rest, i => do
    let bs ← decodeBlocks n.blocks
    let tag ← match n.tag with
      | "T" => pure GroupTag.tangent
      | "A" => pure GroupTag.cone
      | "E" => pure GroupTag.enhanced
      | x => throw s!"group tag at {i}: {x}"
    let s : MixedState := ⟨n.q,n.h,n.a,n.b,bs,tag,n.dual,n.offset⟩
    match n.step,n.terminal with
    | some (a,b,o), none => return .split s ⟨a,b,o⟩ (← normalPath rest (i+1))
    | none, some t =>
      ensure rest.isEmpty s!"trailing nodes at {i}"
      let head ← (t[0]?.getD Json.null).getStr?
      let term ← match head with
        | "grouped_square" => pure (Terminal.groupedSquare (← fromJson? (t[1]?.getD Json.null)))
        | "paired" => pure (.paired (← (t[1]?.getD Json.null).getNat?)
            (← (t[2]?.getD Json.null).getNat?) (← (t[3]?.getD Json.null).getNat?))
        | "cone" => pure .cone
        | "square" => pure .square
        | "funnel4" => pure .funnel4
        | x => throw s!"unknown terminal at {i}: {x}"
      return .terminal s term
    | _,_ => throw s!"ambiguous path node at {i}"

private def diagnostics (plans : Array PlanLiteral) (links : List PlanLink) :
    MixedPath → Nat → List (Nat × String)
  | .rankInput _, i => [(i,"rank input")]
  | .terminal s t, i =>
    if !(links.all fun l => l.index ≤ i) then [(i,"unconsumed annotation")]
    else
      match links.filter (fun l => l.index == i) with
      | [] =>
        if !(MixedPath.terminal s t).correlatedFullRectClosed then [(i,"terminal scope")]
        else if !t.check s then [(i,"terminal scalar or rectangular check")] else []
      | [l] =>
        let eligible j := OrdinaryArchive.ordinaryChainCheck plans finishingSeedIds (j+1) j
        if OrdinaryArchive.ordinaryPairedOverrideCheck plans eligible s t l ||
            OrdinaryArchive.annotatedPairedCheck plans eligible s t l then []
        else match t with
          | .paired beta m c =>
            if !Terminal.pairedCore s beta m c then [(i,"paired signed core")]
            else if !(plans[l.plan]?).any (fun p => pairedCubicSpec s m c == some p.spec) then
              [(i,"paired cubic descriptor")]
            else [(i,"paired terminal override")]
          | _ => [(i,"annotation on a non-paired terminal")]
      | _ => [(i,"duplicate annotation")]
  | .split s step next, i =>
    (if !s.correlatedSupported then [(i,"correlated state scope")]
    else
      match links.filter (fun l => l.index == i) with
      | [] =>
        match step.check s with
        | none => [(i,if (step.checkCore s).isSome then "rectangular check" else "signed split core")]
        | some (child,_) => if child == next.state then [] else [(i,"child state")]
      | [l] =>
        match step.checkCore s with
        | none => [(i,"signed split core")]
        | some (child,right) =>
          if child != next.state then [(i,"child state")]
          else
            let eligible := finiteOrdinaryEligible plans
            if (s.blocks.isEmpty && OrdinaryArchive.ordinaryOverrideCheck plans eligible s step right l) ||
                finiteMarkedOverride plans s step right l then []
            else if s.blocks.isEmpty then
              if !eligible l.plan then [(i,"ordinary predecessor chain")]
              else if !(plans[l.plan]?).any (fun p => internalCubicSpec s step == some p.spec) then
                [(i,"ordinary cubic descriptor")]
              else [(i,"ordinary cubic budget")]
            else [(i,"marked cubic override")]
      | _ => [(i,"duplicate annotation")]) ++ diagnostics plans links next (i+1)

private def normalRoute (z : NormalRoute) : Except String (Array PlanLiteral × RootLiteral) := do
  let bs ← decodeBlocks z.blocks
  let l ← normalPath z.left 0 |>.mapError ("left: " ++ ·)
  let r ← normalPath z.right 0 |>.mapError ("right: " ++ ·)
  let ps ← z.plans.mapM plan
  let k := z.key.1
  let d := z.key.2.1
  let ord := z.key.2.2
  let key : RootKey := ⟨k,d,ord⟩
  let step : RootStep := ⟨z.swap,z.inside,z.outside,bs,z.el,z.er⟩
  let links := z.links.map fun l => (⟨l.side,l.index,l.paired,l.plan⟩ : PlanLink)
  return (ps, ⟨key,step,l,r,0,links,[]⟩)

private def checkNormal (z : NormalRoute) : Except String Json := do
  let (ps, root) ← normalRoute z
  let l := root.leftPath
  let r := root.rightPath
  let links := root.links
  let step := root.step
  let key := root.key
  let accepted := (FiniteRoute.ordinary root).check ps
  let rootOK := (step.check key).any (fun (a,b) => a == l.state && b == r.state)
  return Json.mkObj [
    ("accepted",toJson accepted), ("root_ok",toJson rootOK),
    ("left",toJson (diagnostics ps (links.filter PlanLink.leftSide) l 0)),
    ("right",toJson (diagnostics ps (links.filter (fun x => !x.leftSide)) r 0))]

private def runDiagnostics : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let checked := do
      let raw ← fromJson? (← Json.parse line)
      checkNormal raw
    match checked with
    | .error msg => IO.println (Json.mkObj [("accepted",toJson false),("parse_error",toJson msg)]).compress
    | .ok row => IO.println row.compress

private def releaseRoute (json : Json) : Except String (Array PlanLiteral × FiniteRoute) := do
  if (json.getObjVal? "root").isOk then
    let (plans, record) ← route (← fromJson? json)
    return (plans, .ordinary record)
  if (json.getObjVal? "key").isOk then
    let (plans, record) ← normalRoute (← fromJson? json)
    return (plans, .ordinary record)
  let raw : RawRoot ← fromJson? json
  return (#[], .strict (← decodeRoot raw))

private def keyJson (key : RootKey) : Json :=
  Json.arr #[toJson key.degree,toJson key.height,toJson key.order]

/-- Stream the same per-route predicates and the same exact coverage check
as `checkFinalReplay`, keeping only the keys from successful checks. -/
private def verifyRelease (statusOnly : Bool) : IO Unit := do
  let input ← IO.getStdin
  let mut keys := #[]
  let mut lineNo := 0
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    lineNo := lineNo + 1
    match Json.parse line >>= releaseRoute with
    | .error msg =>
      if statusOnly then IO.println (Json.mkObj [("error", toJson msg)]).compress
      else throw (IO.userError s!"Archive record {lineNo}: {msg}")
    | .ok (plans, route) =>
      let accepted := route.check plans
      if statusOnly then
        IO.println (Json.mkObj [("key", keyJson route.key), ("accepted", toJson accepted)]).compress
      else if accepted then
        keys := keys.push route.key
        if lineNo % 5000 == 0 then IO.eprintln s!"Accepted {lineNo} archive routes."
      else
        throw (IO.userError s!"Archive record {lineNo}: rejected key {(keyJson route.key).compress}")
  unless statusOnly do
    unless checkFinalReplayCoverage keys.toList do
      throw (IO.userError s!"{lineNo} routes passed, but the archive does not cover every required key")
    IO.println s!"Accepted {lineNo} routes. All {fastOrdinaryFiniteKeys.length} required keys are covered."

def main (args : List String) : IO Unit := do
  if args == ["--diagnostics"] then return ← runDiagnostics
  if args == ["--verify-release"] then return ← verifyRelease false
  if args == ["--release-status"] then return ← verifyRelease true
  if args == ["--proved-keys"] then
    return ← IO.println (Json.arr (finalArchiveProvedKeys.toArray.map keyJson)).compress
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let checked := do
      let raw : WireRoute ← fromJson? (← Json.parse line)
      let (plans,z) ← route raw
      return Json.arr #[toJson z.key.degree,toJson z.key.height,toJson z.key.order,
        toJson ((FiniteRoute.ordinary z).check plans)]
    match checked with
    | .error msg => throw (IO.userError msg)
    | .ok row => IO.println row.compress
