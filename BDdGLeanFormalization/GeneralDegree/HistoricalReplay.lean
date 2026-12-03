module

public import BDdGLeanFormalization.GeneralDegree.Replay
public import Lean.Data.Json.FromToJson

/-! # Import of the historical specialization schema

Decoded records are checked again by `RootRecord.check`. The translator checks
the archive's repeated state fields against the calculated state. It only
accepts the right-system alternatives implemented in the typed checker.
-/

open Lean

namespace BDD.GeneralDegree.Historical

@[expose] public section

structure RawRoot where
  k : ℕ
  d : ℕ
  r : ℕ
  q : ℕ
  h : ℕ
  a : ℕ
  b : ℕ
  el : ℤ
  er : ℤ
  blocks : Array Json
  left : List (Array Json)
  right : List (Array Json)
  deriving FromJson

def RawRoot.key (z : RawRoot) : RootKey := ⟨z.k,z.d,z.r⟩

def ensure (b : Bool) (err : String) : Except String Unit :=
  if b then .ok () else .error err

def decodeBlock (xs : Array Json) : Except String LocalBlock := do
  ensure (xs.size == 4) "block descriptor arity"
  let s ← xs[0]!.getNat?
  let loss ← xs[1]!.getNat?
  let q ← xs[2]!.getNat?
  let h ← xs[3]!.getNat?
  let b : LocalBlock ←
    match (s,loss,q,h) with
    | (3,1,4,4) => pure .unit
    | (3,5,3,4) => pure .five
    | (4,2,3,6) => pure .two
    | (2,4,2,2) => pure .four
    | _ =>
      if 3 ≤ s ∧ loss = 2*s*(s-1) then
        if q = 2 ∧ h = 2*s-2 then pure (.multi s)
        else if h = 2 ∧ q = 2*s-2 then pure (.reverseMulti s)
        else throw "unsupported local block"
      else throw "unsupported local block"
  return b

def decodeBlocks (xs : Array Json) : Except String (List BlockMultiplicity) :=
  xs.toList.mapM fun value => do
    let pair ← value.getArr?
    ensure (pair.size == 2) "block multiplicity arity"
    return ⟨← decodeBlock (← pair[0]!.getArr?), ← pair[1]!.getNat?⟩

def groupsMatch (xs ys : List BlockMultiplicity) : Bool :=
  blocksValid xs && blocksValid ys && xs.length == ys.length && xs.all (ys.contains ·)

def checkStateFields (s : MixedState) (xs : Array Json) (offset : ℕ) :
    Except String Unit := do
  ensure ((← xs[offset]!.getNat?) == s.degree &&
    (← xs[offset+1]!.getNat?) == s.height &&
    (← xs[offset+2]!.getNat?) == s.tangents &&
    (← xs[offset+3]!.getNat?) == s.cones) "repeated state mismatch"

def checkBlockFields (s : MixedState) (j : Json) : Except String Unit := do
  let bs ← decodeBlocks (← j.getArr?)
  ensure (groupsMatch bs s.blocks) "repeated blocks mismatch"

def decodeGroupTag (s : String) : Except String GroupTag :=
  match s with
  | "A" => pure .cone
  | "E" => pure .enhanced
  | "T" => pure .tangent
  | _ => throw "unknown group tag"

/-- Search for a packing witness. The checker tests all bounds of the returned allocation. -/
def allocateSquare : List BlockMultiplicity → ℕ → ℕ → Option (List ℕ)
  | [], _, _ => some []
  | b :: bs, left, right =>
    let slots := b.block.squareSlots
    let lo := b.count-right/slots
    let hi := min b.count (left/slots)
    (List.range (hi+1-lo)).findSome? fun i =>
      let n := lo+i
      (allocateSquare bs (left-n*slots) (right-(b.count-n)*slots)).map (n :: ·)

def decodeTerminal (s : MixedState) (tag : String) (xs : Array Json) :
    Except String Terminal := do
  let arity := if tag == "paired" then 8 else if tag == "grouped_square" then 7 else 5
  ensure (xs.size == arity) "terminal arity"
  checkStateFields s xs 1
  match tag with
  | "cone" => pure .cone
  | "square" => pure .square
  | "funnel4" => pure .funnel4
  | "paired" => return .paired (← xs[5]!.getNat?) (← xs[6]!.getNat?) (← xs[7]!.getNat?)
  | "grouped_square" =>
    checkBlockFields s xs[5]!
    let n ← xs[6]!.getNat?
    ensure (n == s.degree+2-2*s.tangents && decide (11 ≤ n)) "grouped square dimension"
    let some allocation := allocateSquare s.blocks (n-8) (n-5)
      | throw "grouped square allocation"
    return .groupedSquare allocation
  | _ => throw "unsupported terminal"

def decodeStep (s : MixedState) (tag : String) (xs : Array Json) :
    Except String InternalStep := do
  match tag with
  | "split" =>
    ensure (xs.size == 7 && s.blocks.isEmpty && s.offset == 0) "ordinary split header"
    checkStateFields s xs 1
    return ⟨← xs[5]!.getNat?, ← xs[6]!.getNat?, 0⟩
  | "offset_split" =>
    ensure (xs.size == 9 && s.blocks.isEmpty) "offset split header"
    checkStateFields s xs 1
    ensure ((← xs[5]!.getInt?) == s.offset) "repeated offset mismatch"
    return ⟨← xs[6]!.getNat?, ← xs[7]!.getNat?, ← xs[8]!.getInt?⟩
  | "dualA" | "dualT" =>
    ensure (xs.size == 9 && s.dual) "dual split header"
    ensure (s.tag == (if tag == "dualA" then .cone else .tangent)) "dual tag mismatch"
    checkStateFields s xs 1
    checkBlockFields s xs[5]!
    ensure ((← xs[6]!.getInt?) == s.offset) "repeated offset mismatch"
    return ⟨← xs[7]!.getNat?, ← xs[8]!.getNat?, 0⟩
  | "gadget" =>
    ensure (xs.size == 12) "gadget header"
    ensure ((← decodeGroupTag (← xs[1]!.getStr?)) == (if s.blocks.isEmpty then .enhanced else s.tag)) "gadget tag mismatch"
    checkStateFields s xs 2
    checkBlockFields s xs[6]!
    ensure ((← xs[7]!.getInt?) == s.offset) "repeated offset mismatch"
    let some ps := s.projections | throw "gadget support"
    let l := (ps.map fun (b,x) => b.count*x.left).sum
    ensure ((← xs[10]!.getNat?) == l) "gadget left contribution mismatch"
    let sizes := ps.map fun (b,x) => (x.right,b.count)
    let recorded ← (← xs[11]!.getArr?).toList.mapM fun value => do
      let v ← value.getArr?
      ensure (v.size == 2) "gadget projected size arity"
      return (← v[0]!.getNat?, ← v[1]!.getNat?)
    let order := fun (a b : ℕ × ℕ) => decide (a ≤ b)
    ensure (recorded.mergeSort order == sizes.mergeSort order) "gadget right contribution mismatch"
    return ⟨← xs[8]!.getNat?, ← xs[9]!.getNat?, 0⟩
  | _ => throw "unsupported split"

def decodePath (s : MixedState) : List (Array Json) → Except String MixedPath
  | [] => throw "truncated path"
  | row :: rows => do
    let some head := row[0]? | throw "empty path node"
    let tag ← head.getStr?
    if ["split", "offset_split", "dualT", "dualA", "gadget"].contains tag then
      let step ← decodeStep s tag row
      let some (child,_) := step.check s | throw s!"{tag} arithmetic or unsupported right criterion"
      return .split s step (← decodePath child rows)
    else
      ensure rows.isEmpty "records after terminal"
      let t ← decodeTerminal s tag row
      ensure (t.check s) s!"{tag} arithmetic or unsupported right criterion"
      return .terminal s t

/-- Check the source schema and construct a typed candidate. -/
def decodeRootData (raw : RawRoot) : Except String RootRecord := do
  let normal := raw.q == raw.k && raw.h == raw.d
  ensure (normal || (raw.q == raw.d && raw.h == raw.k)) "root orientation"
  let step : RootStep := ⟨!normal,raw.a,raw.b,← decodeBlocks raw.blocks,raw.el,raw.er⟩
  let some (left,right) := step.check raw.key | throw "root arithmetic"
  let left ← decodePath left raw.left
  let right ← decodePath right raw.right
  return ⟨raw.key,step,left,right⟩

/-- Translate a historical record and check it against its claimed root key. -/
def decodeRoot (raw : RawRoot) : Except String RootRecord :=
  match decodeRootData raw with
  | .error reason => .error reason
  | .ok result =>
    if result.check raw.key [] then .ok result else .error "typed replay rejected"

/-- Successful decoding provides the arithmetic certificate for this exact root key. -/
theorem decodeRoot_check {raw : RawRoot} {result : RootRecord}
    (h : decodeRoot raw = .ok result) : result.check raw.key [] = true := by
  unfold decodeRoot at h
  cases he : decodeRootData raw with
  | error reason => simp [he] at h
  | ok record =>
    simp only [he] at h
    split at h
    · cases h
      assumption
    · cases h

/-- The mathematical meaning of an imported record, given proofs of the local rules.
Historical paths carry no opaque rank-input leaves. -/
theorem replay_of_decodeRoot {raw : RawRoot} {result : RootRecord}
    {mixed : MixedState → Prop} {root : RootKey → Prop}
    {right : MixedState → InternalStep → RightSystem → Prop}
    (rules : RuleSoundness mixed root right) (h : decodeRoot raw = .ok result) :
    root raw.key :=
  RootRecord.sound rules (fun _ hx => (List.not_mem_nil hx).elim) (decodeRoot_check h)

end

end BDD.GeneralDegree.Historical
