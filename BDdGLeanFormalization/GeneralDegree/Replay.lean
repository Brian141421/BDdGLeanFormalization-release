module

public import BDdGLeanFormalization.GeneralDegree.Budgets
import Mathlib.Tactic

/-! # Typed specialization records and replay soundness -/

namespace BDD.GeneralDegree

@[expose] public section

inductive LocalBlock where
  | unit | five | two | four | multi (planes : ℕ) | reverseMulti (planes : ℕ)
  deriving DecidableEq, Repr

structure LocalShape where
  planes : ℕ
  loss : ℕ
  degree : ℕ
  height : ℕ
  deriving Repr

def LocalBlock.shape : LocalBlock → LocalShape
  | .unit => ⟨3,1,4,4⟩
  | .five => ⟨3,5,3,4⟩
  | .two => ⟨4,2,3,6⟩
  | .four => ⟨2,4,2,2⟩
  | .multi s => ⟨s,2*s*(s-1),2,2*s-2⟩
  | .reverseMulti s => ⟨s,2*s*(s-1),2*s-2,2⟩

def LocalBlock.small : LocalBlock → Bool
  | .unit | .five | .two => true
  | _ => false

/-- The two-plane multiway block has a single canonical encoding, `.four`. -/
def LocalBlock.valid : LocalBlock → Bool
  | .multi s | .reverseMulti s => decide (3 ≤ s)
  | _ => true

structure BlockMultiplicity where
  block : LocalBlock
  count : ℕ
  deriving DecidableEq, Repr

def blocksValid (blocks : List BlockMultiplicity) : Bool :=
  decide ((blocks.map BlockMultiplicity.block).Nodup) &&
    blocks.all (fun x => x.block.valid && decide (0 < x.count))

inductive GroupTag where
  | tangent | cone | enhanced
  deriving DecidableEq, Repr

structure MixedState where
  degree : ℕ
  height : ℕ
  tangents : ℕ
  cones : ℕ
  blocks : List BlockMultiplicity
  tag : GroupTag
  dual : Bool
  offset : ℤ
  deriving DecidableEq, Repr

structure RootKey where
  degree : ℕ
  height : ℕ
  order : ℕ
  deriving DecidableEq, Repr

def RootKey.ambient (k : RootKey) : ℕ := capacity k.degree k.height
def RootKey.nominal (k : RootKey) : ℕ := k.order * tangentSize k.degree k.height

def RootKey.critical (k : RootKey) : Prop :=
  k.order = floorOrder k.degree k.height ∨ k.order = ceilOrder k.degree k.height

instance (k : RootKey) : Decidable k.critical :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- The multiplicative binomial formula is also used during kernel replay. -/
def replayCapacity (q h : ℕ) : ℕ := Nat.fast_choose (q+h) (min q h)

theorem replayCapacity_eq (q h : ℕ) : replayCapacity q h = capacity q h := by
  rw [replayCapacity, ← Nat.choose_eq_fast_choose, capacity]
  by_cases hle : q ≤ h
  · rw [min_eq_left hle]
  · rw [min_eq_right (le_of_not_ge hle), Nat.choose_symm_add]

/-- The exceptional quartic order has its own exact-rank theorem. -/
def RootKey.wellFormed (k : RootKey) : Bool :=
  let n := replayCapacity k.degree k.height
  let t := tangentSize k.degree k.height
  decide (4 ≤ k.degree ∧ k.degree ≤ k.height ∧
    (k.order = n/t ∨ k.order = (n+t-1)/t) ∧
    ¬ (k.degree = 4 ∧ k.height = 4 ∧ k.order = 4))

theorem RootKey.wellFormed_iff (k : RootKey) :
    k.wellFormed = true ↔ 4 ≤ k.degree ∧ k.degree ≤ k.height ∧ k.critical ∧
      ¬ (k.degree = 4 ∧ k.height = 4 ∧ k.order = 4) := by
  simp only [RootKey.wellFormed, replayCapacity_eq, RootKey.critical, floorOrder, ceilOrder, decide_eq_true_eq]

structure Projection where
  nominal : ℕ
  left : ℕ
  right : ℕ
  continues : Bool
  deriving Repr

/-- Validate the oriented local support and compute the projected dimensions. -/
def localProjection (q h : ℕ) (tag : GroupTag) (dual : Bool) (bl : LocalBlock) :
    Option Projection := do
  let u := bl.shape
  let d := if dual then u.height else u.degree
  let c := if dual then u.degree else u.height
  if !(bl.valid && decide (d+c ≤ q+h ∧ d+1 ≤ q)) then none else
  match tag with
  | .tangent =>
    let full := u.planes * tangentSize q h
    let right := u.planes * tangentSize (q-1) h
    if c ≤ h ∧ u.loss ≤ right then
      some ⟨full-u.loss,u.planes*h,right-u.loss,true⟩
    else none
  | .cone =>
    if decide (c ≤ h+1) && (decide (d+2 ≤ q) || (!dual && bl.small)) then
      let full := u.planes*(h+1)
      some ⟨full,0,full,false⟩
    else none
  | .enhanced =>
    if c ≤ h ∧ (d = 2 ∧ 3 ≤ u.planes → 3*u.planes-3 ≤ h) then
      let full := u.planes*(h+1)+u.loss
      if d+2 ≤ q then some ⟨full,0,full,false⟩
      else if bl.small then some ⟨full,u.planes*h,u.planes+u.loss,true⟩
      else none
    else none

/-- Every accepted group descriptor conserves its nominal dimensions at the split. -/
theorem localProjection_budget {q h : ℕ} {tag : GroupTag} {dual : Bool} {bl : LocalBlock}
    {x : Projection} (hq : 1 ≤ q) (hx : localProjection q h tag dual bl = some x) :
    x.nominal = x.left+x.right := by
  have ht : tangentSize q h = h+tangentSize (q-1) h := by
    unfold tangentSize
    calc
      q*h+1 = (q-1+1)*h+1 := by rw [Nat.sub_add_cancel hq]
      _ = h+((q-1)*h+1) := by ring
  cases tag <;> cases dual <;> simp only [localProjection, Bool.false_eq_true, ite_false, ite_true] at hx
  all_goals
    repeat' split at hx <;> try contradiction
    injection hx with he
    subst x
  all_goals try simp
  all_goals try (rw [ht, Nat.mul_add]; omega)
  all_goals
    injection hx with he
    subst x
    dsimp only
    ring

/-- A right system is supplied as a list of (multiplicity, dimension) pairs. -/
structure RightSystem where
  ambient : ℕ
  pieces : List (ℕ × ℕ)
  radial : ℕ
  offset : ℤ
  deriving DecidableEq, Repr

def RightSystem.nominal (s : RightSystem) : ℕ :=
  (s.pieces.map (fun (count, size) => count*size)).sum+s.radial

def prefixMargins (ambient largest total : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (count, size) :: rest =>
    let next := total+count*size
    decide (next+largest*(size-1) < ambient) && prefixMargins ambient largest next rest

/-- Conservative rectangular prefix conditions. Radial lines are budgeted separately. -/
def RightSystem.rect (s : RightSystem) : Bool :=
  let pieces := (s.pieces.filter (fun x => x.1 != 0)).insertionSort (fun x y => y.2 ≤ x.2)
  s.pieces.all (fun x => decide (0 < x.2)) &&
    decide ((s.nominal : ℤ) = (s.ambient : ℤ)+s.offset) &&
    prefixMargins s.ambient ((pieces.head?.map Prod.snd).getD 0) 0 pieces

theorem RightSystem.rect_budget {s : RightSystem} (hs : s.rect = true) :
    (s.nominal : ℤ) = (s.ambient : ℤ)+s.offset := by
  simp only [RightSystem.rect, Bool.and_eq_true, decide_eq_true_eq] at hs
  exact hs.1.2

structure InternalStep where
  insideTangents : ℕ
  insideCones : ℕ
  leftOffset : ℤ
  deriving Repr

def MixedState.projections (s : MixedState) : Option (List (BlockMultiplicity × Projection)) :=
  s.blocks.mapM (fun x => (localProjection s.degree s.height s.tag s.dual x.block).map (x, ·))

def MixedState.validBudget (s : MixedState) (ps : List (BlockMultiplicity × Projection)) : Bool :=
  let groups := (ps.map fun (b,x) => b.count*x.nominal).sum
  blocksValid s.blocks && decide (2 ≤ s.degree ∧ 2 ≤ s.height ∧
    (s.tangents*tangentSize s.degree s.height+s.cones*(s.height+1)+groups : ℕ) =
      (replayCapacity s.degree s.height : ℤ)+s.offset)

def InternalStep.check (s : MixedState) (step : InternalStep) :
    Option (MixedState × RightSystem) := do
  let q := s.degree
  let h := s.height
  let α := step.insideTangents
  let β := step.insideCones
  let er := s.offset-step.leftOffset
  let ps ← s.projections
  if !(s.validBudget ps && decide (3 ≤ h ∧ α ≤ s.tangents ∧ β ≤ s.cones ∧
      Compatible s.offset step.leftOffset er)) then none else
  let leftGroups := (ps.filter (fun x => x.2.continues)).map Prod.fst
  let leftGroupBudget := (ps.map fun (b,x) => b.count*x.left).sum
  let child : MixedState :=
    ⟨q,h-1,α,s.tangents-α+β,leftGroups,.cone,s.dual,step.leftOffset⟩
  let left := HyperplaneBudgets.leftBudget q h s.tangents α β + leftGroupBudget
  let right : RightSystem :=
    ⟨replayCapacity (q-1) h,
      [(s.tangents-α,tangentSize (q-1) h),(α,q),(s.cones-β,h+1)] ++
        ps.map (fun (b,x) => (b.count,x.right)), β, er⟩
  let cs ← child.projections
  if decide ((left : ℤ) = (replayCapacity q (h-1) : ℤ)+step.leftOffset) &&
      child.validBudget cs && right.rect then some (child,right)
  else none

structure RootStep where
  swap : Bool
  inside : ℕ
  outside : ℕ
  blocks : List BlockMultiplicity
  leftOffset : ℤ
  rightOffset : ℤ
  deriving Repr

def RootStep.check (key : RootKey) (step : RootStep) :
    Option (MixedState × MixedState) := do
  let q := if step.swap then key.height else key.degree
  let h := if step.swap then key.degree else key.height
  let a := step.inside
  let b := step.outside
  let J := (step.blocks.map fun x => x.count*x.block.shape.planes).sum
  let C := (step.blocks.map fun x => x.count*x.block.shape.loss).sum
  let el := step.leftOffset
  let er := step.rightOffset
  let e : ℤ := (key.nominal : ℤ)-replayCapacity key.degree key.height
  if !(key.wellFormed && blocksValid step.blocks && decide (a+b = key.order ∧ J ≤ b) &&
      step.blocks.all (fun x => let u := x.block.shape
        decide (u.degree+1 ≤ q ∧ u.height+1 ≤ h ∧
          (u.degree = 2 ∧ 3 ≤ u.planes → 3*u.planes-2 ≤ h))) &&
      decide (Compatible e el er ∧
        (a : ℤ)*((q : ℤ)*((h : ℤ)-1)+1)+b*(h : ℤ)+C =
          (replayCapacity q (h-1) : ℤ)+el ∧
        (b : ℤ)*(((q : ℤ)-1)*h+1)+a*(q : ℤ)-C =
          (replayCapacity (q-1) h : ℤ)+er)) then none else
  let left : MixedState := ⟨q,h-1,a,b-J,step.blocks,.enhanced,false,el⟩
  let right : MixedState := ⟨h,q-1,b-J,a,step.blocks,.tangent,true,er⟩
  let ls ← left.projections
  let rs ← right.projections
  if left.validBudget ls && right.validBudget rs then some (left,right)
  else none

/-- A marked block uses its number of planes, or twice that for multiway blocks. -/
def LocalBlock.squareSlots (bl : LocalBlock) : ℕ :=
  match bl with
  | .multi s | .reverseMulti s => 2*s
  | _ => bl.shape.planes

def LocalBlock.groupedSquareSupported : LocalBlock → Bool
  | .four | .five | .two | .multi _ => true
  | .unit | .reverseMulti _ => false

/-- A two-layer packing certificate gives each block multiplicity in the first
layer. The rest are placed in the second layer. Each layer reserves two slots. -/
def checkSquarePacking (n : ℕ) (blocks : List BlockMultiplicity) (firstLayer : List ℕ) : Bool :=
  let counts := blocks.zip firstLayer
  let first := (counts.map fun (bl,x) => x*bl.block.squareSlots).sum
  let second := (counts.map fun (bl,x) => (bl.count-x)*bl.block.squareSlots).sum
  decide (11 ≤ n ∧ firstLayer.length = blocks.length ∧ first+8 ≤ n ∧ second+5 ≤ n) &&
    counts.all (fun (bl,x) => decide (x ≤ bl.count))

inductive Terminal where
  | cone | square | funnel4
  | groupedSquare (firstLayer : List ℕ)
  | paired (beta pairs ordinary : ℕ)
  deriving DecidableEq, Repr

def Terminal.check (s : MixedState) (terminal : Terminal) : Bool := Id.run do
  let some ps := s.projections | return false
  if !(s.validBudget ps && decide (s.offset = 0)) then return false
  let n := s.degree+2-2*s.tangents
  match terminal with
  | .cone => return s.blocks.isEmpty && decide (s.tangents = 0 ∧ 4 ≤ s.degree)
  | .square =>
    return s.blocks.isEmpty &&
      decide (s.height = 2 ∧ s.tangents ≤ 1 ∧ 3 ≤ n ∧ n ≠ 4 ∧ 3*s.cones = Nat.fast_choose n 2)
  | .groupedSquare allocation =>
    let marked := (s.blocks.map fun x => x.block.shape.planes*x.count).sum
    return s.dual && decide (s.height = 2 ∧ s.tag = .cone ∧ s.tangents ≤ 1 ∧
        3*(s.cones+marked) = Nat.fast_choose n 2) &&
      s.blocks.all (fun x => x.block.groupedSquareSupported) &&
      checkSquarePacking n s.blocks allocation
  | .paired beta m c =>
    let q := s.degree
    let h := s.height
    let r := replayCapacity (q-1) h
    let right : RightSystem :=
      ⟨r,[(s.tangents,tangentSize (q-1) h),(m,2*h+1),(c,h+1)],beta,0⟩
    return s.blocks.isEmpty && decide (4 ≤ q ∧ beta+2*m+c = s.cones ∧
        (s.tangents+beta)*h+m = replayCapacity q (h-1)) && right.rect
  | .funnel4 =>
    return s.blocks.isEmpty && decide (s.degree = 4 ∧ 374 ≤ s.height ∧
      7*replayCapacity s.degree s.height ≤ 8*s.cones*(s.height+1)^2)

inductive MixedPath where
  | terminal (state : MixedState) (tag : Terminal)
  | rankInput (state : MixedState)
  | split (state : MixedState) (data : InternalStep) (next : MixedPath)
  deriving Repr

def MixedPath.state : MixedPath → MixedState
  | .terminal s _ | .rankInput s | .split s _ _ => s

/-- A finite registry grants references by exact state, including signed offsets and orientation. -/
def MixedPath.check (registry : List MixedState) : MixedPath → Bool
  | .terminal s t => t.check s
  | .rankInput s =>
    match s.projections with
    | some ps => s.validBudget ps && decide (s ∈ registry)
    | none => false
  | .split s step next =>
    match step.check s with
    | some (left, _) => decide (left = next.state) && next.check registry
    | none => false

structure RootRecord where
  key : RootKey
  split : RootStep
  left : MixedPath
  right : MixedPath
  deriving Repr

def RootRecord.check (record : RootRecord) (key : RootKey) (registry : List MixedState) : Bool :=
  decide (key = record.key) &&
    match record.split.check record.key with
    | some (left,right) => decide (left = record.left.state ∧ right = record.right.state) &&
        record.left.check registry && record.right.check registry
    | none => false

/-- Local obligations for the rectangular fragment. Each field is a rule for one
validated constructor and keeps its geometry as an explicit theorem premise. -/
structure RuleSoundness (achieves : MixedState → Prop) (rootAchieves : RootKey → Prop)
    (rightAchieves : MixedState → InternalStep → RightSystem → Prop) : Prop where
  cone : ∀ s, Terminal.check s .cone = true → achieves s
  square : ∀ s, Terminal.check s .square = true → achieves s
  funnel4 : ∀ s, Terminal.check s .funnel4 = true → achieves s
  groupedSquare : ∀ s allocation, Terminal.check s (.groupedSquare allocation) = true → achieves s
  paired : ∀ s beta m c, Terminal.check s (.paired beta m c) = true → achieves s
  rectangular : ∀ s (step : InternalStep) left right, step.check s = some (left,right) →
    rightAchieves s step right
  internal : ∀ s (step : InternalStep) left right, step.check s = some (left,right) →
    achieves left → rightAchieves s step right → achieves s
  root : ∀ key (step : RootStep) left right, step.check key = some (left,right) →
    achieves left → achieves right → rootAchieves key

theorem MixedPath.sound {achieves rootAchieves rightAchieves}
    (rules : RuleSoundness achieves rootAchieves rightAchieves)
    {registry : List MixedState} (inputs : ∀ s ∈ registry, achieves s)
    {path : MixedPath} (checked : path.check registry = true) : achieves path.state := by
  induction path with
  | terminal s t =>
    cases t with
    | cone => exact rules.cone s checked
    | square => exact rules.square s checked
    | funnel4 => exact rules.funnel4 s checked
    | groupedSquare allocation => exact rules.groupedSquare s allocation checked
    | paired beta m c => exact rules.paired s beta m c checked
  | rankInput s =>
    cases he : s.projections with
    | none => simp [MixedPath.check, he] at checked
    | some ps =>
      simp only [MixedPath.check, he, Bool.and_eq_true, decide_eq_true_eq] at checked
      exact inputs s checked.2
  | split s step next ih =>
    cases he : step.check s with
    | none => simp [MixedPath.check, he] at checked
    | some pair =>
      obtain ⟨left,right⟩ := pair
      simp only [MixedPath.check, he, Bool.and_eq_true, decide_eq_true_eq] at checked
      exact rules.internal s step left right he (checked.1 ▸ ih checked.2)
        (rules.rectangular s step left right he)

theorem RootRecord.sound {achieves rootAchieves rightAchieves}
    (rules : RuleSoundness achieves rootAchieves rightAchieves)
    {registry : List MixedState} (inputs : ∀ s ∈ registry, achieves s)
    {record : RootRecord} {key : RootKey} (checked : record.check key registry = true) :
    rootAchieves key := by
  cases he : record.split.check record.key with
  | none => simp [RootRecord.check, he] at checked
  | some pair =>
    obtain ⟨left,right⟩ := pair
    simp only [RootRecord.check, he, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨hkey, hpaths⟩ := checked
    obtain ⟨⟨⟨hl,hr⟩,hleft⟩,hright⟩ := hpaths
    subst key
    exact rules.root record.key record.split left right he
      (hl ▸ MixedPath.sound rules inputs hleft) (hr ▸ MixedPath.sound rules inputs hright)

end

end BDD.GeneralDegree
