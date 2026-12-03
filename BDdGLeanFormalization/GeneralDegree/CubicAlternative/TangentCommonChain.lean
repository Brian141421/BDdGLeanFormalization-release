module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.RetainedTangentFamily
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.ComplementaryRetainedCommon
import Mathlib.Tactic

open Module exteriorPower ExteriorSquare

namespace BDD.GeneralDegree.CubicAlternative

open Multiway SmallBlocks PacketData ExteriorOrbit FixedRectangular UnitTransfer

@[expose] public section

universe u

def tangentFamilyNominal (sizes : List ℕ) (n a c b : ℕ) :=
  (sizes.map fun u => u*(3*n-8)-loss u).sum+ordinaryCubicNominal n a c b

noncomputable def tangentListSpace (K : Type u) [Field K] (sizes : List ℕ) (n : ℕ)
    (j : Fin sizes.length) : Submodule K (⋀[K]^3 (Fin n → K)) :=
  if pos : 1 ≤ sizes.get j then
    if fit : 2*sizes.get j+1 ≤ n then tangentCubicSpace K pos fit else ⊥
  else ⊥

private theorem sum_get_map {α : Type*} (xs : List α) (f : α → ℕ) :
    (∑ i : Fin xs.length, f (xs.get i)) = (xs.map f).sum := by
  rw [← List.sum_ofFn]
  congr 1
  change List.ofFn (f ∘ fun i : Fin xs.length => xs[i.val]) = _
  rw [← List.map_ofFn,List.ofFn_getElem]

private theorem each_size_le_sum (sizes : List ℕ) (i : Fin sizes.length) :
    sizes.get i ≤ sizes.sum := by
  have le : sizes.get i ≤ ∑ j : Fin sizes.length, sizes.get j :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (sizes.get j)) (Finset.mem_univ _)
  change sizes.get i ≤ ∑ j : Fin sizes.length, id (sizes.get j) at le
  rwa [sum_get_map sizes id,List.map_id] at le

set_option maxHeartbeats 850000 in
private theorem tangent_list_peel {K : Type u} [Field K] [CharZero K]
    {s m a c b x rank : ℕ} (sizes : List ℕ) (hs : 1 ≤ s) (hm : 2*s ≤ m)
    (pos : ∀ i : Fin sizes.length, 1 ≤ sizes.get i)
    (large : 5 ≤ m-2*s-6) (room : 2*sizes.sum+2 ≤ m-2*s-6)
    (square : 3*(a+x+sizes.sum)+c ≤ (m-2*s).choose 2)
    (cap : rank+x ≤ m.choose 3)
    (child : CubicOrbitRank (tangentListSpace K sizes m) a (s+c) b rank) :
    CubicOrbitRank (tangentListSpace K (s::sizes) (m+1)) a c (b+x)
      (rank+x+(m.choose 2-(m-2*s).choose 2+(3*(a+x+sizes.sum)+c))) := by
  let t (i : Fin sizes.length) := sizes.get i
  have keep (i : Fin sizes.length) : 2*t i+1 ≤ m := by
    have bound : t i ≤ sizes.sum := each_size_le_sum sizes i
    omega
  have eqList (i : Fin sizes.length) : tangentListSpace K sizes m i =
      tangentCubicSpace K (pos i) (keep i) := by
    unfold tangentListSpace
    rw [dite_eq_left (pos i),dite_eq_left (keep i)]
  have left : CubicOrbitRank (fun i => tangentCubicSpace K (pos i) (keep i)) a (s+c) b rank := by
    rwa [← funext eqList]
  have sum : (∑ i, t i) = sizes.sum := by
    change (∑ i : Fin sizes.length, id (sizes.get i)) = sizes.sum
    rw [sum_get_map,List.map_id]
  have room' : (∑ i, 2*t i)+2 ≤ m-2*s-6 := by rwa [← Finset.mul_sum,sum]
  have square' : 3*(a+x+∑ i, t i)+c ≤ (m-2*s).choose 2 := by rwa [sum]
  have joined := retained_tangent_family_common (K := K) t hs pos hm large room' keep square' cap left
  rw [sum] at joined
  let e : Fin (s::sizes).length → Unit ⊕ Fin sizes.length :=
    Fin.cases (.inl ()) Sum.inr
  have surj : Function.Surjective e := by
    rintro (⟨⟩ | i)
    · exact ⟨0,rfl⟩
    · exact ⟨i.succ,rfl⟩
  let Q : Unit ⊕ Fin sizes.length → Submodule K (⋀[K]^3 (Fin (m+1) → K)) :=
    Sum.elim (fun _ => tangentCubicSpace K hs (by omega))
      (fun j => tangentCubicSpace K (pos j) ((keep j).trans (Nat.le_succ _)))
  change CubicOrbitRank Q a c (b+x) _ at joined
  have out := cubic_orbit_rank_pullback e surj Q joined
  have eq : tangentListSpace K (s::sizes) (m+1) = Q ∘ e := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · unfold tangentListSpace
      change (if h : 1 ≤ s then if fit : 2*s+1 ≤ m+1 then tangentCubicSpace K h fit else ⊥ else ⊥) = _
      rw [dite_eq_left hs,dite_eq_left (show 2*s+1 ≤ m+1 by omega)]
      rfl
    · unfold tangentListSpace
      change (if h : 1 ≤ t i then if fit : 2*t i+1 ≤ m+1 then tangentCubicSpace K h fit else ⊥ else ⊥) = _
      rw [dite_eq_left (pos i),dite_eq_left (show 2*t i+1 ≤ m+1 from (keep i).trans (Nat.le_succ _))]
      rfl
  rwa [← eq] at out

private theorem tangent_list_frozen {K : Type u} [Field K] [CharZero K]
    (sizes : List ℕ) {n a c b : ℕ} (_hn : 10 ≤ n)
    (pos : ∀ i : Fin sizes.length, 1 ≤ sizes.get i)
    (room : (sizes.map fun t => 2*t+1).sum+6 ≤ n)
    (initial : OrdinaryCubicIndependent K (n-(sizes.map fun t => 2*t+1).sum) a c 0)
    (cut : b = 0 ∨ tangentFamilyNominal sizes n a c 0+(b-1)*4+(3*n-8)*3 < n.choose 3) :
    CubicOrbitRank (tangentListSpace K sizes n) a c b (tangentFamilyNominal sizes n a c b) := by
  let t (i : Fin sizes.length) := sizes.get i
  have hsum : (∑ i, (2*t i+1)) = (sizes.map fun u => 2*u+1).sum :=
    sum_get_map sizes (fun u => 2*u+1)
  have room' : (∑ i, (2*t i+1))+6 ≤ n := by rwa [hsum]
  have each (j : Fin sizes.length) : 2*t j+1 ≤ n := by
    have le : 2*t j+1 ≤ ∑ i, (2*t i+1) :=
      Finset.single_le_sum (fun i _ => Nat.zero_le (2*t i+1)) (Finset.mem_univ j)
    omega
  have models (i : Fin sizes.length) (m : ℕ) (dim : 2*t i+1+m = n) :
      OrbitRelated (cubicGroup (H := Fin m → K) (markedTangentPlanes K (pos i)))
        (tangentListSpace K sizes n i) := by
    unfold tangentListSpace
    rw [dite_eq_left (pos i),dite_eq_left (each i)]
    exact tangentCubicSpace_related (pos i) (each i) dim
  have initial' : OrdinaryCubicIndependent K (n-(∑ i, (2*t i+1))) a c 0 := by
    rwa [hsum]
  have dims : (∑ i, (t i*(3*n-8)-loss (t i))) = (sizes.map fun u => u*(3*n-8)-loss u).sum :=
    sum_get_map sizes (fun u => u*(3*n-8)-loss u)
  have cut' : b = 0 ∨ (∑ i, (t i*(3*n-8)-loss (t i)))+ordinaryCubicNominal n a c 0+
      (b-1)*4+(3*n-8)*3 < n.choose 3 := by
    rwa [dims]
  have got := tangent_frozen_family_with_prefix t pos (tangentListSpace K sizes n)
    (finrank_coord K _) room' models initial' cut'
  rwa [dims] at got

def recordedTangentSizes (groups : List CubicGroupLiteral) : List ℕ :=
  groups.flatMap fun g => List.replicate g.count (g.shape.headD 0)

def tangentChainSpecCheck (spec : CubicSpecLiteral) (sizes : List ℕ) (n a c b : ℕ) : Bool :=
  decide (spec.n = n ∧ spec.a = a ∧ spec.c = c ∧ spec.b = b ∧
    recordedTangentSizes spec.groups = sizes ∧ spec.nominal = tangentFamilyNominal sizes n a c b) &&
    spec.groups.all (fun g =>
      let s := g.shape.headD 0
      decide (g.mode = .tangentGroup ∧ 0 < g.count ∧ g.rank = s*(3*n-8)-loss s ∧
        g.reserve = 2*s+1 ∧ g.shape = [s,loss s,2,2*s-2]))

def tangentChainAllocation (groups : List CubicGroupLiteral) : List ℕ :=
  groups.zipIdx.flatMap fun (g,i) =>
    (List.range g.count).flatMap fun j =>
      let t := g.shape.headD 0
      [i,j,if t = 2 then 2 else 2*t,0]

def tangentChainFrozenCheck (sizes : List ℕ) (n a c b : ℕ) (p base : PlanLiteral) : Bool :=
  let d := (sizes.map fun u => 2*u+1).sum
  let r := tangentFamilyNominal sizes n a c 0
  decide (p.rule = .frozenPrefix ∧ p.seed = none ∧ 10 ≤ n ∧ d+6 ≤ n ∧
    base.spec = ⟨n-d,a,c,0,[]⟩ ∧ p.H = n-d ∧ p.t = a ∧ p.used = r ∧
    (b = 0 ∨ r+(b-1)*4+(3*n-8)*3 < Nat.fast_choose n 3))

def tangentChainPeelCheck (s : ℕ) (sizes : List ℕ) (n a c b : ℕ) (p q : PlanLiteral) : Bool :=
  let m := n-1
  let v := m-2*s
  let D := 3*(a+p.x+sizes.sum)+c
  let L := tangentFamilyNominal sizes m a (s+c) (b-p.x)+p.x
  let R := Nat.fast_choose m 2-Nat.fast_choose v 2+D
  decide (p.rule = .commonLine ∧ p.seed = none ∧ p.group = some 0 ∧ p.removed = s ∧
    p.quotient = v ∧ p.allocation = tangentChainAllocation q.spec.groups ∧ 0 < p.x ∧ p.x ≤ b ∧
    2*s ≤ m ∧ 5 ≤ v-6 ∧ 2*sizes.sum+2 ≤ v-6 ∧ p.leftRank = L ∧ p.rightRank = R ∧
    L ≤ Nat.fast_choose m 3 ∧ D ≤ Nat.fast_choose v 2 ∧ L+R = tangentFamilyNominal (s::sizes) n a c b)

def tangentCommonChainCheck (plans : Array PlanLiteral) (eligible : ℕ → Bool) :
    ℕ → ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _ => false
  | fuel+1, j, sizes, n, a, c, b => (plans[j]?).any fun p =>
    match sizes with
    | [] => eligible j && decide (p.spec = ⟨n,a,c,b,[]⟩)
    | s::rest => tangentChainSpecCheck p.spec sizes n a c b && p.child.any fun i =>
      i < j && (plans[i]?).any fun q =>
        (tangentChainFrozenCheck sizes n a c b p q && eligible i) ||
          (tangentChainPeelCheck s rest n a c b p q &&
            tangentCommonChainCheck plans eligible fuel i rest (n-1) a (s+c) (b-p.x))

set_option maxHeartbeats 850000 in
theorem tangent_common_chain_sound {K : Type u} [Field K] [CharZero K]
    (plans : Array PlanLiteral) {eligible : ℕ → Bool}
    (ordinary : ∀ i, eligible i = true → OrdinaryCubicIndependent K plans[i]!.spec.n
      plans[i]!.spec.a plans[i]!.spec.c plans[i]!.spec.b)
    {fuel j n a c b : ℕ} {sizes : List ℕ}
    (pos : ∀ i : Fin sizes.length, 1 ≤ sizes.get i)
    (ok : tangentCommonChainCheck plans eligible fuel j sizes n a c b = true) :
    CubicOrbitRank (tangentListSpace K sizes n) a c b (tangentFamilyNominal sizes n a c b) := by
  induction fuel generalizing j n a c b sizes with
  | zero => contradiction
  | succ fuel ih =>
    cases hp : plans[j]? with
    | none => simp [tangentCommonChainCheck,hp] at ok
    | some p =>
      cases sizes with
      | nil =>
        simp only [tangentCommonChainCheck,hp,Option.any,Bool.and_eq_true,decide_eq_true_eq] at ok
        obtain ⟨elig,eq⟩ := ok
        have initial := ordinary j elig
        rw [show plans[j]! = p by simp [getElem!_def,hp],eq] at initial
        refine ⟨fun i => i.elim0,?_⟩
        simpa [tangentFamilyNominal,orbitSum] using initial
      | cons s rest =>
        cases hi : p.child with
        | none => simp [tangentCommonChainCheck,hp,hi] at ok
        | some i =>
          cases hq : plans[i]? with
          | none => simp [tangentCommonChainCheck,hp,hi,hq] at ok
          | some q =>
            simp only [tangentCommonChainCheck,hp,hi,hq,Option.any,Bool.and_eq_true,Bool.or_eq_true_iff] at ok
            rcases ok.2.2 with ⟨base,elig⟩ | ⟨peel,smaller⟩
            · simp only [tangentChainFrozenCheck,decide_eq_true_eq,← Nat.choose_eq_fast_choose] at base
              obtain ⟨_,_,hn,room,eq,_,_,_,cut⟩ := base
              have initial := ordinary i elig
              rw [show plans[i]! = q by simp [getElem!_def,hq],eq] at initial
              exact tangent_list_frozen (s::rest) hn pos room initial cut
            · simp only [tangentChainPeelCheck,decide_eq_true_eq,← Nat.choose_eq_fast_choose] at peel
              obtain ⟨_,_,_,_,_,_,_,hx,hm,large,room,_,_,cap,square,total⟩ := peel
              have hs : 1 ≤ s := pos 0
              have rest_pos (z : Fin rest.length) : 1 ≤ rest.get z := pos z.succ
              have child := ih rest_pos smaller
              have out := tangent_list_peel rest hs hm rest_pos large room square cap child
              rw [Nat.sub_add_cancel hx,total] at out
              have eq : n-1+1 = n := by omega
              rwa [eq] at out

def expandedProjectionSizes (ps : List (BlockMultiplicity × Projection)) : List ℕ :=
  ps.flatMap fun z => List.replicate z.1.count z.1.block.shape.planes

private def projectionSlotsCons (z : BlockMultiplicity × Projection)
    (ps : List (BlockMultiplicity × Projection)) :
    ProjectionSlots (z::ps) ≃ Fin z.1.count ⊕ ProjectionSlots ps where
  toFun p := (Fin.cases
    (motive := fun i => Fin ((z::ps).get i).1.count → Fin z.1.count ⊕ ProjectionSlots ps)
    Sum.inl (fun i j => Sum.inr ⟨i,j⟩) p.1) p.2
  invFun := Sum.elim (fun i => ⟨0,i⟩) (fun j => ⟨j.1.succ,j.2⟩)
  left_inv p := by
    rcases p with ⟨i,j⟩
    revert j
    refine Fin.cases (fun j => ?_) (fun i j => ?_) i <;> rfl
  right_inv p := by
    rcases p with i | ⟨i,j⟩ <;> rfl

private theorem projection_sizes_reindex (ps : List (BlockMultiplicity × Projection)) :
    ∃ e : ProjectionSlots ps ≃ Fin (expandedProjectionSizes ps).length,
      ∀ p : ProjectionSlots ps, (expandedProjectionSizes ps).get (e p) = projectionSize p.1 := by
  induction ps with
  | nil =>
    let e : ProjectionSlots ([] : List (BlockMultiplicity × Projection)) ≃ Fin 0 :=
      ⟨fun i => i.1.elim0,fun j => j.elim0,fun i => i.1.elim0,fun j => j.elim0⟩
    exact ⟨e,fun i => i.1.elim0⟩
  | cons z ps ih =>
    obtain ⟨e,he⟩ := ih
    let l := List.replicate z.1.count z.1.block.shape.planes
    let r := expandedProjectionSizes ps
    have length : (l++r).length = z.1.count+r.length := by simp [l]
    let combined : Fin (z.1.count+r.length) ≃ Fin (expandedProjectionSizes (z::ps)).length :=
      finCongr length.symm
    let E := (projectionSlotsCons z ps).trans (((Equiv.refl (Fin z.1.count)).sumCongr e).trans
      (finSumFinEquiv.trans combined))
    refine ⟨E,?_⟩
    rintro ⟨i,j⟩
    revert j
    refine Fin.cases (fun j => ?_) (fun i j => ?_) i
    · have hj : j.val < z.1.count := j.isLt
      have hlt : j.val < (l++r).length := by rw [length]; omega
      change (l++r)[(j : ℕ)]'hlt = z.1.block.shape.planes
      rw [List.getElem_append_left (by simpa [l] using j.isLt)]
      simp [l]
    · have hlt : z.1.count+(e ⟨i,j⟩ : ℕ) < (l++r).length := by
        rw [length]
        exact Nat.add_lt_add_left (e ⟨i,j⟩).isLt _
      change (l++r)[z.1.count+(e ⟨i,j⟩ : ℕ)]'hlt = projectionSize i
      rw [List.getElem_append_right (by simp [l])]
      simpa only [l,List.length_replicate,Nat.add_sub_cancel_left,List.get_eq_getElem] using he ⟨i,j⟩

def tangentCommonArchiveCheck (plans : Array PlanLiteral) (eligible : ℕ → Bool)
    (state : MixedState) (step : InternalStep) (right : RightSystem) (j : ℕ) : Bool :=
  match state.projections with
  | none => false
  | some ps =>
    let sizes := expandedProjectionSizes ps
    let n := state.degree+2
    let a := state.tangents-step.insideTangents
    let c := step.insideTangents
    let b := state.cones-step.insideCones
    (plans[j]?).any fun p =>
      decide (4 ≤ state.degree ∧ state.height = 3 ∧ state.tag = .tangent ∧ state.dual = true ∧
        (∀ i : Fin ps.length,
          ((ps.get i).1.block = .four ∧ projectionSize i = 2 ∨
            (ps.get i).1.block = .multi (projectionSize i) ∧ 3 ≤ projectionSize i) ∧
          2*projectionSize i+1 ≤ n) ∧
        p.spec = reverseTangentSpec ps n a c b ∧
        tangentFamilyNominal sizes n a c b = p.spec.nominal ∧
        p.spec.nominal+step.insideCones = right.nominal) &&
      tangentCommonChainCheck plans eligible (j+1) j sizes n a c b

set_option maxHeartbeats 850000 in
theorem tangent_common_archive_sound {K : Type u} [Field K] [CharZero K]
    (plans : Array PlanLiteral) {eligible : ℕ → Bool}
    (ordinary : ∀ i, eligible i = true → OrdinaryCubicIndependent K plans[i]!.spec.n
      plans[i]!.spec.a plans[i]!.spec.c plans[i]!.spec.b)
    {state child : MixedState} {step : InternalStep} {right : RightSystem} {j : ℕ}
    (hs : state.correlatedSupported = true) (core : step.checkCore state = some (child,right))
    (ok : tangentCommonArchiveCheck plans eligible state step right j = true)
    (left : CorrelatedAchieves K child) : CorrelatedAchieves K state := by
  cases hp : state.projections with
  | none => simp [tangentCommonArchiveCheck,hp] at ok
  | some ps =>
    cases hplan : plans[j]? with
    | none => simp [tangentCommonArchiveCheck,hp,hplan] at ok
    | some p =>
      simp only [tangentCommonArchiveCheck,hp,hplan,Option.any,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨⟨degree,height,tag,dual,models,desc,budget₀,budget⟩,chain⟩ := ok
      obtain ⟨q,h,a,b,bs,t,d,e⟩ := state
      dsimp only at degree height tag dual
      subst h t d
      obtain ⟨k,rfl⟩ : ∃ k, q = k+2 := ⟨q-2,by omega⟩
      let n := k+4
      let A := a-step.insideTangents
      let C := step.insideTangents
      let B := b-step.insideCones
      let sizes := expandedProjectionSizes ps
      let H := Coord K n
      have hk : 2 ≤ k := by omega
      obtain ⟨slots,reindex⟩ := projection_sizes_reindex ps
      have pos (i : Fin ps.length) : 1 ≤ projectionSize i := by
        rcases (models i).1 with ⟨_,eq⟩ | ⟨_,ge⟩ <;> omega
      have all_pos (i : Fin sizes.length) : 1 ≤ sizes.get i := by
        obtain ⟨p,hp⟩ := slots.surjective i
        rw [← hp,reindex]
        exact pos p.1
      have actual := tangent_common_chain_sound plans ordinary all_pos chain
      change p.spec = reverseTangentSpec ps n A C B at desc
      rw [desc,reverseTangentSpec_nominal] at budget
      change CubicOrbitRank (tangentListSpace K sizes n) A C B (tangentFamilyNominal sizes n A C B) at actual
      change tangentFamilyNominal sizes n A C B = p.spec.nominal at budget₀
      rw [budget₀,desc,reverseTangentSpec_nominal] at actual
      have provision (i : Fin ps.length) := complementary_retained_model (K := K) hk
        (pos i) (models i).2 (ps.get i) (models i).1 (MixedState.projections_mem hp (List.get_mem _ _))
      apply sound_complementary_tangent_with hs hp core projectionSize pos budget provision _ left
      intro P pol
      let E : (Fin n → K) ≃ₗ[K] Dual K H :=
        LinearEquiv.ofFinrankEq _ _ (by rw [Subspace.dual_finrank_eq,show finrank K H = n from finrank_coord K n])
      have pulled := cubic_orbit_rank_pullback slots slots.surjective _ actual
      apply pulled.transport_retemplate E
      intro z
      have fit : 2*projectionSize z.1+1 ≤ n := (models z.1).2
      let m := n-(2*projectionSize z.1+1)
      have hd : 2*projectionSize z.1+1+m = n := by dsimp [m]; omega
      have placed := (pol z m hd).symm.trans (tangentCubicSpace_related (K := K) (pos z.1) fit hd)
      change OrbitRelated (P z) (tangentListSpace K sizes n (slots z))
      unfold tangentListSpace
      rw [reindex z,dite_eq_left (pos z.1),dite_eq_left fit]
      exact placed

def tangentCommonArchiveOverride (plans : Array PlanLiteral) (eligible : ℕ → Bool) :
    OrdinaryArchive.ExtraOverride :=
  fun state step right link =>
    !link.paired && tangentCommonArchiveCheck plans eligible state step right link.plan

theorem tangent_common_archive_override_sound {K : Type u} [Field K] [CharZero K]
    (plans : Array PlanLiteral) {eligible : ℕ → Bool}
    (ordinary : ∀ i, eligible i = true → OrdinaryCubicIndependent K plans[i]!.spec.n
      plans[i]!.spec.a plans[i]!.spec.c plans[i]!.spec.b)
    {state child : MixedState} {step : InternalStep} {right : RightSystem} {link : PlanLink}
    (hs : state.correlatedSupported = true) (core : step.checkCore state = some (child,right))
    (ok : tangentCommonArchiveOverride plans eligible state step right link = true)
    (left : CorrelatedAchieves K child) : CorrelatedAchieves K state :=
  tangent_common_archive_sound plans ordinary hs core (Bool.and_eq_true_iff.mp ok).2 left

end
end BDD.GeneralDegree.CubicAlternative
