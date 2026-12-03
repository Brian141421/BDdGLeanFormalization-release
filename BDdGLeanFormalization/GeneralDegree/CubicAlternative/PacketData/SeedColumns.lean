module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.PacketData.SeedCharts
public import BDdGLeanFormalization.ExteriorFiltration
import Mathlib.Tactic
import all Init.Data.Array.Basic
import all Init.Data.Array.Bootstrap

/-! Exterior coordinates of the actual archived signed-frame columns. -/

open Module exteriorPower Set Set.powersetCard

namespace BDD.GeneralDegree.CubicAlternative.PacketData

@[expose] public section

def rowCoords {s : SeedLiteral} (t : SeedRow s) : Fin 3 → Fin s.n :=
  ![t.val.1,t.val.2.1,t.val.2.2]

theorem rowCoords_strict {s : SeedLiteral} (t : SeedRow s) : StrictMono (rowCoords t) := by
  intro i j hij
  have h₁ := t.prop.1
  have h₂ := t.prop.2
  fin_cases i <;> fin_cases j <;> simp_all [rowCoords,lt_trans h₁ h₂]

def rowSupport {s : SeedLiteral} (t : SeedRow s) : powersetCard (Fin s.n) 3 :=
  ofFinEmbEquiv (OrderEmbedding.ofStrictMono (rowCoords t) (rowCoords_strict t))

theorem rowSupport_coords {s : SeedLiteral} (t : SeedRow s) :
    (ofFinEmbEquiv.symm (rowSupport t) : Fin 3 → Fin s.n) = rowCoords t := by
  rw [rowSupport,Equiv.symm_apply_apply]
  rfl

/-- Triples in increasing order enumerate exactly the degree-three exterior basis. -/
noncomputable def rowEquiv (s : SeedLiteral) : SeedRow s ≃ powersetCard (Fin s.n) 3 :=
  Equiv.ofBijective rowSupport ⟨by
    intro t u h
    have he := congrArg (fun z : powersetCard (Fin s.n) 3 =>
      (ofFinEmbEquiv.symm z : Fin 3 → Fin s.n)) h
    rw [rowSupport_coords,rowSupport_coords] at he
    apply Subtype.ext
    exact Prod.ext (congrFun he 0) (Prod.ext (congrFun he 1) (congrFun he 2)), by
    intro S
    let e := ofFinEmbEquiv.symm S
    have he : StrictMono e := e.strictMono
    let t : SeedRow s := ⟨(e 0,e 1,e 2),he (by decide),he (by decide)⟩
    refine ⟨t,?_⟩
    apply ofFinEmbEquiv.symm.injective
    rw [rowSupport,Equiv.symm_apply_apply]
    apply RelEmbedding.ext
    intro i
    fin_cases i <;> rfl⟩

abbrev AdaptedColumn (s : SeedLiteral) :=
  (Fin s.a × (Unit ⊕ (Fin 3 × Fin (s.n-3)))) ⊕
  (Fin s.c × Fin (s.n-2)) ⊕ Fin s.b × Fin 4

/-- The tuple of integer column vectors. In a cone column the third
vector is the indicated standard axis, and in a cofactor one frame row
is left out. -/
def adaptedFrame (s : SeedLiteral) (col : AdaptedColumn s) : Fin 3 → Nat → ℤ :=
  match col with
  | .inl (a,.inl _) =>
    let v := bitVec s.tangents[a.val]!
    ![v 0,v 1,v 2]
  | .inl (a,.inr (p,e)) =>
    let v := bitVec s.tangents[a.val]!
    let (u,w) := if p.val = 0 then (0,1) else if p.val = 1 then (0,2) else (1,2)
    ![v u,v w,axisVec (e.val+3)]
  | .inr (.inl (c,e)) =>
    let v := bitVec s.cones[c.val]!
    ![v 0,v 1,axisVec (e.val+2)]
  | .inr (.inr (b,sk)) =>
    let v := bitVec s.cofactors[b.val]!
    let row (j : Nat) := if j < sk.val then j else j+1
    ![v (row 0),v (row 1),v (row 2)]

def AdaptedColumn.full {s : SeedLiteral} : AdaptedColumn s → SeedColumn s
  | .inl a => .inl a
  | .inr (.inl c) => .inr (.inl c)
  | .inr (.inr b) => .inr (.inr (.inl b))

private theorem adaptedEntry (s : SeedLiteral) (t : SeedRow s) (i : AdaptedColumn s) :
    seedEntry s t i.full =
      detEntry (adaptedFrame s i 0) (adaptedFrame s i 1) (adaptedFrame s i 2)
        t.val.1.val t.val.2.1.val t.val.2.2.val := by
  rcases i with ⟨a,u|⟨p,e⟩⟩|⟨c,e⟩|⟨b,sk⟩
  · rfl
  · simp only [AdaptedColumn.full,seedEntry,adaptedFrame]
    split <;> (try split) <;> rfl
  · rfl
  · rfl

/-- Exact signed entry of a column, with the archived increasing row
convention. This uses no rank premise. -/
theorem adaptedEntry_exterior {K : Type*} [Field K]
    (s : SeedLiteral) (t : SeedRow s) (i : AdaptedColumn s) :
    (seedMatrixInt s t i.full : K) =
      ((Pi.basisFun K (Fin s.n)).exteriorPower 3).repr
        (ιMulti K 3 (fun j k => (adaptedFrame s i j k.val : K))) (rowSupport t) := by
  rw [repr_ιMulti_eq_det,rowSupport_coords,Matrix.det_fin_three]
  change (seedEntry s t i.full : K) = _
  rw [adaptedEntry]
  simp [detEntry,rowCoords]
  ring

/-- An in-range increasing extra triple gives precisely its unit
coordinate column in the same basis. -/
theorem extraEntry_exterior {K : Type*} [Field K] (s : SeedLiteral) (t z : SeedRow s)
    (i : Fin s.extras.size)
    (hi : s.extras[i.val]! = (z.val.1.val,z.val.2.1.val,z.val.2.2.val)) :
    (seedMatrixInt s t (.inr (.inr (.inr i))) : K) =
      ((Pi.basisFun K (Fin s.n)).exteriorPower 3).repr
        (((Pi.basisFun K (Fin s.n)).exteriorPower 3) (rowSupport z)) (rowSupport t) := by
  rw [Basis.repr_self,Finsupp.single_apply]
  unfold seedMatrixInt seedEntry
  dsimp only
  rw [hi]
  have he : (z.val.1.val,z.val.2.1.val,z.val.2.2.val) =
      (t.val.1.val,t.val.2.1.val,t.val.2.2.val) ↔ z = t := by
    constructor
    · intro h
      exact Subtype.ext (Prod.ext (Fin.ext (congrArg Prod.fst h))
        (Prod.ext (Fin.ext (congrArg (fun w => w.2.1) h)) (Fin.ext (congrArg (fun w => w.2.2) h))))
    · intro h
      subst z
      rfl
  have hinj : Function.Injective (rowSupport (s := s)) := (rowEquiv s).injective
  by_cases h : z = t
  · subst z
    simp
  · simp [he,h,hinj.ne h]


/-- Exterior vectors with precisely the same column index as the signed matrix. -/
noncomputable def seedExteriorColumn (K : Type*) [Field K] (s : SeedLiteral)
    (z : Fin s.extras.size → SeedRow s) : SeedColumn s → ⋀[K]^3 (Fin s.n → K)
  | .inl a => ιMulti K 3 fun i r => (adaptedFrame s (.inl a) i r.val : K)
  | .inr (.inl c) => ιMulti K 3 fun i r => (adaptedFrame s (.inr (.inl c)) i r.val : K)
  | .inr (.inr (.inl b)) => ιMulti K 3 fun i r => (adaptedFrame s (.inr (.inr b)) i r.val : K)
  | .inr (.inr (.inr i)) => ((Pi.basisFun K (Fin s.n)).exteriorPower 3) (rowSupport (z i))

/-- The full archived matrix ranks the span of these actual exterior
columns. An increasing triple supplies the indicated basis monomial. -/
theorem seed_rank_eq_span {K : Type*} [Field K] (s : SeedLiteral)
    (z : Fin s.extras.size → SeedRow s)
    (hz : ∀ i, s.extras[i.val]! = ((z i).val.1.val,(z i).val.2.1.val,(z i).val.2.2.val)) :
    ((seedMatrixInt s).map (Int.castRingHom K)).rank =
      finrank K (Submodule.span K (range (seedExteriorColumn K s z))) := by
  classical
  let b := (Pi.basisFun K (Fin s.n)).exteriorPower 3
  let reorder : (powersetCard (Fin s.n) 3 → K) ≃ₗ[K] (SeedRow s → K) := {
    toFun := fun f t => f (rowEquiv s t)
    invFun := fun f t => f ((rowEquiv s).symm t)
    left_inv := fun f => funext fun t => congrArg f ((rowEquiv s).apply_symm_apply t)
    right_inv := fun f => funext fun t => congrArg f ((rowEquiv s).symm_apply_apply t)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  let e := b.equivFun.trans reorder
  have he (w : ⋀[K]^3 (Fin s.n → K)) (t : SeedRow s) : e w t = b.repr w (rowSupport t) := by
    change b.equivFun w (rowSupport t) = _
    rw [Basis.equivFun_apply]
  have hcol : ((seedMatrixInt s).map (Int.castRingHom K)).col = e ∘ seedExteriorColumn K s z := by
    funext i t
    change (seedMatrixInt s t i : K) = e (seedExteriorColumn K s z i) t
    rw [he]
    rcases i with a|c|d|i
    · exact adaptedEntry_exterior s t (.inl a)
    · exact adaptedEntry_exterior s t (.inr (.inl c))
    · exact adaptedEntry_exterior s t (.inr (.inr d))
    · exact extraEntry_exterior s t (z i) i (hz i)
  rw [Matrix.rank_eq_finrank_span_cols,hcol]
  change finrank K (Submodule.span K (range (e.toLinearMap ∘ seedExteriorColumn K s z))) = _
  rw [Set.range_comp,← Submodule.map_span,LinearEquiv.finrank_map_eq]

/-- Each selected binary rank premise gives its actual exterior column
span over the characteristic-zero coefficient field. -/
theorem seed_span_of_rank {K : Type*} [Field K] [CharZero K] (i : Fin 54)
    (h : SeedRankOK i) (z : Fin (seedAt i).extras.size → SeedRow (seedAt i))
    (hz : ∀ j, (seedAt i).extras[j.val]! = ((z j).val.1.val,(z j).val.2.1.val,(z j).val.2.2.val)) :
    (seedAt i).target ≤ finrank K (Submodule.span K (range (seedExteriorColumn K (seedAt i) z))) := by
  rw [← seed_rank_eq_span _ _ hz]
  exact seedMatrix_rank_lift i h

/-- An increasing, in-range archived extra triple supplies the row index
required by the column theorem. -/
def checkedExtraRow (s : SeedLiteral) (i : Fin s.extras.size)
    (h : ∀ j : Fin s.extras.size, let (x,y,z) := s.extras[j.val]!
      x < y ∧ y < z ∧ z < s.n) : SeedRow s :=
  ⟨⟨⟨(s.extras[i.val]!).1,lt_trans (h i).1 (lt_trans (h i).2.1 (h i).2.2)⟩,
    ⟨(s.extras[i.val]!).2.1,lt_trans (h i).2.1 (h i).2.2⟩,
    ⟨(s.extras[i.val]!).2.2,(h i).2.2⟩⟩, (h i).1,(h i).2.1⟩

theorem checkedExtraRow_coords (s : SeedLiteral) (i : Fin s.extras.size)
    (h : ∀ j : Fin s.extras.size, let (x,y,z) := s.extras[j.val]!
      x < y ∧ y < z ∧ z < s.n) :
    s.extras[i.val]! = ((checkedExtraRow s i h).val.1.val,
      (checkedExtraRow s i h).val.2.1.val,(checkedExtraRow s i h).val.2.2.val) := by
  exact Prod.ext rfl (Prod.ext rfl rfl)

/-- The scalar archived extras are increasing in-range row triples. -/
def extrasOK (s : SeedLiteral) : Bool :=
  s.extras.all (fun (i,j,k) => decide (i < j ∧ j < k ∧ k < s.n))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem allExtrasOK : allSeeds.all extrasOK = true := by decide +kernel

theorem seedAt_extras (i : Fin 54) (j : Fin (seedAt i).extras.size) :
    let (x,y,z) := (seedAt i).extras[j.val]!
    x < y ∧ y < z ∧ z < (seedAt i).n := by
  have hi := Array.all_eq_true.mp allExtrasOK i.val (allSeeds_size.symm ▸ i.isLt)
  change extrasOK (seedAt i) = true at hi
  have hj := Array.all_eq_true.mp hi j.val j.isLt
  rw [getElem!_pos (seedAt i).extras j.val j.isLt]
  rcases he : (seedAt i).extras[j.val] with ⟨x,y,z⟩
  rw [he] at hj
  exact of_decide_eq_true hj

/-- The exact archived matrix premise alone supplies a lower bound on
the span of its signed exterior columns. -/
theorem archived_seed_span_of_rank {K : Type*} [Field K] [CharZero K] (i : Fin 54)
    (h : SeedRankOK i) :
    (seedAt i).target ≤ finrank K (Submodule.span K
      (range (seedExteriorColumn K (seedAt i) fun j => checkedExtraRow (seedAt i) j (seedAt_extras i)))) :=
  seed_span_of_rank i h _ (fun j => checkedExtraRow_coords _ j _)

end
end BDD.GeneralDegree.CubicAlternative.PacketData
