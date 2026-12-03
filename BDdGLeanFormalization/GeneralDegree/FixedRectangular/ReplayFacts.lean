module

public import BDdGLeanFormalization.GeneralDegree.FixedRectangular.CheckFacts
public import BDdGLeanFormalization.GeneralDegree.OrdinaryChecks
import Mathlib.Tactic

/-! Inverting the projection traversal and the original oriented root checker. -/

namespace BDD.GeneralDegree

@[expose] public section

private theorem projection_list (f : LocalBlock → Option Projection)
    {bs : List BlockMultiplicity} {ps : List (BlockMultiplicity × Projection)}
    (h : bs.mapM (m := Option) (fun x => (f x.block).map (x, ·)) = some ps) :
    ps.map Prod.fst = bs ∧ ∀ x ∈ ps, f x.1.block = some x.2 := by
  induction bs generalizing ps with
  | nil =>
    have he : ps = [] := (Option.some.inj h).symm
    subst ps
    simp
  | cons b bs ih =>
    rw [List.mapM_cons] at h
    cases hf : f b.block with
    | none => simp [hf, bind, Option.bind] at h
    | some P =>
      cases ht : bs.mapM (m := Option) (fun x => (f x.block).map (x, ·)) with
      | none => simp [hf, ht, bind, Option.bind] at h
      | some tail =>
        simp only [hf, ht, Option.map_some, bind, Option.bind, pure,
          Option.some.injEq] at h
        subst ps
        obtain ⟨h₁, h₂⟩ := ih ht
        refine ⟨by simp [h₁], ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl|hx
        · exact hf
        · exact h₂ x hx

/-- A successful projection traversal keeps the original group labels,
multiplicities, and order. -/
theorem MixedState.projections_fst {s : MixedState} {ps : List (BlockMultiplicity × Projection)}
    (h : s.projections = some ps) : ps.map Prod.fst = s.blocks :=
  (projection_list (localProjection s.degree s.height s.tag s.dual) h).1

theorem MixedState.projections_mem {s : MixedState} {ps : List (BlockMultiplicity × Projection)}
    (h : s.projections = some ps) {x : BlockMultiplicity × Projection} (hx : x ∈ ps) :
    localProjection s.degree s.height s.tag s.dual x.1.block = some x.2 :=
  (projection_list (localProjection s.degree s.height s.tag s.dual) h).2 x hx

/-- Field-independent facts recovered from a successful root check, in its
actual orientation and list order. -/
structure FixedRootFacts (key : RootKey) (step : RootStep) (left right : MixedState) : Prop where
  wellFormed : key.wellFormed = true
  order : step.inside+step.outside = key.order
  enoughOutside : (step.blocks.map fun x => x.count*x.block.shape.planes).sum ≤ step.outside
  seedSupport : ∀ x ∈ step.blocks, x.block.shape.degree+1 ≤ step.orientedDegree key ∧
    x.block.shape.height+1 ≤ step.orientedHeight key
  compatible : Compatible ((key.nominal : ℤ)-key.ambient) step.leftOffset step.rightOffset
  left_eq : left = ⟨step.orientedDegree key, step.orientedHeight key-1,
    step.inside, step.outside-(step.blocks.map fun x => x.count*x.block.shape.planes).sum,
    step.blocks,.enhanced,false,step.leftOffset⟩
  right_eq : right = ⟨step.orientedHeight key, step.orientedDegree key-1,
    step.outside-(step.blocks.map fun x => x.count*x.block.shape.planes).sum,
    step.inside,step.blocks,.tangent,true,step.rightOffset⟩

theorem RootStep.fixed_rect_facts {key : RootKey} {step : RootStep} {left right : MixedState}
    (checked : step.check key = some (left,right)) : FixedRootFacts key step left right := by
  let L : MixedState := ⟨step.orientedDegree key, step.orientedHeight key-1,
    step.inside, step.outside-(step.blocks.map fun x => x.count*x.block.shape.planes).sum,
    step.blocks,.enhanced,false,step.leftOffset⟩
  let R : MixedState := ⟨step.orientedHeight key, step.orientedDegree key-1,
    step.outside-(step.blocks.map fun x => x.count*x.block.shape.planes).sum,
    step.inside,step.blocks,.tangent,true,step.rightOffset⟩
  let q := step.orientedDegree key
  let h := step.orientedHeight key
  let J := (step.blocks.map fun x => x.count*x.block.shape.planes).sum
  let C := (step.blocks.map fun x => x.count*x.block.shape.loss).sum
  let support := step.blocks.all (fun x => let u := x.block.shape
    decide (u.degree+1 ≤ q ∧ u.height+1 ≤ h ∧
      (u.degree = 2 ∧ 3 ≤ u.planes → 3*u.planes-2 ≤ h)))
  let budgets := Compatible ((key.nominal : ℤ)-replayCapacity key.degree key.height)
      step.leftOffset step.rightOffset ∧
    (step.inside : ℤ)*((q : ℤ)*((h : ℤ)-1)+1)+step.outside*(h : ℤ)+C =
      (replayCapacity q (h-1) : ℤ)+step.leftOffset ∧
    (step.outside : ℤ)*(((q : ℤ)-1)*h+1)+step.inside*(q : ℤ)-C =
      (replayCapacity (q-1) h : ℤ)+step.rightOffset
  let guard := key.wellFormed && blocksValid step.blocks &&
    decide (step.inside+step.outside = key.order ∧ J ≤ step.outside) && support && decide budgets
  change (do
      if !guard then none else
      let ls ← L.projections
      let rs ← R.projections
      if L.validBudget ls && R.validBudget rs then some (L,R) else none) =
    some (left,right) at checked
  split at checked
  · contradiction
  · rename_i hs
    have hg : guard = true := by simpa using hs
    have ⟨⟨⟨⟨hkey,_⟩,hord⟩,hsupp⟩,hbud⟩ :=
      (show (((key.wellFormed = true ∧ blocksValid step.blocks = true) ∧
        (step.inside+step.outside = key.order ∧ J ≤ step.outside)) ∧ support = true) ∧ budgets
        by simpa only [guard, Bool.and_eq_true, decide_eq_true_eq] using hg)
    have he : (L,R) = (left,right) := by
      cases hl : L.projections with
      | none => simp [hl, bind, Option.bind] at checked
      | some ls =>
        cases hr : R.projections with
        | none => simp [hl, hr, bind, Option.bind] at checked
        | some rs =>
          simp only [hl, hr, bind, Option.bind] at checked
          split at checked
          · exact Option.some.inj checked
          · contradiction
    refine ⟨hkey,hord.1,hord.2,?_,?_,(Prod.mk.inj he).1.symm,(Prod.mk.inj he).2.symm⟩
    · intro x hx
      exact ⟨(of_decide_eq_true (List.all_eq_true.mp hsupp x hx)).1,
        (of_decide_eq_true (List.all_eq_true.mp hsupp x hx)).2.1⟩
    · rw [RootKey.ambient, ← replayCapacity_eq]
      exact hbud.1

end
end BDD.GeneralDegree
