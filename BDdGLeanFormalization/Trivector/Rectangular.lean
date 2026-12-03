module

public import BDdGLeanFormalization.Trivector.SupportQuotient
public import Mathlib.LinearAlgebra.Pi

/-! # Rectangular cross-wedge generators and replication -/

namespace Trivector

@[expose] public section

variable {K I J Z U V W : Type*}

/-- Three row vectors supported on two of the three blocks. -/
abbrev RectFrame (K I J : Type*) := Fin 3 → (I → K) × (J → K)

def cross [Ring K] (f : RectFrame K I J) (p q : Fin 3) (i : I) (j : J) : K :=
  (f p).1 i * (f q).2 j - (f q).1 i * (f p).2 j

def indicator [Zero K] [One K] {X : Type*} [DecidableEq X] (x y : X) : K :=
  if x = y then 1 else 0

variable [DecidableEq I] [DecidableEq J] [DecidableEq Z]

/-- Each generator uses the cross wedge in the two occupied blocks and a
coordinate vector in the absent block. Reordering factors only changes signs. -/
def rectCol [Ring K] (a : U → RectFrame K J Z) (b : V → RectFrame K I Z)
    (c : W → RectFrame K I J) :
    (U × I × Fin 3 × Fin 3) ⊕ (V × J × Fin 3 × Fin 3) ⊕ (W × Z × Fin 3 × Fin 3) →
      I × J × Z → K :=
  fun r x => match r with
    | .inl (u,i,p,q) => indicator i x.1 * cross (a u) p q x.2.1 x.2.2
    | .inr (.inl (v,j,p,q)) => indicator j x.2.1 * cross (b v) p q x.1 x.2.2
    | .inr (.inr (w,z,p,q)) => indicator z x.2.2 * cross (c w) p q x.1 x.2.1

variable [Field K]

def rectSpan (a : U → RectFrame K J Z) (b : V → RectFrame K I Z)
    (c : W → RectFrame K I J) : Submodule K (I × J × Z → K) :=
  Submodule.span K (Set.range (rectCol a b c))

def rectIndependent (f : RectFrame K I J) : Prop := LinearIndependent K f

/-- Rectangular filling with prescribed block dimensions and point counts. -/
def Rectangular (K : Type*) [Field K] (i j z u v w : ℕ) : Prop :=
  ∃ (a : Fin u → RectFrame K (Fin j) (Fin z)) (b : Fin v → RectFrame K (Fin i) (Fin z))
    (c : Fin w → RectFrame K (Fin i) (Fin j)),
    (∀ r, rectIndependent (a r)) ∧ (∀ r, rectIndependent (b r)) ∧
    (∀ r, rectIndependent (c r)) ∧ rectSpan a b c = ⊤

abbrev Rect (K : Type*) [Field K] (d : ℕ) := Rectangular K 9 9 d d d 9

section Replication

variable {S T : Type*} [DecidableEq S] [DecidableEq T]

/-- Zero extension into one coordinate block. -/
def blockLift {X P : Type*} [DecidableEq P] (p : P) (v : X → K) : P × X → K :=
  fun x => if x.1 = p then v x.2 else 0

def replicateA (a : U → RectFrame K J Z) (q : T × U) :
    RectFrame K (T × J) Z := fun i => (blockLift q.1 (a q.2 i).1, (a q.2 i).2)

def replicateB (b : V → RectFrame K I Z) (p : S × V) :
    RectFrame K (S × I) Z := fun i => (blockLift p.1 (b p.2 i).1, (b p.2 i).2)

def replicateC (c : W → RectFrame K I J) (p : S × T × W) :
    RectFrame K (S × I) (T × J) :=
  fun i => (blockLift p.1 (c p.2.2 i).1, blockLift p.2.1 (c p.2.2 i).2)

/-- Zero extension of the coordinates of one rectangular cube. -/
def cubeLift (s : S) (t : T) :
    (I × J × Z → K) →ₗ[K] ((S × I) × (T × J) × Z → K) where
  toFun f x := if x.1.1 = s ∧ x.2.1.1 = t then f (x.1.2, x.2.1.2, x.2.2) else 0
  map_add' f g := by funext x; by_cases h : x.1.1 = s ∧ x.2.1.1 = t <;> simp [h]
  map_smul' k f := by funext x; by_cases h : x.1.1 = s ∧ x.2.1.1 = t <;> simp [h]

private def cubeColumn (s : S) (t : T) :
    (U × I × Fin 3 × Fin 3) ⊕ (V × J × Fin 3 × Fin 3) ⊕ (W × Z × Fin 3 × Fin 3) →
    ((T × U) × (S × I) × Fin 3 × Fin 3) ⊕ ((S × V) × (T × J) × Fin 3 × Fin 3) ⊕
      ((S × T × W) × Z × Fin 3 × Fin 3)
  | .inl (u,i,p,q) => .inl ((t,u),(s,i),p,q)
  | .inr (.inl (v,j,p,q)) => .inr (.inl ((s,v),(t,j),p,q))
  | .inr (.inr (w,z,p,q)) => .inr (.inr ((s,t,w),z,p,q))

private theorem cubeLift_col (a : U → RectFrame K J Z) (b : V → RectFrame K I Z)
    (c : W → RectFrame K I J) (s : S) (t : T) (l : _) :
    cubeLift s t (rectCol a b c l) =
      rectCol (replicateA a) (replicateB b) (replicateC c) (cubeColumn s t l) := by
  funext x
  rcases x with ⟨⟨s',i⟩,⟨t',j⟩,z⟩
  rcases l with ⟨u,i',p,q⟩ | (⟨v,j',p,q⟩ | ⟨w,z',p,q⟩)
  all_goals
    have hes : (s = s') ↔ s' = s := eq_comm
    have het : (t = t') ↔ t' = t := eq_comm
    by_cases hs : s' = s <;> by_cases ht : t' = t <;>
      simp [cubeLift, cubeColumn, rectCol, replicateA, replicateB, replicateC, cross,
        indicator, blockLift, hes, het, hs, ht]

/-- Replicating the two factors fills the larger rectangle. Derivative indices in
the absent factor can be chosen in an individual cube. -/
theorem rectSpan_replicate [Fintype S] [Fintype T] (a : U → RectFrame K J Z)
    (b : V → RectFrame K I Z) (c : W → RectFrame K I J) (h : rectSpan a b c = ⊤) :
    rectSpan (replicateA (T := T) a) (replicateB (S := S) b) (replicateC c) = ⊤ := by
  let P := rectSpan (replicateA (T := T) a) (replicateB (S := S) b) (replicateC c)
  have hc (s : S) (t : T) : (⊤ : Submodule K (I × J × Z → K)).map (cubeLift s t) ≤ P := by
    rw [← h, rectSpan, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨l,rfl⟩, rfl⟩
    rw [cubeLift_col]
    exact Submodule.subset_span (Set.mem_range_self _)
  apply top_le_iff.mp
  intro f _
  have hf : f = ∑ s : S, ∑ t : T, cubeLift s t (fun x => f ((s,x.1),(t,x.2.1),x.2.2)) := by
    funext x
    simp [cubeLift, Finset.sum_apply, ite_and]
  rw [hf]
  exact P.sum_mem fun s _ => P.sum_mem fun t _ => hc s t ⟨_, trivial, rfl⟩

omit [DecidableEq J] [DecidableEq Z] in
/-- The replicated A-type frames keep their full row rank. -/
theorem replicateA_independent (a : U → RectFrame K J Z)
    (ha : ∀ p, rectIndependent (a p)) (q : T × U) :
    rectIndependent (replicateA a q) := by
  let f : (((T × J) → K) × (Z → K)) →ₗ[K] (J → K) × (Z → K) :=
    ((LinearMap.pi (fun j => LinearMap.proj (q.1,j))).comp (LinearMap.fst K _ _)).prod
      (LinearMap.snd K _ _)
  apply LinearIndependent.of_comp f
  have he : f ∘ replicateA a q = a q.2 := by
    funext i
    exact Prod.ext (by funext j; exact ite_eq_left rfl) rfl
  rw [he]
  exact ha _

omit [DecidableEq I] [DecidableEq Z] in
theorem replicateB_independent (b : V → RectFrame K I Z)
    (hb : ∀ p, rectIndependent (b p)) (q : S × V) :
    rectIndependent (replicateB b q) :=
  replicateA_independent b hb q

omit [DecidableEq I] [DecidableEq J] in
theorem replicateC_independent (c : W → RectFrame K I J)
    (hc : ∀ p, rectIndependent (c p)) (q : S × T × W) :
    rectIndependent (replicateC c q) := by
  let f : (((S × I) → K) × ((T × J) → K)) →ₗ[K] (I → K) × (J → K) :=
    ((LinearMap.pi (fun i => LinearMap.proj (q.1,i))).comp (LinearMap.fst K _ _)).prod
      ((LinearMap.pi (fun j => LinearMap.proj (q.2.1,j))).comp (LinearMap.snd K _ _))
  apply LinearIndependent.of_comp f
  have he : f ∘ replicateC c q = c q.2.2 := by
    funext i
    exact Prod.ext (by funext j; exact ite_eq_left rfl) (by funext j; exact ite_eq_left rfl)
  rw [he]
  exact hc _

end Replication

/-- Replicate a 9-by-9 witness to three blocks in each of the first two factors. -/
theorem rect27_product (d : ℕ) (h : Rect K d) :
    ∃ (a : Fin 3 × Fin d → RectFrame K (Fin 3 × Fin 9) (Fin d))
      (b : Fin 3 × Fin d → RectFrame K (Fin 3 × Fin 9) (Fin d))
      (c : Fin 3 × Fin 3 × Fin 9 → RectFrame K (Fin 3 × Fin 9) (Fin 3 × Fin 9)),
      (∀ i, rectIndependent (a i)) ∧ (∀ i, rectIndependent (b i)) ∧
      (∀ i, rectIndependent (c i)) ∧ rectSpan a b c = ⊤ := by
  obtain ⟨a,b,c,ha,hb,hc,hs⟩ := h
  exact ⟨replicateA a, replicateB b, replicateC c, replicateA_independent a ha,
    replicateB_independent b hb, replicateC_independent c hc, rectSpan_replicate a b c hs⟩

end

end Trivector
