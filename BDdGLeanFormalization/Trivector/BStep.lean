module

public import BDdGLeanFormalization.Trivector.MixedStep
import Mathlib.LinearAlgebra.Matrix.Notation

/-! # The two-block quotient under ambient extension -/

open Set Set.powersetCard Module

namespace Trivector

@[expose] public section

variable {K : Type*} [Field K]

def oldIndex (n d : ℕ) : Fin n ↪o Fin (n+d) :=
  OrderEmbedding.ofStrictMono (Fin.castAdd d) (fun _ _ h => h)

def newIndex (n d : ℕ) : Fin d ↪o Fin (n+d) :=
  OrderEmbedding.ofStrictMono (Fin.natAdd n) (fun _ _ h => Nat.add_lt_add_left h n)

def newLabel {n d : ℕ} (hn : 54 ≤ n) (t : Fin 27 × Fin 27 × Fin d) :
    Fin 3 → Fin (n+d) :=
  ![⟨t.1.val, by have := t.1.isLt; omega⟩,
    ⟨27+t.2.1.val, by have := t.2.1.isLt; omega⟩, newIndex n d t.2.2]

theorem newLabel_strict {n d : ℕ} (hn : 54 ≤ n) (t : Fin 27 × Fin 27 × Fin d) :
    StrictMono (newLabel hn t) := by
  have hA := t.1.isLt
  have hB := t.2.1.isLt
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i
  · change t.1.val < 27+t.2.1.val
    omega
  · change 27+t.2.1.val < n+t.2.2.val
    omega

/-- Coordinates in the new ABC cube of the two-block quotient. -/
def newQuotientRow {n d : ℕ} (hn : 54 ≤ n) (t : Fin 27 × Fin 27 × Fin d) : keepB (n+d) :=
  let g := OrderEmbedding.ofStrictMono (newLabel hn t) (newLabel_strict hn t)
  ⟨ofFinEmbEquiv g,
    ⟨⟨g 0, (mem_ofFinEmbEquiv_iff_mem_range _ _).mpr ⟨0,rfl⟩, t.1.isLt⟩,
     ⟨g 1, (mem_ofFinEmbEquiv_iff_mem_range _ _).mpr ⟨1,rfl⟩,
      by
        have ht := t.2.1.isLt
        change 27 ≤ 27+t.2.1.val ∧ 27+t.2.1.val < 54
        omega⟩⟩⟩

/-- The old quotient coordinates embed in the larger quotient. -/
def oldQuotientRow (n d : ℕ) (s : keepB n) : keepB (n+d) := by
  refine ⟨embedSupport (oldIndex n d) s.val, ?_⟩
  obtain ⟨⟨i,hi,hA⟩,j,hj,hB⟩ := s.property
  have hm (k : Fin n) (hk : k ∈ s.val) :
      oldIndex n d k ∈ embedSupport (oldIndex n d) s.val := by
    obtain ⟨l,hl⟩ := (mem_range_ofFinEmbEquiv_symm_iff_mem _ _).mpr hk
    exact (mem_ofFinEmbEquiv_iff_mem_range _ _).mpr ⟨l,congrArg (oldIndex n d) hl⟩
  exact ⟨⟨_,hm i hi,hA⟩,_,hm j hj,hB⟩

/-- The B trace from old planes and old derivatives has zero entries in
the new cube. This gives the rank increment from the new-cube projection
without requiring its columns to have zero components in the old quotient. -/
theorem b_specialization_rank {n d : ℕ} {P P₀ : Type*} [Fintype P] [Fintype P₀]
    (hn : 54 ≤ n) (v : P → Frame K (Fin (n+d))) (g : P₀ → P)
    (hzero : ∀ p i j, v (g p) i (newIndex n d j) = 0) :
    (restrictRows (J := keepB n)
      (frameMatrix (fun p i j => v (g p) i (oldIndex n d j)))).rank +
    ((restrictRows (J := keepB (n+d)) (frameMatrix v)).submatrix (newQuotientRow hn) id).rank ≤
    (restrictRows (J := keepB (n+d)) (frameMatrix v)).rank := by
  let A := restrictRows (J := keepB (n+d)) (frameMatrix v)
  let c (p : P₀ × (Fin 3 × Fin n)) := (g p.1,p.2.1,oldIndex n d p.2.2)
  have hc : A.submatrix (oldQuotientRow n d) c = restrictRows (J := keepB n)
      (frameMatrix (fun p i j => v (g p) i (oldIndex n d j))) := by
    ext s p
    exact frameMatrix_trace_entry _ _ _ s.val p
  rw [← hc]
  apply rank_restrict_add_trace
  intro s p
  change frameMatrix v (newQuotientRow hn s).val (g p.1,p.2.1,oldIndex n d p.2.2) = 0
  simp only [frameMatrix, Matrix.of_apply]
  apply Matrix.det_eq_zero_of_column_eq_zero (2 : Fin 3)
  intro l
  rw [Matrix.of_apply]
  have hz : ofFinEmbEquiv.symm (newQuotientRow hn s).val 2 = newIndex n d s.2.2 := by
    change ofFinEmbEquiv.symm (ofFinEmbEquiv
      (OrderEmbedding.ofStrictMono (newLabel hn s) (newLabel_strict hn s))) 2 = _
    rw [Equiv.symm_apply_apply]
    rfl
  rw [hz]
  split
  · have hlt := p.2.2.isLt
    have hne : newIndex n d s.2.2 ≠ oldIndex n d p.2.2 := by
      intro h
      have he : n+s.2.2.val = p.2.2.val := congrArg Fin.val h
      omega
    exact ite_eq_right hne
  · exact hzero _ _ _

/-- The exact rank budget for adjoining the new cube to the old two-block quotient. -/
theorem b_budget_add {n d : ℕ} (hn : 54 ≤ n) :
    729*(n-28)+729*d = 729*(n+d-28) := by
  omega

/-- Laplace expansion for a replacement in a row whose original frame
vanishes in the missing block. The two surviving rows have cyclic order. -/
theorem det_replacement_missing (u v w : Fin 3 → K) (x : K) (m r : Fin 3) :
    (Matrix.of fun i j : Fin 3 =>
      if i = r then (if j = m then x else 0) else (![u,v,w] j) i).det =
      (if m = 1 then -x else x) *
        ((![u,v,w] (if m=0 then 1 else 0)) (r+1) *
         (![u,v,w] (if m=2 then 1 else 2)) (r+2) -
         (![u,v,w] (if m=0 then 1 else 0)) (r+2) *
         (![u,v,w] (if m=2 then 1 else 2)) (r+1)) := by
  fin_cases m <;> fin_cases r <;>
    simp [Matrix.det_fin_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two] <;> ring

/-- The two-block step from a common frame model. The old-frame parameters
are selectable independently inside the parent parameter space, and the
second generic condition supplies the rank in the new cube. -/
theorem b_step_of_frame_model [Infinite K] {n d : ℕ} {σ : Type*} (hn : 54 ≤ n)
    (old : B K n) (g : BPoints n → BPoints (n+d))
    (e : (BPoints n × Fin 3 × Fin n) → σ) (he : Function.Injective e)
    (v : (σ → K) → BPoints (n+d) → Frame K (Fin (n+d)))
    (htrace : ∀ x p i j, v x (g p) i (oldIndex n d j) =
      patternFrame (maskedPattern (bAllowed n)) (x ∘ e) p i j)
    (hzero : ∀ x p i j, v x (g p) i (newIndex n d j) = 0)
    (hcomplete : PolynomialRank.Generic (fun x =>
      (∀ p, LinearIndependent K (v x p)) ∧
      (∀ p i j, ¬ bAllowed (n+d) p j → v x p i j = 0) ∧
      729*d ≤ ((restrictRows (J := keepB (n+d)) (frameMatrix (v x))).submatrix
        (newQuotientRow hn) id).rank)) :
    B K (n+d) := by
  obtain ⟨x, ⟨_,hOld⟩,⟨hfull,hallow,hNew⟩⟩ :=
    (((generic_of_mixedWitness _ _ old).rename e he).and hcomplete).exists
  have ht : patternFrame (maskedPattern (bAllowed n)) (x ∘ e) =
      fun p i j => v x (g p) i (oldIndex n d j) := funext fun p => funext fun i =>
    funext fun j => (htrace x p i j).symm
  rw [ht] at hOld
  have hr := (Nat.add_le_add hOld hNew).trans (b_specialization_rank hn (v x) g (hzero x))
  rw [b_budget_add hn] at hr
  let y : BPoints (n+d) × Fin 3 × Fin (n+d) → K := fun p => v x p.1 p.2.1 p.2.2
  have hy : patternFrame (maskedPattern (bAllowed (n+d))) y = v x := by
    funext p i j
    by_cases hp : bAllowed (n+d) p j
    · simp [patternFrame, maskedPattern, hp, y]
    · simpa [patternFrame, maskedPattern, hp] using (hallow p i j hp).symm
  exact ⟨y, hy ▸ hfull, hy ▸ hr⟩

noncomputable section

private def restrictedSlots {n d : ℕ} (hn : 54 ≤ n) :
    Fin (restrictedCount n) ⊕ (Fin 3 × Fin d) ≃ Fin (restrictedCount (n+d)) :=
  ((Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv).trans
    (finCongr (by unfold restrictedCount; omega))

private def freeSlots : Fin 3 × Fin 3 × Fin 9 ≃ Fin 81 :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

private def oldSlotMap {n d : ℕ} (hn : 54 ≤ n) : BPoints n → BPoints (n+d)
  | .inl i => .inl (restrictedSlots hn (.inl i))
  | .inr (.inl i) => .inr (.inl (restrictedSlots hn (.inl i)))
  | .inr (.inr i) => .inr (.inr i)

private theorem oldSlotMap_injective {n d : ℕ} (hn : 54 ≤ n) :
    Function.Injective (oldSlotMap (d := d) hn) := by
  rintro (i | i | i) (j | j | j) h <;> simp_all [oldSlotMap]

private def oldSlot {n d : ℕ} (hn : 54 ≤ n) : BPoints (n+d) → Prop
  | .inl p => ((restrictedSlots hn).symm p).isLeft
  | .inr (.inl p) => ((restrictedSlots hn).symm p).isLeft
  | .inr (.inr _) => True

private def stepAllowed {n d : ℕ} (hn : 54 ≤ n) (p : BPoints (n+d)) (j : Fin (n+d)) :
    Prop := bAllowed (n+d) p j ∧ (oldSlot hn p → j.val < n)

private instance {n d : ℕ} (hn : 54 ≤ n) : DecidableRel (stepAllowed (d := d) hn) :=
  fun p j => Classical.propDecidable (stepAllowed hn p j)

private theorem oldSlot_image {n d : ℕ} (hn : 54 ≤ n) (p : BPoints n) :
    oldSlot hn (oldSlotMap (d := d) hn p) := by
  rcases p with i | i | i <;> simp [oldSlot, oldSlotMap]

private theorem stepAllowed_old {n d : ℕ} (hn : 54 ≤ n) (p : BPoints n) (j : Fin n) :
    stepAllowed hn (oldSlotMap (d := d) hn p) (oldIndex n d j) ↔ bAllowed n p j := by
  have hj : (oldIndex n d j).val < n := j.isLt
  rcases p with i | i | i <;>
    simp [stepAllowed, oldSlotMap, bAllowed, inLeftBlock, inRightBlock, hj] <;> rfl

private def leftCoord {n d : ℕ} (hn : 54 ≤ n) : Fin 27 ↪ Fin (n+d) :=
  ⟨fun j => ⟨j.val, by have := j.isLt; omega⟩, fun _ _ h => Fin.ext (congrArg (Fin.val : Fin (n+d) → ℕ) h)⟩

private def rightCoord {n d : ℕ} (hn : 54 ≤ n) : Fin 27 ↪ Fin (n+d) :=
  ⟨fun j => ⟨27+j.val, by have := j.isLt; omega⟩, by
    intro i j h
    apply Fin.ext
    have he : 27+i.val = 27+j.val := congrArg Fin.val h
    omega⟩

private def leftBlock {n d : ℕ} (hn : 54 ≤ n) : Fin 3 × Fin 9 ↪ Fin (n+d) :=
  finProdFinEquiv.toEmbedding.trans (leftCoord hn)

private def rightBlock {n d : ℕ} (hn : 54 ≤ n) : Fin 3 × Fin 9 ↪ Fin (n+d) :=
  finProdFinEquiv.toEmbedding.trans (rightCoord hn)

private theorem leftBlock_bounds {n d : ℕ} (hn : 54 ≤ n) (j : Fin 3 × Fin 9) :
    (leftBlock (d := d) hn j).val < 27 :=
  ((finProdFinEquiv j : Fin 27)).isLt

private theorem rightBlock_bounds {n d : ℕ} (hn : 54 ≤ n) (j : Fin 3 × Fin 9) :
    27 ≤ (rightBlock (d := d) hn j).val ∧ (rightBlock (d := d) hn j).val < 54 := by
  change 27 ≤ 27+(finProdFinEquiv j).val ∧ 27+(finProdFinEquiv j).val < 54
  have h := (finProdFinEquiv j).isLt
  omega

private theorem newIndex_lower {n d : ℕ} (j : Fin d) : n ≤ (newIndex n d j).val := by
  change n ≤ n+j.val
  omega

private theorem left_ne_right {n d : ℕ} (hn : 54 ≤ n) (i j : Fin 3 × Fin 9) :
    leftBlock (d := d) hn i ≠ rightBlock hn j := by
  intro h
  have hi := leftBlock_bounds (d := d) hn i
  have hj := (rightBlock_bounds (d := d) hn j).1
  rw [h] at hi
  omega

private theorem left_ne_new {n d : ℕ} (hn : 54 ≤ n) (i : Fin 3 × Fin 9) (j : Fin d) :
    leftBlock hn i ≠ newIndex n d j := by
  intro h
  have hi := leftBlock_bounds (d := d) hn i
  rw [h] at hi
  have hj := newIndex_lower (n := n) j
  omega

private theorem right_ne_new {n d : ℕ} (hn : 54 ≤ n) (i : Fin 3 × Fin 9) (j : Fin d) :
    rightBlock hn i ≠ newIndex n d j := by
  intro h
  have hi := (rightBlock_bounds (d := d) hn i).2
  rw [h] at hi
  have hj := newIndex_lower (n := n) j
  omega

/-- Insert a two-block frame into ambient coordinates, extending by zero. -/
private def insertFrame {I J V : Type*} (l : I ↪ V) (r : J ↪ V)
    (f : RectFrame K I J) : Frame K V :=
  fun i => Function.extend (Sum.elim l r) (Sum.elim (f i).1 (f i).2) 0

private theorem insertCoords_injective {I J V : Type*} (l : I ↪ V) (r : J ↪ V)
    (hd : ∀ i j, l i ≠ r j) : Function.Injective (Sum.elim l r) := by
  rintro (i | i) (j | j) h
  · exact congrArg Sum.inl (l.injective h)
  · exact (hd i j h).elim
  · exact (hd j i h.symm).elim
  · exact congrArg Sum.inr (r.injective h)

private theorem insertFrame_left {I J V : Type*} {l : I ↪ V} {r : J ↪ V}
    (hd : ∀ i j, l i ≠ r j) (f : RectFrame K I J) (i : Fin 3) (x : I) :
    insertFrame l r f i (l x) = (f i).1 x :=
  (insertCoords_injective l r hd).extend_apply _ _ (Sum.inl x)

private theorem insertFrame_right {I J V : Type*} {l : I ↪ V} {r : J ↪ V}
    (hd : ∀ i j, l i ≠ r j) (f : RectFrame K I J) (i : Fin 3) (x : J) :
    insertFrame l r f i (r x) = (f i).2 x :=
  (insertCoords_injective l r hd).extend_apply _ _ (Sum.inr x)

private theorem insertFrame_zero {I J V : Type*} {l : I ↪ V} {r : J ↪ V}
    (f : RectFrame K I J) (i : Fin 3) (x : V)
    (hl : ∀ y, l y ≠ x) (hr : ∀ y, r y ≠ x) : insertFrame l r f i x = 0 := by
  apply Function.extend_apply'
  rintro ⟨y | y, h⟩
  · exact hl y h
  · exact hr y h

private theorem insertFrame_independent {I J V : Type*} {l : I ↪ V} {r : J ↪ V}
    (hd : ∀ i j, l i ≠ r j) {f : RectFrame K I J} (hf : rectIndependent f) :
    LinearIndependent K (insertFrame l r f) := by
  let project : (V → K) →ₗ[K] (I → K) × (J → K) :=
    (LinearMap.pi fun i => LinearMap.proj (l i)).prod (LinearMap.pi fun j => LinearMap.proj (r j))
  apply LinearIndependent.of_comp project
  have he : project ∘ insertFrame l r f = f := by
    funext i
    exact Prod.ext (funext (insertFrame_left hd f i)) (funext (insertFrame_right hd f i))
  rw [he]
  exact hf

private def coordinatePlane (K : Type*) [Field K] : Frame K (Fin 3 × Fin 9) :=
  fun i => Pi.single (i, 0) 1

private theorem coordinatePlane_independent : LinearIndependent K (coordinatePlane K) :=
  (Pi.linearIndependent_single_one (Fin 3 × Fin 9) K).comp _ (fun _ _ h => congrArg Prod.fst h)

private theorem coordinateRect_independent {J : Type*} :
    rectIndependent (fun i : Fin 3 => (coordinatePlane K i, (0 : J → K))) := by
  exact coordinatePlane_independent.of_comp (LinearMap.fst K _ _)

private def restrictedFrames {n d : ℕ} (hn : 54 ≤ n)
    (block : Fin 3 × Fin 9 ↪ Fin (n+d))
    (a : Fin 3 × Fin d → RectFrame K (Fin 3 × Fin 9) (Fin d))
    (p : Fin (restrictedCount (n+d))) : Frame K (Fin (n+d)) :=
  Sum.elim
    (fun _ => insertFrame block (newIndex n d).toEmbedding (fun i => (coordinatePlane K i, 0)))
    (fun q => insertFrame block (newIndex n d).toEmbedding (a q))
    ((restrictedSlots hn).symm p)

private def cubeFrames {n d : ℕ} (hn : 54 ≤ n)
    (a b : Fin 3 × Fin d → RectFrame K (Fin 3 × Fin 9) (Fin d))
    (c : Fin 3 × Fin 3 × Fin 9 → RectFrame K (Fin 3 × Fin 9) (Fin 3 × Fin 9)) :
    BPoints (n+d) → Frame K (Fin (n+d)) :=
  Sum.elim (restrictedFrames hn (rightBlock hn) a)
    (Sum.elim (restrictedFrames hn (leftBlock hn) b)
      (fun p => insertFrame (leftBlock hn) (rightBlock hn) (c (freeSlots.symm p))))

private theorem cubeFrames_independent {n d : ℕ} (hn : 54 ≤ n)
    {a b : Fin 3 × Fin d → RectFrame K (Fin 3 × Fin 9) (Fin d)}
    {c : Fin 3 × Fin 3 × Fin 9 → RectFrame K (Fin 3 × Fin 9) (Fin 3 × Fin 9)}
    (ha : ∀ q, rectIndependent (a q)) (hb : ∀ q, rectIndependent (b q))
    (hc : ∀ q, rectIndependent (c q)) (p : BPoints (n+d)) :
    LinearIndependent K (cubeFrames hn a b c p) := by
  rcases p with p | p | p
  · cases hp : (restrictedSlots hn).symm p with
    | inl q =>
      simpa only [cubeFrames, Sum.elim_inl, restrictedFrames, hp] using
        insertFrame_independent (right_ne_new hn) (coordinateRect_independent (K := K) (J := Fin d))
    | inr q =>
      simpa only [cubeFrames, Sum.elim_inl, Sum.elim_inr, restrictedFrames, hp] using
        insertFrame_independent (right_ne_new hn) (ha q)
  · cases hp : (restrictedSlots hn).symm p with
    | inl q =>
      simpa only [cubeFrames, Sum.elim_inl, Sum.elim_inr, restrictedFrames, hp] using
        insertFrame_independent (left_ne_new hn) (coordinateRect_independent (K := K) (J := Fin d))
    | inr q =>
      simpa only [cubeFrames, Sum.elim_inl, Sum.elim_inr, restrictedFrames, hp] using
        insertFrame_independent (left_ne_new hn) (hb q)
  · exact insertFrame_independent (left_ne_right hn) (hc _)

private theorem insertFrame_respects {I J V : Type*} {l : I ↪ V} {r : J ↪ V}
    (hd : ∀ i j, l i ≠ r j) (f : RectFrame K I J) (i : Fin 3)
    {allowed : V → Prop}
    (hl : ∀ x, (f i).1 x ≠ 0 → allowed (l x)) (hr : ∀ x, (f i).2 x ≠ 0 → allowed (r x))
    (j : V) (hj : ¬ allowed j) : insertFrame l r f i j = 0 := by
  by_cases h₁ : ∃ x, l x = j
  · obtain ⟨x,rfl⟩ := h₁
    exact (insertFrame_left hd f i x).trans (not_not.mp (fun h => hj (hl x h)))
  by_cases h₂ : ∃ x, r x = j
  · obtain ⟨x,rfl⟩ := h₂
    exact (insertFrame_right hd f i x).trans (not_not.mp (fun h => hj (hr x h)))
  exact insertFrame_zero f i j (fun x h => h₁ ⟨x,h⟩) (fun x h => h₂ ⟨x,h⟩)

private theorem cubeFrames_allowed {n d : ℕ} (hn : 54 ≤ n)
    (a b : Fin 3 × Fin d → RectFrame K (Fin 3 × Fin 9) (Fin d))
    (c : Fin 3 × Fin 3 × Fin 9 → RectFrame K (Fin 3 × Fin 9) (Fin 3 × Fin 9))
    (p : BPoints (n+d)) (i : Fin 3) (j : Fin (n+d)) (hj : ¬ stepAllowed hn p j) :
    cubeFrames hn a b c p i j = 0 := by
  rcases p with p | p | p
  · cases hp : (restrictedSlots hn).symm p with
    | inl q =>
      simp only [cubeFrames, Sum.elim_inl, restrictedFrames, hp]
      refine insertFrame_respects (right_ne_new hn) _ i (fun x _ => ?_) (fun x hx => ?_) j hj
      · have hx := (rightBlock_bounds (d := d) hn x)
        simp [stepAllowed, bAllowed, inLeftBlock, oldSlot, hp]
        omega
      · exact (hx rfl).elim
    | inr q =>
      simp only [cubeFrames, Sum.elim_inl, restrictedFrames, hp]
      refine insertFrame_respects (right_ne_new hn) _ i (fun x _ => ?_) (fun x _ => ?_) j hj
      · have hx := (rightBlock_bounds (d := d) hn x).1
        simp [stepAllowed, bAllowed, inLeftBlock, oldSlot, hp]
        omega
      · have hx := newIndex_lower (n := n) x
        simp [stepAllowed, bAllowed, inLeftBlock, oldSlot, hp]
        omega
  · cases hp : (restrictedSlots hn).symm p with
    | inl q =>
      simp only [cubeFrames, Sum.elim_inl, Sum.elim_inr, restrictedFrames, hp]
      refine insertFrame_respects (left_ne_new hn) _ i (fun x _ => ?_) (fun x hx => ?_) j hj
      · have hx := leftBlock_bounds (d := d) hn x
        simp [stepAllowed, bAllowed, inRightBlock, oldSlot, hp]
        omega
      · exact (hx rfl).elim
    | inr q =>
      simp only [cubeFrames, Sum.elim_inl, Sum.elim_inr, restrictedFrames, hp]
      refine insertFrame_respects (left_ne_new hn) _ i (fun x _ => ?_) (fun x _ => ?_) j hj
      · have hx := leftBlock_bounds (d := d) hn x
        simp [stepAllowed, bAllowed, inRightBlock, oldSlot, hp]
        omega
      · have hx := newIndex_lower (n := n) x
        simp [stepAllowed, bAllowed, inRightBlock, oldSlot, hp]
        omega
  · simp only [cubeFrames, Sum.elim_inr]
    refine insertFrame_respects (left_ne_right hn) _ i (fun x _ => ?_) (fun x _ => ?_) j hj
    · have hx := leftBlock_bounds (d := d) hn x
      simp [stepAllowed, bAllowed, oldSlot]
      omega
    · have hx := (rightBlock_bounds (d := d) hn x).2
      simp [stepAllowed, bAllowed, oldSlot]
      omega

private abbrev Cube (d : ℕ) := (Fin 3 × Fin 9) × (Fin 3 × Fin 9) × Fin d

private def cubeRow {d : ℕ} (t : Cube d) : Fin 27 × Fin 27 × Fin d :=
  (finProdFinEquiv t.1, finProdFinEquiv t.2.1, t.2.2)

private def cubeCoord {n d : ℕ} (hn : 54 ≤ n) (t : Cube d) : Fin 3 → Fin (n+d) :=
  ![leftBlock hn t.1, rightBlock hn t.2.1, newIndex n d t.2.2]

private theorem cubeCoord_eq {n d : ℕ} (hn : 54 ≤ n) (t : Cube d) :
    ofFinEmbEquiv.symm (newQuotientRow hn (cubeRow t)).val = cubeCoord hn t := by
  change (ofFinEmbEquiv.symm (ofFinEmbEquiv _)).toFun = _
  rw [Equiv.symm_apply_apply]
  funext i
  fin_cases i <;> rfl

private theorem cubeCoord_ne {n d : ℕ} (hn : 54 ≤ n) (t t' : Cube d) {i j : Fin 3}
    (h : i ≠ j) : cubeCoord hn t i ≠ cubeCoord hn t' j := by
  fin_cases i <;> fin_cases j
  · exact (h rfl).elim
  · exact left_ne_right hn _ _
  · exact left_ne_new hn _ _
  · exact (left_ne_right hn _ _).symm
  · exact (h rfl).elim
  · exact right_ne_new hn _ _
  · exact (left_ne_new hn _ _).symm
  · exact (right_ne_new hn _ _).symm
  · exact (h rfl).elim

private def cubeMatrix {n d : ℕ} (hn : 54 ≤ n) (v : BPoints (n+d) → Frame K (Fin (n+d))) :=
  (restrictRows (J := keepB (n+d)) (frameMatrix v)).submatrix (newQuotientRow hn ∘ cubeRow) id

/-- A replacement in the missing block gives the signed cross wedge on the two occupied blocks. -/
private theorem cubeMatrix_entry {n d : ℕ} (hn : 54 ≤ n)
    (v : BPoints (n+d) → Frame K (Fin (n+d))) (p : BPoints (n+d))
    (t t' : Cube d) (m r : Fin 3) (hzero : ∀ i, v p i (cubeCoord hn t m) = 0) :
    cubeMatrix hn v t (p,r,cubeCoord hn t' m) =
      (if m = 1 then -indicator (cubeCoord hn t' m) (cubeCoord hn t m)
       else indicator (cubeCoord hn t' m) (cubeCoord hn t m)) *
        (v p (r+1) (cubeCoord hn t (if m=0 then 1 else 0)) *
           v p (r+2) (cubeCoord hn t (if m=2 then 1 else 2)) -
         v p (r+2) (cubeCoord hn t (if m=0 then 1 else 0)) *
           v p (r+1) (cubeCoord hn t (if m=2 then 1 else 2))) := by
  let u (j : Fin 3) (i : Fin 3) := v p i (cubeCoord hn t j)
  have huv (i j : Fin 3) : (![u 0,u 1,u 2] j) i = u j i := by
    fin_cases j <;> rfl
  let x : K := indicator (cubeCoord hn t' m) (cubeCoord hn t m)
  have he : cubeMatrix hn v t (p,r,cubeCoord hn t' m) =
      (Matrix.of fun i j : Fin 3 => if i = r then (if j = m then x else 0)
        else (![u 0,u 1,u 2] j) i).det := by
    change (frameMatrix v) (newQuotientRow hn (cubeRow t)).val _ = _
    simp only [frameMatrix, Matrix.of_apply, cubeCoord_eq]
    congr 1
    ext i j
    simp only [Matrix.of_apply, huv]
    by_cases hi : i = r <;> by_cases hj : j = m
    · subst j
      simp [hi, x, indicator, eq_comm]
    · simp [hi, hj, cubeCoord_ne hn t t' hj]
    · subst j
      simp [hi, u, hzero]
    · simp [hi, u]
  rw [he, det_replacement_missing]
  simp only [huv, u, x]

private theorem indicator_embedding {I J : Type*} [DecidableEq I] [DecidableEq J]
    (f : I ↪ J) (i j : I) : indicator (K := K) (f i) (f j) = indicator i j := by
  simp [indicator, f.injective.eq_iff]

private theorem cyclic_rectCols {n d : ℕ} (hn : 54 ≤ n)
    (a b : Fin 3 × Fin d → RectFrame K (Fin 3 × Fin 9) (Fin d))
    (c : Fin 3 × Fin 3 × Fin 9 → RectFrame K (Fin 3 × Fin 9) (Fin 3 × Fin 9))
    (r : Fin 3) :
    let N := cubeMatrix hn (cubeFrames hn a b c)
    (∀ p i, rectCol a b c (.inl (p,i,r+1,r+2)) =
      N.col (.inl (restrictedSlots hn (.inr p)),r,leftBlock hn i)) ∧
    (∀ p j, rectCol a b c (.inr (.inl (p,j,r+1,r+2))) =
      -N.col (.inr (.inl (restrictedSlots hn (.inr p))),r,rightBlock hn j)) ∧
    (∀ p z, rectCol a b c (.inr (.inr (p,z,r+1,r+2))) =
      N.col (.inr (.inr (freeSlots p)),r,newIndex n d z)) := by
  let v := cubeFrames hn a b c
  refine ⟨?_, ?_, ?_⟩
  · intro p i
    funext t
    let s : BPoints (n+d) := .inl (restrictedSlots hn (.inr p))
    have hv : v s = insertFrame (rightBlock hn) (newIndex n d).toEmbedding (a p) := by
      simp [v, s, cubeFrames, restrictedFrames]
    have hz (k : Fin 3) : v s k (cubeCoord hn t 0) = 0 := by
      rw [hv]
      exact insertFrame_zero _ k _ (fun j => (left_ne_right hn _ j).symm)
        (fun z => (left_ne_new hn _ z).symm)
    change rectCol a b c (.inl (p,i,r+1,r+2)) t =
      cubeMatrix hn v t (s,r,cubeCoord hn (i,t.2) 0)
    rw [cubeMatrix_entry hn v s t (i,t.2) 0 r hz, hv]
    have hZ (k : Fin 3) : insertFrame (rightBlock hn) (newIndex n d).toEmbedding (a p)
        k (newIndex n d t.2.2) = (a p k).2 t.2.2 :=
      insertFrame_right (right_ne_new hn) (a p) k t.2.2
    simp [rectCol, cross, cubeCoord, indicator_embedding, insertFrame_left (right_ne_new hn), hZ]
  · intro p j
    funext t
    let s : BPoints (n+d) := .inr (.inl (restrictedSlots hn (.inr p)))
    have hv : v s = insertFrame (leftBlock hn) (newIndex n d).toEmbedding (b p) := by
      simp [v, s, cubeFrames, restrictedFrames]
    have hz (k : Fin 3) : v s k (cubeCoord hn t 1) = 0 := by
      rw [hv]
      exact insertFrame_zero _ k _ (fun i => left_ne_right hn i _)
        (fun z => (right_ne_new hn _ z).symm)
    change rectCol a b c (.inr (.inl (p,j,r+1,r+2))) t =
      -(cubeMatrix hn v t (s,r,cubeCoord hn (t.1,j,t.2.2) 1))
    rw [cubeMatrix_entry hn v s t (t.1,j,t.2.2) 1 r hz, hv]
    have hZ (k : Fin 3) : insertFrame (leftBlock hn) (newIndex n d).toEmbedding (b p)
        k (newIndex n d t.2.2) = (b p k).2 t.2.2 :=
      insertFrame_right (left_ne_new hn) (b p) k t.2.2
    simp [rectCol, cross, cubeCoord, indicator_embedding, insertFrame_left (left_ne_new hn), hZ]
  · intro p z
    funext t
    let s : BPoints (n+d) := .inr (.inr (freeSlots p))
    have hv : v s = insertFrame (leftBlock hn) (rightBlock hn) (c p) := by
      simp [v, s, cubeFrames]
    have hz (k : Fin 3) : v s k (cubeCoord hn t 2) = 0 := by
      rw [hv]
      exact insertFrame_zero _ k _ (fun i => left_ne_new hn i _)
        (fun j => right_ne_new hn j _)
    change rectCol a b c (.inr (.inr (p,z,r+1,r+2))) t =
      cubeMatrix hn v t (s,r,cubeCoord hn (t.1,t.2.1,z) 2)
    rw [cubeMatrix_entry hn v s t (t.1,t.2.1,z) 2 r hz, hv]
    have hZ : indicator (K := K) (newIndex n d z) (newIndex n d t.2.2) =
        indicator z t.2.2 :=
      indicator_embedding (newIndex n d).toEmbedding z t.2.2
    simp [rectCol, cross, cubeCoord, hZ,
      insertFrame_left (left_ne_right hn), insertFrame_right (left_ne_right hn)]

private theorem alternating_mem {E : Type*} [AddCommGroup E] [Module K E]
    (S : Submodule K E) (f : Fin 3 → Fin 3 → E)
    (diag : ∀ p, f p p = 0) (swap : ∀ p q, f p q = -f q p)
    (cyclic : ∀ r : Fin 3, f (r+1) (r+2) ∈ S) (p q : Fin 3) : f p q ∈ S := by
  have pairs : ∀ p q : Fin 3, p = q ∨
      (∃ r : Fin 3, p = r+1 ∧ q = r+2) ∨ (∃ r : Fin 3, q = r+1 ∧ p = r+2) := by decide
  rcases pairs p q with rfl | ⟨r,rfl,rfl⟩ | ⟨r,rfl,rfl⟩
  · rw [diag]
    exact S.zero_mem
  · exact cyclic _
  · rw [swap]
    exact S.neg_mem (cyclic _)

private theorem cube_rank {n d : ℕ} (hn : 54 ≤ n)
    (a b : Fin 3 × Fin d → RectFrame K (Fin 3 × Fin 9) (Fin d))
    (c : Fin 3 × Fin 3 × Fin 9 → RectFrame K (Fin 3 × Fin 9) (Fin 3 × Fin 9))
    (h : rectSpan a b c = ⊤) :
    729*d ≤ ((restrictRows (J := keepB (n+d)) (frameMatrix (cubeFrames hn a b c))).submatrix
      (newQuotientRow hn) id).rank := by
  let N := cubeMatrix hn (cubeFrames hn a b c)
  let S := Submodule.span K (Set.range N.col)
  have hcyc (u : _) : N.col u ∈ S := Submodule.subset_span (Set.mem_range_self _)
  have hle : rectSpan a b c ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨(⟨p,i,u,v⟩ | (⟨p,j,u,v⟩ | ⟨p,z,u,v⟩)),rfl⟩
    · apply alternating_mem S (fun u v => rectCol a b c (.inl (p,i,u,v))) _ _ _ u v
      · intro u
        funext t
        simp [rectCol, cross]
      · intro u v
        funext t
        simp [rectCol, cross, Pi.neg_apply]
        ring
      · intro r
        rw [(cyclic_rectCols hn a b c r).1]
        exact hcyc _
    · apply alternating_mem S (fun u v => rectCol a b c (.inr (.inl (p,j,u,v)))) _ _ _ u v
      · intro u
        funext t
        simp [rectCol, cross]
      · intro u v
        funext t
        simp [rectCol, cross, Pi.neg_apply]
        ring
      · intro r
        rw [(cyclic_rectCols hn a b c r).2.1]
        exact S.neg_mem (hcyc _)
    · apply alternating_mem S (fun u v => rectCol a b c (.inr (.inr (p,z,u,v)))) _ _ _ u v
      · intro u
        funext t
        simp [rectCol, cross]
      · intro u v
        funext t
        simp [rectCol, cross, Pi.neg_apply]
        ring
      · intro r
        rw [(cyclic_rectCols hn a b c r).2.2]
        exact hcyc _
  have hS : S = ⊤ := top_le_iff.mp (h ▸ hle)
  have hr : N.rank = 729*d := by
    rw [Matrix.rank_eq_finrank_span_cols, show Submodule.span K (Set.range N.col) = ⊤ from hS,
      finrank_top, Module.finrank_fintype_fun_eq_card]
    simp [Cube, Fintype.card_prod, ← Nat.mul_assoc]
  let A := (restrictRows (J := keepB (n+d)) (frameMatrix (cubeFrames hn a b c))).submatrix
    (newQuotientRow hn) id
  have hsub : A.submatrix cubeRow id = N := rfl
  have hle := Matrix.rank_submatrix_le A cubeRow id
  rw [hsub, hr] at hle
  exact hle

/-- A rectangular witness extends the balanced two-block cubic system.
The step is valid for any step size admitting the rectangular rank. -/
theorem b_step [Infinite K] {n d : ℕ} (hn : 54 ≤ n) (old : B K n) (rect : Rect K d) :
    B K (n+d) := by
  obtain ⟨a,b,c,ha,hb,hc,hs⟩ := rect27_product d rect
  let ptn := maskedPattern (stepAllowed (d := d) hn)
  let v (x : BPoints (n+d) × Fin 3 × Fin (n+d) → K) := patternFrame ptn x
  let w := cubeFrames hn a b c
  let x₀ : BPoints (n+d) × Fin 3 × Fin (n+d) → K := fun p => w p.1 p.2.1 p.2.2
  have hw : v x₀ = w := by
    funext p i j
    by_cases h : stepAllowed hn p j
    · simp [v, ptn, patternFrame, maskedPattern, h, x₀]
    · simpa [v, ptn, patternFrame, maskedPattern, h] using (cubeFrames_allowed hn a b c p i j h).symm
  have hfull : PolynomialRank.Generic (fun x => ∀ p, LinearIndependent K (v x p)) := by
    have h : MixedWitness (K := K) ptn (keepB (n+d)) 0 :=
      ⟨x₀, by rw [show patternFrame ptn x₀ = w from hw]; exact cubeFrames_independent hn ha hb hc,
        Nat.zero_le _⟩
    exact (generic_of_mixedWitness _ _ h).mono (fun _ hx => hx.1)
  let N := (restrictRows (J := keepB (n+d)) (polynomialFrameMatrix (K := K) ptn)).submatrix
    (newQuotientRow hn) id
  have hEval (x : BPoints (n+d) × Fin 3 × Fin (n+d) → K) :
      N.map (MvPolynomial.eval x) =
        (restrictRows (J := keepB (n+d)) (frameMatrix (v x))).submatrix (newQuotientRow hn) id := by
    change (restrictRows (J := keepB (n+d))
      ((polynomialFrameMatrix ptn).map (MvPolynomial.eval x))).submatrix (newQuotientRow hn) id = _
    rw [eval_polynomialFrameMatrix]
  have hr₀ : 729*d ≤ (N.map (MvPolynomial.eval x₀)).rank := by
    rw [hEval, hw]
    exact cube_rank hn a b c hs
  have hr := (PolynomialRank.generic_rank_ge N hr₀).mono (fun x hx => by rwa [hEval] at hx)
  let e (p : BPoints n × Fin 3 × Fin n) :=
    (oldSlotMap (d := d) hn p.1,p.2.1,oldIndex n d p.2.2)
  have he : Function.Injective e := by
    intro p q h
    exact Prod.ext (oldSlotMap_injective hn (congrArg Prod.fst h))
      (Prod.ext (congrArg (fun t => t.2.1) h)
        ((oldIndex n d).injective (congrArg (fun t => t.2.2) h)))
  apply b_step_of_frame_model hn old (oldSlotMap hn) e he v
  · intro x p i j
    by_cases hp : bAllowed n p j <;>
      simp [v, ptn, patternFrame, maskedPattern, stepAllowed_old, e, hp]
  · intro x p i j
    have hj : ¬ stepAllowed hn (oldSlotMap hn p) (newIndex n d j) :=
      fun h => (Nat.not_lt_of_ge (newIndex_lower j)) (h.2 (oldSlot_image hn p))
    simp [v, ptn, patternFrame, maskedPattern, hj]
  · refine (hfull.and hr).mono (fun x hx => ⟨hx.1, ?_, hx.2⟩)
    intro p i j hp
    have h : ¬ stepAllowed hn p j := fun h => hp h.1
    simp [v, ptn, patternFrame, maskedPattern, h]

end

/-- The tangent of a frame supported in the common block has zero image in
the two-block quotient. A replacement can supply at most one missed index. -/
theorem common_block_column_zero {n : ℕ} {P : Type*} (v : P → Frame K (Fin n))
    (p : P) (h : ∀ i j, inLeftBlock j ∨ inRightBlock j → v p i j = 0)
    (s : keepB n) (i : Fin 3) (j : Fin n) : frameMatrix v s.val (p,i,j) = 0 := by
  obtain ⟨⟨a,ha,hA⟩,b,hb,hB⟩ := s.property
  have hab : a ≠ b := by
    intro he
    have h1 : a.val < 27 := hA
    have h2 : 27 ≤ b.val := hB.1
    rw [he] at h1
    omega
  obtain ⟨k,hk,hk',hk''⟩ :
      ∃ k : Fin n, k ∈ s.val ∧ k ≠ j ∧ (inLeftBlock k ∨ inRightBlock k) := by
    by_cases hja : a=j
    · exact ⟨b,hb, fun hjb => hab (hja.trans hjb.symm),Or.inr hB⟩
    · exact ⟨a,ha,hja,Or.inl hA⟩
  obtain ⟨l,hl⟩ := (mem_range_ofFinEmbEquiv_symm_iff_mem s.val k).mpr hk
  simp only [frameMatrix, Matrix.of_apply]
  apply Matrix.det_eq_zero_of_column_eq_zero l
  intro q
  rw [Matrix.of_apply, hl]
  split
  · rfl
  · exact h q _ hk''

end

end Trivector
