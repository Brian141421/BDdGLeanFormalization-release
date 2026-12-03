module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Polynomial nonvanishing and maximum matrix rank
-/

open Module MvPolynomial

namespace PolynomialRank

@[expose] public section

variable {K σ τ : Type*} [Field K]

/-- A property holds on a principal nonvanishing locus of a nonzero polynomial. -/
def Generic (P : (σ → K) → Prop) : Prop :=
  ∃ p : MvPolynomial σ K, p ≠ 0 ∧ ∀ x, eval x p ≠ 0 → P x

theorem Generic.mono {P Q : (σ → K) → Prop} (h : Generic P) (hPQ : ∀ x, P x → Q x) :
    Generic Q := by
  obtain ⟨p, hp, h⟩ := h
  exact ⟨p, hp, fun x hx => hPQ x (h x hx)⟩

theorem Generic.and {P Q : (σ → K) → Prop} (hP : Generic P) (hQ : Generic Q) :
    Generic (fun x => P x ∧ Q x) := by
  obtain ⟨p, hp, hP⟩ := hP
  obtain ⟨q, hq, hQ⟩ := hQ
  exact ⟨p * q, mul_ne_zero hp hq, fun x hx => by
    rw [map_mul] at hx
    exact ⟨hP x (left_ne_zero_of_mul hx), hQ x (right_ne_zero_of_mul hx)⟩⟩

theorem Generic.of_forall {P : (σ → K) → Prop} (h : ∀ x, P x) : Generic P :=
  ⟨1, one_ne_zero, fun x _ => h x⟩

theorem exists_eval_ne_zero [Infinite K] {p : MvPolynomial σ K} (hp : p ≠ 0) :
    ∃ x, eval x p ≠ 0 := by
  by_contra! h
  exact hp (MvPolynomial.funext fun x => by rw [h x, map_zero])

theorem Generic.exists [Infinite K] {P : (σ → K) → Prop} (h : Generic P) : ∃ x, P x := by
  obtain ⟨p, hp, h⟩ := h
  obtain ⟨x, hx⟩ := exists_eval_ne_zero hp
  exact ⟨x, h x hx⟩

/-- Pullback along independently selectable coordinates preserves genericity. -/
theorem Generic.rename {P : (σ → K) → Prop} (h : Generic P) (e : σ → τ) (he : Function.Injective e) :
    Generic (fun x => P (x ∘ e)) := by
  obtain ⟨p, hp, h⟩ := h
  exact ⟨MvPolynomial.rename e p, fun hz => hp ((rename_injective _ he) (hz.trans (map_zero _).symm)),
    fun x hx => h _ (by simpa [eval_rename] using hx)⟩

/-- Finite intersections of generic properties are generic. -/
theorem Generic.forall_finset {ι : Type*} (s : Finset ι) (P : ι → (σ → K) → Prop)
    (h : ∀ i ∈ s, Generic (P i)) : Generic (fun x => ∀ i ∈ s, P i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Generic.of_forall (by simp)
  | @insert i s hi ih =>
    exact ((h i (Finset.mem_insert_self _ _)).and
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))).mono fun _ hx =>
        (Finset.forall_mem_insert _ _ _).2 hx

theorem Generic.forall_fintype {ι : Type*} [Fintype ι] (P : ι → (σ → K) → Prop)
    (h : ∀ i, Generic (P i)) : Generic (fun x => ∀ i, P i x) :=
  (Generic.forall_finset Finset.univ P (fun i _ => h i)).mono fun _ hx i =>
    hx i (Finset.mem_univ i)

/-- Substitute constants for one set of variables, leaving the other set independent. -/
noncomputable def specializeLeft (x : σ → K) (p : MvPolynomial (σ ⊕ τ) K) : MvPolynomial τ K :=
  eval₂Hom C (Sum.elim (C ∘ x) X) p

@[simp] theorem eval_specializeLeft (x : σ → K) (y : τ → K) (p : MvPolynomial (σ ⊕ τ) K) :
    eval y (specializeLeft x p) = eval (Sum.elim x y) p := by
  rw [specializeLeft, map_eval₂Hom]
  have hc : (eval y).comp C = RingHom.id K := RingHom.ext fun a => eval_C a
  have hf : (fun i => eval y (Sum.elim (C ∘ x) X i)) = Sum.elim x y := by
    funext i
    cases i <;> simp
  rw [hc, hf]
  rfl

/-- Fix one old tuple. For generic target parameters, the new tuple still ranges over
a generic fiber. The same initial evaluation witnesses both steps. -/
theorem Generic.exists_fixed_fibers [Infinite K] {υ : Type*}
    {P : (σ ⊕ (τ ⊕ υ) → K) → Prop} (h : Generic P) :
    ∃ x : σ → K, Generic (fun z : υ → K =>
      Generic (fun y : τ → K => P (Sum.elim x (Sum.elim y z)))) := by
  obtain ⟨p, hp, hP⟩ := h
  obtain ⟨u, hu⟩ := exists_eval_ne_zero hp
  let x := u ∘ Sum.inl
  let y := u ∘ Sum.inr ∘ Sum.inl
  let z := u ∘ Sum.inr ∘ Sum.inr
  let q := specializeLeft x p
  let r := specializeLeft y q
  have hr : eval z r ≠ 0 := by
    simp only [r, q, eval_specializeLeft]
    have he : Sum.elim x (Sum.elim y z) = u := by
      funext i
      rcases i with i | (i | i) <;> rfl
    rwa [he]
  refine ⟨x, r, fun hz => hr (by rw [hz, map_zero]), fun z' hz => ?_⟩
  let s := specializeLeft z' (MvPolynomial.rename Sum.swap q)
  have hs (y' : τ → K) : eval y' s = eval (Sum.elim y' z') q := by
    simp only [s, eval_specializeLeft, eval_rename]
    have he : Sum.elim z' y' ∘ Sum.swap = Sum.elim y' z' := by
      funext i
      cases i <;> rfl
    rw [he]
  have hy : eval y s ≠ 0 := by rw [hs, ← eval_specializeLeft]; exact hz
  refine ⟨s, fun h0 => hy (by rw [h0, map_zero]), fun y' hy' => hP _ ?_⟩
  rw [← eval_specializeLeft, ← hs]
  exact hy'

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The column-space of a polynomial matrix evaluated at a parameter tuple. -/
def colSpace (A : Matrix m n (MvPolynomial σ K)) (x : σ → K) : Submodule K (m → K) :=
  Submodule.span K (Set.range (A.map (eval x)).col)

omit [Fintype m] in
theorem finrank_colSpace (A : Matrix m n (MvPolynomial σ K)) (x : σ → K) :
    finrank K (colSpace A x) = (A.map (eval x)).rank :=
  (Matrix.rank_eq_finrank_span_cols _).symm

/-- A rank lower bound holding at one parameter tuple is generic. The witness is the
determinant of a square compression with constant left and right matrix multipliers. -/
theorem generic_rank_ge (A : Matrix m n (MvPolynomial σ K)) {k : ℕ} {x : σ → K}
    (hk : k ≤ (A.map (eval x)).rank) : Generic (fun y => k ≤ (A.map (eval y)).rank) := by
  classical
  let L := (A.map (eval x)).mulVecLin
  have hd : finrank K (Fin k → K) ≤ finrank K (LinearMap.range L) := by simpa [L, Matrix.rank] using hk
  obtain ⟨e, he⟩ := finrank_le_iff_exists_linearMap.mp hd
  obtain ⟨r, hr⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  let U := r.comp e
  have hLU : ∀ v, L (U v) = (e v : m → K) :=
    fun v => congrArg Subtype.val (LinearMap.congr_fun hr (e v))
  have hinj : Function.Injective (L.comp U) := fun v w h =>
    he (Subtype.ext ((hLU v).symm.trans (h.trans (hLU w))))
  obtain ⟨V, hV⟩ := (L.comp U).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  let B := LinearMap.toMatrix' V
  let D := LinearMap.toMatrix' U
  let M := B.map C * A * D.map C
  have hM (y : σ → K) : M.map (eval y) = B * A.map (eval y) * D := by
    simp only [M, Matrix.map_mul]
    congr 2 <;> ext <;> simp
  have hone : B * A.map (eval x) * D = 1 := by
    have h := congrArg (fun f => LinearMap.toMatrix' f) hV
    rw [LinearMap.toMatrix'_id, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp] at h
    have hL : LinearMap.toMatrix' L = A.map (eval x) := by
      change LinearMap.toMatrix' (A.map (eval x)).mulVecLin = _
      rw [← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin']
    rw [hL] at h
    rw [Matrix.mul_assoc]
    exact h
  have hx : eval x M.det ≠ 0 := by
    rw [RingHom.map_det]
    change (M.map (eval x)).det ≠ 0
    rw [hM, hone, Matrix.det_one]
    exact one_ne_zero
  refine ⟨M.det, fun hz => hx (by rw [hz, map_zero]), fun y hy => ?_⟩
  rw [RingHom.map_det] at hy
  change (M.map (eval y)).det ≠ 0 at hy
  rw [hM] at hy
  have h := Matrix.rank_of_det_ne_zero hy
  rw [Fintype.card_fin] at h
  exact h.symm.le.trans ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _))

/-- A generic upper rank bound is valid at every parameter tuple. -/
theorem rank_le_of_generic [Infinite K] (A : Matrix m n (MvPolynomial σ K)) {k : ℕ}
    (h : Generic (fun x => (A.map (eval x)).rank ≤ k)) (x : σ → K) :
    (A.map (eval x)).rank ≤ k := by
  by_contra! hx
  obtain ⟨_, hl, hu⟩ := ((generic_rank_ge A hx).and h).exists
  omega

/-- The maximum over all parameter tuples. A generic admissible domain has the same maximum. -/
noncomputable def maxRank (A : Matrix m n (MvPolynomial σ K)) : ℕ :=
  sSup (Set.range fun x : σ → K => (A.map (eval x)).rank)

private theorem rank_bddAbove (A : Matrix m n (MvPolynomial σ K)) :
    BddAbove (Set.range fun x : σ → K => (A.map (eval x)).rank) :=
  ⟨Fintype.card m, by rintro _ ⟨x, rfl⟩; exact Matrix.rank_le_card_height _⟩

theorem rank_le_maxRank (A : Matrix m n (MvPolynomial σ K)) (x : σ → K) :
    (A.map (eval x)).rank ≤ maxRank A :=
  le_csSup (rank_bddAbove A) (Set.mem_range_self x)

theorem generic_maxRank (A : Matrix m n (MvPolynomial σ K)) :
    Generic (fun x => (A.map (eval x)).rank = maxRank A) := by
  have hs : (Set.range fun x : σ → K => (A.map (eval x)).rank) ⊆ Set.Iic (Fintype.card m) := by
    rintro _ ⟨x, rfl⟩
    exact Matrix.rank_le_card_height _
  have h := (Set.range_nonempty (f := fun x : σ → K => (A.map (eval x)).rank)).csSup_mem
    ((Set.finite_Iic (Fintype.card m)).subset hs)
  obtain ⟨x, hx⟩ := h
  exact (generic_rank_ge A hx.ge).mono fun y hy => (rank_le_maxRank A y).antisymm hy

/-- The maximum is attained in any generic admissible domain. -/
theorem exists_admissible_maxRank [Infinite K] (A : Matrix m n (MvPolynomial σ K))
    {D : Set (σ → K)} (hD : Generic (fun x => x ∈ D)) :
    ∃ x ∈ D, (A.map (eval x)).rank = maxRank A :=
  (hD.and (generic_maxRank A)).exists

omit [Fintype m] [Fintype n] in
theorem colSpace_fromCols {c : Type*} (A : Matrix m n (MvPolynomial σ K))
    (B : Matrix m c (MvPolynomial σ K)) (x : σ → K) :
    colSpace (Matrix.fromCols A B) x = colSpace A x ⊔ colSpace B x := by
  apply le_antisymm
  · rw [colSpace, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    cases j with
    | inl j => exact (le_sup_left : colSpace A x ≤ _) (Submodule.subset_span (Set.mem_range_self j))
    | inr j => exact (le_sup_right : colSpace B x ≤ _) (Submodule.subset_span (Set.mem_range_self j))
  · rw [sup_le_iff]
    constructor
    · rw [colSpace, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact Submodule.subset_span (Set.mem_range_self (Sum.inl j))
    · rw [colSpace, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact Submodule.subset_span (Set.mem_range_self (Sum.inr j))

omit [Fintype m] [Fintype n] in
/-- Extra zero columns do not affect the represented subspace. -/
theorem colSpace_zero_padding {c : Type*} (A : Matrix m n (MvPolynomial σ K)) (x : σ → K) :
    colSpace (Matrix.fromCols A (0 : Matrix m c (MvPolynomial σ K))) x = colSpace A x := by
  rw [colSpace_fromCols]
  have hz : colSpace (0 : Matrix m c (MvPolynomial σ K)) x = ⊥ := by
    rw [eq_bot_iff, colSpace, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have h : ((0 : Matrix m c (MvPolynomial σ K)).map (eval x)).col j = 0 := by
      funext a
      simp [Matrix.col]
    rw [h]
    exact (⊥ : Submodule K (m → K)).zero_mem
  rw [hz, sup_bot_eq]

/-- A constant matrix whose columns form a basis of a fixed subspace. -/
noncomputable def constMatrix (U : Submodule K (m → K)) :
    Matrix m (Fin (finrank K U)) (MvPolynomial σ K) :=
  Matrix.of fun i j => C ((finBasis K U j : m → K) i)

@[simp] theorem colSpace_constMatrix (U : Submodule K (m → K)) (x : σ → K) :
    colSpace (constMatrix U) x = U := by
  unfold colSpace
  have hcol : ((constMatrix U : Matrix m _ (MvPolynomial σ K)).map (eval x)).col =
      U.subtype ∘ finBasis K U := by
    funext j i
    simp [constMatrix, Matrix.col, Matrix.map_apply]
  rw [hcol, Set.range_comp, ← Submodule.map_span, Basis.span_eq, Submodule.map_top,
    Submodule.range_subtype]

/-- Generic containment of a fixed subspace persists at every maximum-rank point. -/
theorem le_colSpace_of_generic [Infinite K] (A : Matrix m n (MvPolynomial σ K))
    (U : Submodule K (m → K)) (hU : Generic (fun x => U ≤ colSpace A x))
    {x : σ → K} (hx : (A.map (eval x)).rank = maxRank A) : U ≤ colSpace A x := by
  let B := Matrix.fromCols A (constMatrix U)
  have hB : ∀ y, colSpace B y = colSpace A y ⊔ U := by
    intro y
    simp [B, colSpace_fromCols]
  have hr : Generic (fun y => (B.map (eval y)).rank ≤ maxRank A) := hU.mono fun y hy => by
    rw [← finrank_colSpace, hB, sup_eq_left.mpr hy, finrank_colSpace]
    exact rank_le_maxRank A y
  have h := rank_le_of_generic B hr x
  rw [← finrank_colSpace, hB, ← hx, ← finrank_colSpace] at h
  exact sup_le_iff.mp (Submodule.eq_of_le_of_finrank_le le_sup_left h).ge |>.2

/-- A fixed vector in the span generically belongs to the span at each maximum-rank point. -/
theorem mem_colSpace_of_generic [Infinite K] (A : Matrix m n (MvPolynomial σ K))
    (v : m → K) (h : Generic (fun x => v ∈ colSpace A x)) {x : σ → K}
    (hx : (A.map (eval x)).rank = maxRank A) : v ∈ colSpace A x := by
  exact ((Submodule.span_singleton_le_iff_mem v _).mp
    (le_colSpace_of_generic A (Submodule.span K {v})
      (h.mono fun _ hv => (Submodule.span_singleton_le_iff_mem v _).mpr hv) hx))

/-- At a rank-maximal point, disjointness from a fixed subspace implies generic disjointness. -/
theorem generic_disjoint_of_disjoint (A : Matrix m n (MvPolynomial σ K))
    (U : Submodule K (m → K)) {x : σ → K} (hx : (A.map (eval x)).rank = maxRank A)
    (h : Disjoint U (colSpace A x)) : Generic (fun y => Disjoint U (colSpace A y)) := by
  let B := Matrix.fromCols A (constMatrix U)
  have hB : ∀ y, colSpace B y = U ⊔ colSpace A y := by
    intro y
    simp [B, colSpace_fromCols, sup_comm]
  have hr : finrank K U + maxRank A ≤ (B.map (eval x)).rank := by
    rw [← finrank_colSpace, hB, ← hx, ← finrank_colSpace]
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq U (colSpace A x)
    rw [h.eq_bot, finrank_bot, add_zero] at hdim
    exact hdim.ge
  refine ((generic_rank_ge B hr).and (generic_maxRank A)).mono fun y hy => ?_
  obtain ⟨hyB, hyA⟩ := hy
  rw [← finrank_colSpace, hB] at hyB
  rw [← finrank_colSpace] at hyA
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq U (colSpace A y)
  rw [disjoint_iff]
  apply Submodule.finrank_eq_zero.mp
  omega

end

end PolynomialRank
