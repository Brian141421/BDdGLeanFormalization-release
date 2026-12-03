module

public import BDdGLeanFormalization.Trivector.MixedInduction
public import BDdGLeanFormalization.Trivector.RankProfile

/-! # Specializing ordinary tangent configurations to the codimension-27 trace -/

open Module Set Set.powersetCard PolynomialRank

namespace Trivector

@[expose] public section

variable {K : Type*} [Field K]

/-- The ambient embedding of the last `n-27` coordinates. -/
def tailEmbedding {n : ℕ} (hn : 27 ≤ n) : Fin (n-27) ↪o Fin n :=
  OrderEmbedding.ofStrictMono
    (fun i => ⟨27+i.val, by have := i.isLt; omega⟩)
    (fun i j h => by
      change 27+i.val < 27+j.val
      exact Nat.add_lt_add_left h 27)

theorem tailEmbedding_not_left {n : ℕ} (hn : 27 ≤ n) (i : Fin (n-27)) :
    ¬ inLeftBlock (tailEmbedding hn i) := by
  change ¬ 27+i.val < 27
  omega

/-- Send a support through an ordered inclusion. -/
def embedSupport {I J : Type*} [LinearOrder I] [LinearOrder J]
    (e : I ↪o J) (s : powersetCard I 3) : powersetCard J 3 :=
  ofFinEmbEquiv ((ofFinEmbEquiv.symm s).trans e)

theorem frameMatrix_trace_entry {I J P P' : Type*} [LinearOrder I] [LinearOrder J]
    (e : I ↪o J) (g : P → P') (v : P' → Frame K J)
    (s : powersetCard I 3) (p : P × (Fin 3 × I)) :
    frameMatrix v (embedSupport e s) (g p.1,p.2.1,e p.2.2) =
      frameMatrix (fun k i j => v (g k) i (e j)) s p := by
  simp only [frameMatrix, Matrix.of_apply, embedSupport, Equiv.symm_apply_apply,
    RelEmbedding.trans_apply, e.injective.eq_iff]

/-- A column whose frame and replacement direction lie in the tail has
zero coordinates on the supports kept by the one-block quotient. -/
theorem tailColumn_zero {P : Type*} {n : ℕ} (v : P → Frame K (Fin n))
    (p : P) (hv : ∀ i j, inLeftBlock j → v p i j = 0) (i : Fin 3) (j : Fin n)
    (hj : ¬inLeftBlock j) (s : keepF n) :
    frameMatrix v s.val (p,i,j) = 0 := by
  obtain ⟨a,ha,hA⟩ := s.property
  obtain ⟨k,hk⟩ := (mem_range_ofFinEmbEquiv_symm_iff_mem s.val a).mpr ha
  simp only [frameMatrix, Matrix.of_apply]
  apply Matrix.det_eq_zero_of_column_eq_zero k
  intro l
  rw [Matrix.of_apply, hk]
  split
  · have hne : a ≠ j := fun e => hj (e ▸ hA)
    rw [ite_eq_right hne]
  · exact hv l a hA

/-- Only the 27 derivative coordinates outside the inside subspace survive.
Each has three replacement rows. -/
theorem inside_tangent_quotient_bound {n : ℕ} (w : Frame K (Fin n))
    (hw : ∀ i j, inLeftBlock j → w i j = 0) :
    (restrictRows (J := keepF n) (frameMatrix (fun _ : Unit => w))).rank ≤ 81 := by
  classical
  let A := restrictRows (J := keepF n) (frameMatrix (fun _ : Unit => w))
  let J := {j : Fin n // inLeftBlock j}
  let E (p : Fin 3 × J) : Unit × (Fin 3 × Fin n) := ((),p.1,p.2.val)
  let A' := A.submatrix id E
  have hle : Submodule.span K (Set.range A.col) ≤ Submodule.span K (Set.range A'.col) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨p,i,j⟩,rfl⟩
    by_cases h : inLeftBlock j
    · cases p
      exact Submodule.subset_span ⟨(i,⟨j,h⟩),rfl⟩
    · have hz : A.col (p,i,j) = 0 := by
        funext s
        exact tailColumn_zero (fun _ : Unit => w) p hw i j h s
      rw [hz]
      exact Submodule.zero_mem _
  have hcard : Fintype.card J ≤ 27 := by
    have he : Function.Injective (fun j : J => (⟨j.val.val,j.property⟩ : Fin 27)) :=
      fun _ _ h => Subtype.ext (Fin.ext (congrArg (fun i : Fin 27 => i.val) h))
    simpa using Fintype.card_le_of_injective _ he
  change A.rank ≤ _
  rw [Matrix.rank_eq_finrank_span_cols]
  refine (Submodule.finrank_mono hle).trans
    ((Matrix.rank_eq_finrank_span_cols A').symm.trans_le (A'.rank_le_card_width.trans ?_))
  rw [Fintype.card_prod, Fintype.card_fin]
  omega

/-- Algebraic trace-plus-quotient inequality for the ordinary specialization.
The trace uses only derivatives along the inside subspace. -/
theorem ordinary_specialization_rank {n a c : ℕ} (hn : 27 ≤ n)
    (v : Fin a ⊕ Fin c → Frame K (Fin n))
    (hv : ∀ p i j, inLeftBlock j → v (Sum.inl p) i j = 0) :
    (frameMatrix (fun (p : Fin a) i j => v (Sum.inl p) i (tailEmbedding hn j))).rank +
      (restrictRows (J := keepF n) (frameMatrix v)).rank ≤ (frameMatrix v).rank := by
  let A := frameMatrix v
  let X := powersetCard (Fin n) 3
  let g (p : Fin a × (Fin 3 × Fin (n-27))) : (Fin a ⊕ Fin c) × (Fin 3 × Fin n) :=
    (Sum.inl p.1, p.2.1, tailEmbedding hn p.2.2)
  let T := Submodule.span K (Set.range (A.submatrix id g).col)
  let S := Submodule.span K (Set.range A.col)
  let π : (X → K) →ₗ[K] (keepF n → K) := LinearMap.pi fun j => LinearMap.proj j.val
  have ht : T ≤ S ⊓ π.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,rfl⟩
    refine ⟨Submodule.subset_span (Set.mem_range_self (g p)), ?_⟩
    apply LinearMap.mem_ker.mpr
    funext s
    exact tailColumn_zero v (Sum.inl p.1) (hv p.1) p.2.1 _ (tailEmbedding_not_left hn _) s
  have htrace : (frameMatrix (fun (p : Fin a) i j => v (Sum.inl p) i (tailEmbedding hn j))).rank
      ≤ finrank K T := by
    have hm : (A.submatrix id g).submatrix (embedSupport (tailEmbedding hn)) id =
        frameMatrix (fun (p : Fin a) i j => v (Sum.inl p) i (tailEmbedding hn j)) := by
      ext s p
      exact frameMatrix_trace_entry _ Sum.inl v s p
    rw [← hm, ← Matrix.rank_eq_finrank_span_cols]
    exact Matrix.rank_submatrix_le _ _ _
  have hproj : (restrictRows (J := keepF n) (frameMatrix v)).rank = finrank K (S.map π) := by
    rw [Matrix.rank_eq_finrank_span_cols, Submodule.map_span, ← Set.range_comp]
    rfl
  have hS : (frameMatrix v).rank = finrank K S := Matrix.rank_eq_finrank_span_cols _
  rw [hproj, hS, add_comm]
  exact (Nat.add_le_add_left htrace _).trans (rank_glue π S T ht)

/-- A rank lower bound for points indexed by any finite type is a lower bound
for the ordinary full-frame problem of the same order. -/
theorem rank_family_le_fullGenericRank {P : Type*} [Fintype P] {n r : ℕ}
    (v : P → Frame K (Fin n)) (h : Fintype.card P = r) :
    (frameMatrix v).rank ≤ fullGenericRank K n r := by
  classical
  let e : Fin r ≃ P := Fintype.equivOfCardEq (by simpa using h.symm)
  let f := Equiv.prodCongr e (Equiv.refl (Fin 3 × Fin n))
  have he : (frameMatrix v).submatrix (Equiv.refl _) f = frameMatrix (v ∘ e) := rfl
  have he' := Matrix.rank_submatrix (frameMatrix v) (Equiv.refl _) f
  rw [he] at he'
  exact he' ▸ rank_le_fullGenericRank (v ∘ e)

/-- The ordinary induction step, with the mixed quotient and child trace
witnesses combined on the same inside-frame parameters. -/
theorem ordinary_step [Infinite K] {n : ℕ} (hn : 44 ≤ n)
    (child : ∀ r, fullGenericRank K (n-27) r = min (r*D (n-27)) (M (n-27)))
    (mixed : ∀ e, F K n e) :
    (Q n*D n ≤ fullGenericRank K n (Q n)) ∧ M n ≤ fullGenericRank K n (Q n+1) := by
  have h27 : 27 ≤ n := by omega
  have ht : 17 ≤ n-27 := by omega
  have hstepD : D n = D (n-27)+81 := by
    have h := step_D (n := n-27) (by omega)
    rwa [show n-27+27=n by omega] at h
  have hval (e : Fin 2) :
      let a := insideCount n e.val
      let projected := if e.val=0 then W n-H n else W n
      min (a*D (n-27)) (M (n-27)) + projected ≤ fullGenericRank K n (Q n+e.val) := by
    intro a projected
    let P := FPoints n e.val
    let ptn := maskedPattern (fAllowed n e.val)
    let em : (Fin a × Fin 3 × Fin (n-27)) → (P × Fin 3 × Fin n) :=
      fun p => (Sum.inl p.1,p.2.1,tailEmbedding h27 p.2.2)
    have hi : Function.Injective em := by
      rintro ⟨p,i,j⟩ ⟨q,k,l⟩ h
      simp only [em, Prod.mk.injEq] at h
      obtain ⟨hp,rfl,hl⟩ := h
      rw [Sum.inl.inj hp, (tailEmbedding h27).injective hl]
    have hfull := generic_of_mixedWitness _ _ (mixed e)
    have hchild : Generic (fun y : Fin a × Fin 3 × Fin (n-27) → K =>
        min (a*D (n-27)) (M (n-27)) ≤
          (frameMatrix (patternFrame fullPattern y)).rank) := by
      obtain ⟨z,hz⟩ := exists_maximum_frame (K := K) (n-27) a
      exact generic_frame_rank fullPattern ⟨fun p => z p.1 p.2.1 p.2.2,
        (child a).symm.trans hz.symm |>.le⟩
    obtain ⟨x, ⟨_, hR⟩, hL⟩ := (hfull.and (hchild.rename em hi)).exists
    let v := patternFrame (K := K) ptn x
    have htr : patternFrame fullPattern (x ∘ em) =
        fun (p : Fin a) i j => v (Sum.inl p) i (tailEmbedding h27 j) := by
      funext p i j
      simp [patternFrame, fullPattern, em, v, ptn, maskedPattern, fAllowed, tailEmbedding_not_left]
    have hzero : ∀ p i j, inLeftBlock j → v (Sum.inl p) i j = 0 := by
      intro p i j hj
      simp [v, ptn, patternFrame, maskedPattern, fAllowed, hj]
    have hsum := ordinary_specialization_rank h27 v hzero
    rw [htr] at hL
    have hcard : Fintype.card P = Q n+e.val := by
      simp only [P, Fintype.card_sum, Fintype.card_fin]
      exact (ordinary_counts hn).symm
    exact (Nat.add_le_add hL hR).trans (hsum.trans (rank_family_le_fullGenericRank v hcard))
  obtain ⟨hbudget,hE⟩ := budget_identity (n := n-27) (by omega)
  obtain ⟨_,hEpos,hElt⟩ := critical_floor ht
  have hb := quotient_budget (n := n) (by omega)
  have hq := ordinary_counts (e := 0) hn
  simp only [add_zero] at hq
  have h0 := hval 0
  change min (insideCount n 0*D (n-27)) (M (n-27)) + (W n-H n) ≤ _ at h0
  have hcap : insideCount n 0*D (n-27) ≤ M (n-27) := by
    rw [show insideCount n 0 = Q (n-27) by rfl, mul_comm]
    omega
  rw [min_eq_left hcap] at h0
  have hl : insideCount n 0*D (n-27)+(W n-H n) = Q n*D n := by
    have he : insideCount n 0 * D n = insideCount n 0 * D (n-27) + 81 * insideCount n 0 := by
      rw [hstepD, mul_add, mul_comm (insideCount n 0) 81]
    rw [hq, add_mul, he, mul_comm (freeCount n)]
    omega
  rw [hl] at h0
  have h1 := hval 1
  change min (insideCount n 1*D (n-27)) (M (n-27)) + W n ≤ _ at h1
  have hfill : M (n-27) ≤ insideCount n 1*D (n-27) := by
    rw [insideCount, add_mul, one_mul, mul_comm (Q (n-27))]
    omega
  rw [min_eq_right hfill] at h1
  have hs : M (n-27)+W n = M n := by
    have h := Nat.choose_le_choose 3 (show n-27 ≤ n by omega)
    unfold W M at *
    omega
  rw [hs] at h1
  exact ⟨h0,h1⟩

end

end Trivector
