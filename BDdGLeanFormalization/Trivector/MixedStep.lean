module

public import BDdGLeanFormalization.Trivector.OrdinaryStep

/-! # The F specialization in shared coordinates -/

open Module Set Set.powersetCard PolynomialRank

namespace Trivector

@[expose] public section

variable {K : Type*} [Field K]

/-- A child submatrix in the kernel of a row restriction contributes its full
rank in addition to the rank of the retained rows. -/
theorem rank_restrict_add_trace {I J I₀ J₀ R : Type*}
    [Fintype I] [Fintype J] [Fintype I₀] [Fintype J₀] [Fintype R]
    (A : Matrix I J K) (embedRow : I₀ → I) (embedCol : J₀ → J) (retain : R → I)
    (hzero : ∀ i j, A (retain i) (embedCol j) = 0) :
    (A.submatrix embedRow embedCol).rank + (A.submatrix retain id).rank ≤ A.rank := by
  let S := Submodule.span K (Set.range A.col)
  let T := Submodule.span K (Set.range (A.submatrix id embedCol).col)
  let f : (I → K) →ₗ[K] (R → K) := LinearMap.pi fun i => LinearMap.proj (retain i)
  have ht : T ≤ S ⊓ f.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    refine ⟨Submodule.subset_span (Set.mem_range_self (embedCol j)), ?_⟩
    apply LinearMap.mem_ker.mpr
    funext i
    exact hzero i j
  have hr : (A.submatrix retain id).rank = finrank K (S.map f) := by
    rw [Matrix.rank_eq_finrank_span_cols, Submodule.map_span, ← Set.range_comp]
    rfl
  have hc : (A.submatrix embedRow embedCol).rank ≤ finrank K T := by
    change ((A.submatrix id embedCol).submatrix embedRow id).rank ≤ _
    rw [← Matrix.rank_eq_finrank_span_cols]
    exact Matrix.rank_submatrix_le _ _ _
  rw [Matrix.rank_eq_finrank_span_cols A, hr, add_comm]
  exact (Nat.add_le_add_left hc _).trans (rank_glue f S T ht)

/-- The order embedding that omits the middle block of 27 coordinates. -/
def skipMiddle {n : ℕ} (hn : 54 ≤ n) : Fin (n-27) ↪o Fin n :=
  OrderEmbedding.ofStrictMono
    (fun i => ⟨if i.val < 27 then i.val else i.val+27, by have := i.isLt; split <;> omega⟩)
    (fun i j hij => by
      have h : i.val < j.val := hij
      change (if i.val < 27 then i.val else i.val+27) <
        (if j.val < 27 then j.val else j.val+27)
      split <;> split <;> omega)

theorem skipMiddle_left {n : ℕ} (hn : 54 ≤ n) (i : Fin (n-27)) :
    inLeftBlock (skipMiddle hn i) ↔ inLeftBlock i := by
  change (if i.val < 27 then i.val else i.val+27) < 27 ↔ i.val < 27
  split <;> omega

theorem skipMiddle_not_right {n : ℕ} (hn : 54 ≤ n) (i : Fin (n-27)) :
    ¬inRightBlock (skipMiddle hn i) := by
  change ¬(27 ≤ (if i.val < 27 then i.val else i.val+27) ∧
    (if i.val < 27 then i.val else i.val+27) < 54)
  split <;> omega

theorem skipMiddle_is_C {n : ℕ} (hn : 54 ≤ n) (i : Fin (n-27)) :
    54 ≤ (skipMiddle hn i).val ↔ ¬inLeftBlock i := by
  change 54 ≤ (if i.val < 27 then i.val else i.val+27) ↔ ¬i.val < 27
  split <;> omega

theorem keepB_subset_keepF (n : ℕ) : keepB n ⊆ keepF n := fun _ h => h.1

private def embedTraceSupport {n : ℕ} (hn : 54 ≤ n) (s : keepF (n-27)) : keepF n := by
  refine ⟨embedSupport (skipMiddle hn) s.val, ?_⟩
  obtain ⟨i,hi,hL⟩ := s.property
  exact ⟨skipMiddle hn i,
    (mem_ofFinEmbEquiv_iff_mem_range _ _).mpr (by
      obtain ⟨j,hj⟩ := (mem_range_ofFinEmbEquiv_symm_iff_mem _ _).mpr hi
      exact ⟨j, congrArg (skipMiddle hn) hj⟩),
    (skipMiddle_left hn i).mpr hL⟩

/-- The deterministic F trace is supported in the kernel of the map from
the one-block quotient to the two-block quotient. -/
theorem f_specialization_rank {n : ℕ} {P P₀ : Type*} [Fintype P] [Fintype P₀]
    (hn : 54 ≤ n) (v : P → Frame K (Fin n)) (g : P₀ → P)
    (hzero : ∀ p i j, inRightBlock j → v (g p) i j = 0) :
    (restrictRows (J := keepF (n-27))
      (frameMatrix (fun p i j => v (g p) i (skipMiddle hn j)))).rank +
    (restrictRows (J := keepB n) (frameMatrix v)).rank ≤
    (restrictRows (J := keepF n) (frameMatrix v)).rank := by
  let A := restrictRows (J := keepF n) (frameMatrix v)
  let c (p : P₀ × (Fin 3 × Fin (n-27))) := (g p.1,p.2.1,skipMiddle hn p.2.2)
  let r (s : keepB n) : keepF n := ⟨s.val, s.property.1⟩
  have hc : A.submatrix (embedTraceSupport hn) c = restrictRows (J := keepF (n-27))
      (frameMatrix (fun p i j => v (g p) i (skipMiddle hn j))) := by
    ext s p
    exact frameMatrix_trace_entry _ _ _ s.val p
  have hr : A.submatrix r id = restrictRows (J := keepB n) (frameMatrix v) := rfl
  rw [← hc, ← hr]
  apply rank_restrict_add_trace
  intro s p
  obtain ⟨j,hj,hB⟩ := s.property.2
  obtain ⟨k,hk⟩ := (mem_range_ofFinEmbEquiv_symm_iff_mem s.val j).mpr hj
  change frameMatrix v s.val (g p.1,p.2.1,skipMiddle hn p.2.2) = 0
  simp only [frameMatrix, Matrix.of_apply]
  apply Matrix.det_eq_zero_of_column_eq_zero k
  intro l
  rw [Matrix.of_apply, hk]
  split
  · exact ite_eq_right (fun h => skipMiddle_not_right hn _ (h ▸ hB))
  · exact hzero _ _ _ hB

section FStep

variable {n e : ℕ}

private def bPoint (hn : 58 ≤ n) (q : BPoints n) : FPoints n e := by
  obtain ⟨h₁,h₂,_⟩ := mixed_counts (e := e) hn
  rcases q with p | (p | p)
  · exact Sum.inl ⟨insideCount (n-27) e+p.val, by have := p.isLt; omega⟩
  · exact Sum.inr ⟨p.val, by have := p.isLt; omega⟩
  · exact Sum.inr ⟨restrictedCount n+p.val, by have := p.isLt; omega⟩

private def tracePoint (hn : 58 ≤ n) (q : FPoints (n-27) e) : FPoints n e := by
  obtain ⟨h₁,h₂,h₃⟩ := mixed_counts (e := e) hn
  rcases q with p | p
  · exact Sum.inl ⟨p.val, by have := p.isLt; omega⟩
  · exact Sum.inr ⟨p.val, by have := p.isLt; omega⟩

private theorem bPoint_injective (hn : 58 ≤ n) : Function.Injective (bPoint (e := e) hn) := by
  rintro (p | (p | p)) (q | (q | q)) h <;>
    simp only [bPoint, Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl,
      Fin.mk.injEq] at h
  · exact congrArg Sum.inl (Fin.ext (by omega))
  · exact congrArg (fun i => Sum.inr (Sum.inl i)) (Fin.ext h)
  · have := p.isLt
    omega
  · have := q.isLt
    omega
  · exact congrArg (fun i => Sum.inr (Sum.inr i)) (Fin.ext (by omega))

private theorem tracePoint_injective (hn : 58 ≤ n) : Function.Injective (tracePoint (e := e) hn) := by
  rintro (p | p) (q | q) h <;>
    simp only [tracePoint, Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl,
      Fin.mk.injEq] at h
  · exact congrArg Sum.inl (Fin.ext h)
  · exact congrArg Sum.inr (Fin.ext h)

private theorem images_cover (hn : 58 ≤ n) (p : FPoints n e) :
    p ∈ Set.range (bPoint (e := e) hn) ∨ p ∈ Set.range (tracePoint (e := e) hn) := by
  obtain ⟨h₁,h₂,h₃⟩ := mixed_counts (e := e) hn
  cases p with
  | inl p =>
    by_cases h : p.val < insideCount (n-27) e
    · exact Or.inr ⟨Sum.inl ⟨p.val,h⟩, rfl⟩
    · have hh := p.isLt
      exact Or.inl ⟨Sum.inl ⟨p.val-insideCount (n-27) e, by omega⟩,
        congrArg Sum.inl (Fin.ext (by dsimp [bPoint]; omega))⟩
  | inr p =>
    by_cases h : p.val < restrictedCount n
    · exact Or.inl ⟨Sum.inr (Sum.inl ⟨p.val,h⟩), rfl⟩
    · have hh := p.isLt
      exact Or.inl ⟨Sum.inr (Sum.inr ⟨p.val-restrictedCount n, by omega⟩),
        congrArg Sum.inr (Fin.ext (by dsimp [bPoint]; omega))⟩

private def specializedAllowed (n e : ℕ) (p : FPoints n e) (j : Fin n) : Prop :=
  match p with
  | .inl i => if i.val < insideCount (n-27) e then 54 ≤ j.val else ¬inLeftBlock j
  | .inr i => if i.val < restrictedCount n then ¬inRightBlock j else True

private instance (n e : ℕ) : DecidableRel (specializedAllowed n e) := by
  intro p j
  cases p <;> unfold specializedAllowed <;> infer_instance

private theorem specialized_subset (p : FPoints n e) (j : Fin n) :
    specializedAllowed n e p j → fAllowed n e p j := by
  cases p with
  | inr p => exact fun _ => trivial
  | inl p =>
    change (if p.val < insideCount (n-27) e then 54 ≤ j.val else ¬j.val < 27) →
      ¬j.val < 27
    split <;> omega

private theorem bMask (hn : 58 ≤ n) (p : BPoints n) (j : Fin n) :
    specializedAllowed n e (bPoint hn p) j ↔ bAllowed n p j := by
  rcases p with p | (p | p)
  · have h : ¬insideCount (n-27) e+p.val < insideCount (n-27) e := by omega
    simp [specializedAllowed, bPoint, bAllowed, h]
  · simp [specializedAllowed, bPoint, bAllowed, p.isLt]
  · have h : ¬restrictedCount n+p.val < restrictedCount n := by omega
    simp [specializedAllowed, bPoint, bAllowed, h]

private theorem traceMask (hn : 58 ≤ n) (p : FPoints (n-27) e) (j : Fin (n-27)) :
    specializedAllowed n e (tracePoint hn p) (skipMiddle (by omega : 54 ≤ n) j) ↔
      fAllowed (n-27) e p j := by
  obtain ⟨_,_,hc⟩ := mixed_counts (e := e) hn
  rcases p with p | p
  · simpa [specializedAllowed, tracePoint, p.isLt, fAllowed] using
      skipMiddle_is_C (by omega : 54 ≤ n) j
  · have hp : p.val < restrictedCount n := p.isLt.trans_eq hc
    simp [specializedAllowed, tracePoint, hp, fAllowed, skipMiddle_not_right]

private theorem traceMask_right_zero (hn : 58 ≤ n) (p : FPoints (n-27) e) (j : Fin n)
    (hj : inRightBlock j) : ¬ specializedAllowed n e (tracePoint hn p) j := by
  obtain ⟨_,_,hc⟩ := mixed_counts (e := e) hn
  rcases p with p | p
  · have hh : ¬54 ≤ j.val := by have h := hj.2; omega
    simp [specializedAllowed, tracePoint, p.isLt, hh]
  · have hp : p.val < restrictedCount n := p.isLt.trans_eq hc
    simp [specializedAllowed, tracePoint, hp, hj]

/-- The F step combines the genuine two-block quotient and trace ranks.
The two polynomial conditions share the parameters of the K-planes. -/
theorem f_step [Infinite K] (hn : 58 ≤ n) (order : Fin 2) :
    B K n → F K (n-27) order → F K n order := by
  intro hb hF
  let e := order.val
  let P := FPoints n e
  let σ := P × Fin 3 × Fin n
  let gB := bPoint (e := e) hn
  let gT := tracePoint (e := e) hn
  let E := skipMiddle (by omega : 54 ≤ n)
  let liftB (p : BPoints n × Fin 3 × Fin n) : σ := (gB p.1,p.2.1,p.2.2)
  let liftT (p : FPoints (n-27) e × Fin 3 × Fin (n-27)) : σ :=
    (gT p.1,p.2.1,E p.2.2)
  have hBi : Function.Injective liftB := by
    rintro ⟨p,i,j⟩ ⟨q,k,l⟩ h
    have hp := bPoint_injective hn (congrArg Prod.fst h)
    have hj := congrArg Prod.snd h
    cases hp
    cases hj
    rfl
  have hTi : Function.Injective liftT := by
    rintro ⟨p,i,j⟩ ⟨q,k,l⟩ h
    have hp := tracePoint_injective hn (congrArg Prod.fst h)
    have hi := congrArg (fun x : σ => x.2.1) h
    have hj := E.injective (congrArg (fun x : σ => x.2.2) h)
    cases hp
    cases hi
    cases hj
    rfl
  obtain ⟨x,⟨hBfull,hBr⟩,⟨hTfull,hTr⟩⟩ :=
    (((generic_of_mixedWitness _ _ hb).rename liftB hBi).and
      ((generic_of_mixedWitness _ _ hF).rename liftT hTi)).exists
  let v := patternFrame (K := K) (maskedPattern (specializedAllowed n e)) x
  have hB : patternFrame (maskedPattern (bAllowed n)) (x ∘ liftB) = v ∘ gB := by
    funext p i j
    have h := bMask (e := e) hn p j
    by_cases hp : bAllowed n p j
    · have h' := h.mpr hp
      simp [patternFrame, maskedPattern, Function.comp_apply, hp, h', v, liftB, gB]
    · have h' : ¬ specializedAllowed n e (gB p) j := fun hh => hp (h.mp hh)
      simp [patternFrame, maskedPattern, Function.comp_apply, hp, h', v, liftB, gB]
  have hT : patternFrame (maskedPattern (fAllowed (n-27) e)) (x ∘ liftT) =
      fun p i j => v (gT p) i (E j) := by
    funext p i j
    have h : specializedAllowed n e (gT p) (E j) ↔ fAllowed (n-27) e p j :=
      traceMask (e := e) hn p j
    change (if fAllowed (n-27) e p j then some (p,i,j) else none).elim 0 (x ∘ liftT) =
      (if specializedAllowed n e (gT p) (E j) then some (gT p,i,E j) else none).elim 0 x
    by_cases hp : fAllowed (n-27) e p j
    · rw [ite_eq_left hp, ite_eq_left (h.mpr hp)]
      rfl
    · rw [ite_eq_right hp, ite_eq_right (fun hh => hp (h.mp hh))]
      rfl
  rw [hB] at hBfull hBr
  rw [hT] at hTfull hTr
  have hzero (p : FPoints (n-27) e) (i : Fin 3) (j : Fin n) (hj : inRightBlock j) :
      v (gT p) i j = 0 := by
    simp [v, gT, patternFrame, maskedPattern, traceMask_right_zero hn p j hj]
  have hglue := f_specialization_rank (K := K) (show 54 ≤ n by omega) v gT hzero
  have hsub : (restrictRows (J := keepB n) (frameMatrix (v ∘ gB))).rank ≤
      (restrictRows (J := keepB n) (frameMatrix v)).rank := by
    have he : restrictRows (J := keepB n) (frameMatrix (v ∘ gB)) =
        (restrictRows (J := keepB n) (frameMatrix v)).submatrix id
          (fun p => (gB p.1,p.2)) := rfl
    rw [he]
    exact Matrix.rank_submatrix_le _ _ _
  have he : (if e=0 then W (n-27)-H (n-27) else W (n-27)) + 729*(n-28) =
      if e=0 then W n-H n else W n := by
    have hw := step_W hn
    have hH := step_H (n-27)
    rw [show n-27+27=n by omega] at hH
    have hcb := quotient_budget (n := n-27) (by omega)
    by_cases h : e = 0 <;> simp only [h, ite_true, ite_false] <;> omega
  have hfull (p : P) : LinearIndependent K (v p) := by
    obtain ⟨q,rfl⟩ | ⟨q,rfl⟩ := images_cover hn p
    · exact hBfull q
    · let proj : (Fin n → K) →ₗ[K] (Fin (n-27) → K) :=
        LinearMap.pi fun j => LinearMap.proj (E j)
      exact (hTfull q).of_comp proj
  let y : σ → K := fun p => v p.1 p.2.1 p.2.2
  have hy : patternFrame (maskedPattern (fAllowed n e)) y = v := by
    funext p i j
    by_cases h : fAllowed n e p j
    · simp [patternFrame, maskedPattern, h, y]
    · have h' : ¬ specializedAllowed n e p j := fun hh => h (specialized_subset p j hh)
      change (if fAllowed n e p j then some (p,i,j) else none).elim 0 y =
        (if specializedAllowed n e p j then some (p,i,j) else none).elim 0 x
      rw [ite_eq_right h, ite_eq_right h']
      rfl
  refine ⟨y, ?_, ?_⟩
  · rw [hy]
    exact hfull
  · rw [hy, ← he]
    exact (Nat.add_le_add hTr (hBr.trans hsub)).trans hglue

end FStep

end

end Trivector
