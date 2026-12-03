module

public import BDdGLeanFormalization.Trivector.ExceptionSeven

/-! # Transfer of rank from the exceptional normal forms -/

open PolynomialRank MvPolynomial Module Set Set.powersetCard

namespace Trivector

@[expose] public section

variable {K : Type*} [Field K]

theorem fullGenericRank_eq_of_generic [Infinite K] {n r k : ℕ}
    (h : Generic (fun x : Fin r × Fin 3 × Fin n → K =>
      (frameMatrix (patternFrame fullPattern x)).rank = k)) :
    fullGenericRank K n r = k := by
  obtain ⟨x,hx,hr⟩ := (h.and (generic_maxRank
    (polynomialFrameMatrix (K := K) (fullPattern (P := Fin r) (I := Fin n))))).exists
  rw [eval_polynomialFrameMatrix, hx] at hr
  exact hr.symm

/-- Full row rank of every plane is an admissible generic domain for the
ordinary frame parameters. -/
theorem generic_full_frame_locus {n r : ℕ} (hn : 3 ≤ n) :
    Generic (fun x : Fin r × Fin 3 × Fin n → K =>
      ∀ p, LinearIndependent K (patternFrame fullPattern x p)) := by
  let v : Fin r → Frame K (Fin n) := fun _ i => Pi.basisFun K (Fin n) (Fin.castLE hn i)
  apply Generic.forall_fintype
  intro p
  exact generic_selected_rows (fun i : Fin 3 => (p,i)) v
    ((Pi.basisFun K (Fin n)).linearIndependent.comp (Fin.castLEEmb hn) (Fin.castLEEmb hn).injective)

/-- The full-frame polynomial maximum is attained by a family of genuine three-planes. -/
theorem exists_full_rankmax_frames [Infinite K] {n r : ℕ} (hn : 3 ≤ n) :
    ∃ v : Fin r → Frame K (Fin n), (∀ p, LinearIndependent K (v p)) ∧
      (frameMatrix v).rank = fullGenericRank K n r := by
  obtain ⟨x,hx,hr⟩ := ((generic_full_frame_locus (K := K) (r := r) hn).and
    (generic_maxRank (polynomialFrameMatrix (K := K)
      (fullPattern (P := Fin r) (I := Fin n))))).exists
  rw [eval_polynomialFrameMatrix] at hr
  exact ⟨_,hx,hr⟩

theorem seven_rank_eq_normal [Infinite K] :
    fullGenericRank K 7 3 = (frameMatrix (standard7 (K := K))).rank := by
  apply fullGenericRank_eq_of_generic
  refine generic_normal7_conditions.mono fun x hx => ?_
  obtain ⟨g,hg⟩ := normal_form7 (patternFrame fullPattern x) hx
  exact (frameRank_of_equiv_spans standard7 _ g hg).symm

theorem nine_rank_eq_normal [Infinite K] :
    fullGenericRank K 9 4 = (frameMatrix (standard9 (K := K))).rank := by
  apply fullGenericRank_eq_of_generic
  refine generic_normal9_conditions.mono fun x hx => ?_
  obtain ⟨g,hg⟩ := normal_form9 (patternFrame fullPattern x) hx
  exact (frameRank_of_equiv_spans standard9 _ g hg).symm

/-- A matrix with a zero row has rank at most the number of other rows. -/
theorem rank_le_of_zero_row {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J K) (i : I) (h : ∀ j, A i j = 0) :
    A.rank ≤ Fintype.card I-1 := by
  let p : (I → K) →ₗ[K] K := LinearMap.proj i
  have hP : p.range = ⊤ := LinearMap.range_eq_top.mpr (fun k => ⟨fun _ => k,rfl⟩)
  have hker := p.finrank_range_add_finrank_ker
  rw [hP, finrank_top, finrank_self, Module.finrank_pi] at hker
  rw [Matrix.rank_eq_finrank_span_cols]
  have hle : Submodule.span K (Set.range A.col) ≤ p.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact h j
  have hd := Submodule.finrank_mono hle
  omega

def missingSeven : Fin 3 ↪o Fin 7 :=
  OrderEmbedding.ofStrictMono ![2,5,6] (by decide)

private theorem missingSeven_zero (p : Fin 3) (i : Fin 2) (j : Fin 3) :
    standard7 (K := K) p i.castSucc (missingSeven j) = 0 := by
  refine Fin.lastCases (motive := fun p => standard7 p i.castSucc (missingSeven j) = 0)
    ?_ (fun q => ?_) p
  · rw [show Fin.last 2 = (2 : Fin 3) from rfl, standard7_last, Fin.snoc_castSucc]
    fin_cases i <;> fin_cases j <;>
      norm_num [standardBlock7, blockLabel7, missingSeven, finProdFinEquiv, finSumFinEquiv,
        Pi.single_apply, Fin.castSucc, Fin.ext_iff]
  · rw [show q.castSucc = firstBlock7 q from rfl, standard7_first]
    fin_cases q <;> fin_cases i <;> fin_cases j <;>
      norm_num [standardBlock7, blockLabel7, missingSeven, finProdFinEquiv, finSumFinEquiv,
        Pi.single_apply, Fin.castSucc, Fin.ext_iff]

theorem missingSeven_frameMatrix_zero (c : Fin 3 × (Fin 3 × Fin 7)) :
  frameMatrix (standard7 (K := K)) (ofFinEmbEquiv missingSeven) c = 0 := by
  let i : Fin 2 := if c.2.1=0 then 1 else 0
  have hne : i.castSucc ≠ c.2.1 := by
    rcases c with ⟨p,r,j⟩
    fin_cases r <;> decide +revert
  simp only [frameMatrix, Matrix.of_apply, Equiv.symm_apply_apply]
  apply Matrix.det_eq_zero_of_row_eq_zero i.castSucc
  intro j
  rw [Matrix.of_apply, ite_eq_right hne]
  exact missingSeven_zero c.1 i j

/-- The standard seven-dimensional configuration misses the coordinate
indexed by the two unused block directions and the extra direction. -/
theorem seven_rank_upper [Infinite K] : fullGenericRank K 7 3 ≤ 34 := by
  rw [seven_rank_eq_normal]
  let s := ofFinEmbEquiv missingSeven
  have hr := missingSeven_frameMatrix_zero (K := K)
  have h := rank_le_of_zero_row (frameMatrix (standard7 (K := K))) s hr
  have hc : Fintype.card (powersetCard (Fin 7) 3) = 35 := by
    rw [← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.card_eq_fintype_card,
      Fintype.card_fin]
    decide
  rwa [hc] at h

end

end Trivector
