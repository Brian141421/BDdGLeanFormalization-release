module

public import BDdGLeanFormalization.GeneralDegree.BlockNormal
public import BDdGLeanFormalization.GeneralDegree.DiagonalQuartic
public import BDdGLeanFormalization.GeneralDegree.QuarticWitness
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Tactic

/-! # The three-plane exception in Gr(4,8) -/

open PolynomialRank

namespace BDD.GeneralDegree

@[expose] public section

variable (K : Type*) [Field K]

private theorem diagonalFrame_eq_quartic :
    diagonalFrame (K := K) (s := 2) (degree := 3) =
      fun i j k => (quarticFrame (Fin.castLE (by decide : 3 ≤ 5) i) j k : K) := by
  have h0 : (0 : Fin 3) = coordinatePlaneIndex (0 : Fin 2) := rfl
  have h1 : (1 : Fin 3) = coordinatePlaneIndex (1 : Fin 2) := rfl
  have h2 : (2 : Fin 3) = Fin.last 2 := rfl
  funext i j k
  fin_cases i <;> simp only [Fin.reduceFinMk]
  · rw [h0, diagonalFrame_first]
    fin_cases j <;> fin_cases k <;> norm_num [coordinateFrame, blockIndex, finProdFinEquiv,
      Pi.single_apply, Fin.ext_iff, quarticFrame, coordinatePlaneIndex, Fin.castLE, Fin.castSucc]
  · rw [h1, diagonalFrame_first]
    fin_cases j <;> fin_cases k <;> norm_num [coordinateFrame, blockIndex, finProdFinEquiv,
      Pi.single_apply, Fin.ext_iff, quarticFrame, coordinatePlaneIndex, Fin.castLE, Fin.castSucc]
  · rw [h2, diagonalFrame_last]
    change ((∑ i : Fin 2, coordinateFrame (K := K) i j) k) = _
    rw [Fin.sum_univ_two]
    fin_cases j <;> fin_cases k <;> norm_num [coordinateFrame, blockIndex, finProdFinEquiv,
      Pi.single_apply, Fin.ext_iff, quarticFrame, Fin.castLE]

theorem quartic_upper_three [Infinite K] : fullGenericRank K 3 8 3 ≤ 50 := by
  have h := generic_block_conditions (K := K) (s := 2) (degree := 3)
  have hu := h.mono fun x hx => show ((polynomialMatrix K 3 8 3).map (MvPolynomial.eval x)).rank ≤ 50 from by
    rw [eval_polynomialMatrix]
    let v := fun i j k => x (i,j,k)
    obtain ⟨g,hg⟩ := block_normal_form v hx
    rw [← ambient_equiv_rank _ v g hg, diagonalFrame_eq_quartic]
    exact quartic_normal_three_upper K
  obtain ⟨x,hx,hm⟩ := (hu.and (generic_maxRank (polynomialMatrix K 3 8 3))).exists
  simpa only [hm, fullGenericRank] using hx

theorem quartic_rank_three [CharZero K] : fullGenericRank K 3 8 3 = 50 := by
  exact le_antisymm (quartic_upper_three K) (quartic_witness_3 K)

/-- Generic tangent rank is unchanged by extension of infinite coefficient fields. -/
theorem fullGenericRank_baseChange {L : Type*} [Field L] [Infinite K] [Infinite L]
    (f : K →+* L) (p n r : ℕ) : fullGenericRank K p n r = fullGenericRank L p n r := by
  let σ := Fin r × Fin (p+1) × Fin n
  let A := polynomialMatrix K p n r
  let φ : MvPolynomial σ K →+* MvPolynomial σ L := MvPolynomial.map f
  have hA : polynomialMatrix L p n r = A.map φ := by
    dsimp only [A, φ, polynomialMatrix]
    rw [frameMatrix_map]
    simp
  let e := algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K))
  let g := algebraMap (MvPolynomial σ L) (FractionRing (MvPolynomial σ L))
  have he : Function.Injective e := IsFractionRing.injective _ _
  have hg : Function.Injective (g.comp φ) :=
    (IsFractionRing.injective (MvPolynomial σ L) _).comp (MvPolynomial.map_injective _ f.injective)
  rw [fullGenericRank_eq_fractionRank, fullGenericRank_eq_fractionRank, hA]
  change (A.map e).rank = ((A.map φ).map g).rank
  have hm : (A.map φ).map g = A.map (g.comp φ) := rfl
  rw [hm]
  exact le_antisymm (RankCertificate.rank_map_le_of_injective A e _ hg)
    (RankCertificate.rank_map_le_of_injective A _ e he)

/-- The remaining open-locus claim for the fourth graph. An ambient equivalence
is required to carry the entire tuple to the given diagonal normal form. -/
def QuarticFourNormalLocus : Prop :=
  Generic (fun x : Fin 4 × Fin 4 × Fin 8 → K =>
    ∃ (g : (Fin 8 → K) ≃ₗ[K] (Fin 8 → K)) (eigenvalues : Fin 4 → K), ∀ i : Fin 4,
      (Submodule.span K (Set.range (quarticDiagonal eigenvalues i))).map g.toLinearMap =
        Submodule.span K (Set.range fun j a => x (i,j,a)))

theorem quartic_upper_four_of_normal_form [Infinite K] (h : QuarticFourNormalLocus K) :
    fullGenericRank K 3 8 4 ≤ 64 := by
  have hu := h.mono fun x hx =>
    show ((polynomialMatrix K 3 8 4).map (MvPolynomial.eval x)).rank ≤ 64 from by
      rw [eval_polynomialMatrix]
      obtain ⟨g,eigenvalues,hg⟩ := hx
      rw [← ambient_equiv_rank _ _ g hg]
      exact quartic_diagonal_upper eigenvalues
  obtain ⟨x,hx,hm⟩ := (hu.and (generic_maxRank (polynomialMatrix K 3 8 4))).exists
  rwa [hm] at hx

theorem quartic_rank_four_of_normal_form [CharZero K] (h : QuarticFourNormalLocus K) :
    fullGenericRank K 3 8 4 = 64 := by
  exact le_antisymm (quartic_upper_four_of_normal_form K h) (quartic_witness_4 K)

/-- The normal-form proof can be carried out in an extension field, so the
base field does not need to contain the eigenvalues. -/
theorem quartic_rank_four_of_extension [CharZero K] {L : Type*} [Field L] [Infinite L]
    (f : K →+* L) (normal : QuarticFourNormalLocus L) :
    fullGenericRank K 3 8 4 = 64 := by
  refine le_antisymm ?_ (quartic_witness_4 K)
  rw [fullGenericRank_baseChange K f]
  exact quartic_upper_four_of_normal_form L normal

end

end BDD.GeneralDegree
