module

public import BDdGLeanFormalization.Rank.Lifting
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Data.Finsupp.Weight
import Mathlib.Tactic

/-! # The Jacobian criterion for polynomial dominance in characteristic zero -/

open MvPolynomial Matrix

namespace BDD.Geometry

@[expose] public section

variable {K σ τ : Type*} [Field K]

/-- The rows are the gradients of the coordinate polynomials. -/
noncomputable def jacobian (f : τ → MvPolynomial σ K) : Matrix τ σ (MvPolynomial σ K) :=
  Matrix.of fun j i => pderiv i (f j)

theorem pderiv_bind [Fintype τ] (f : τ → MvPolynomial σ K) (i : σ)
    (p : MvPolynomial τ K) :
    pderiv i (bind₁ f p) = ∑ j, bind₁ f (pderiv j p) * pderiv i (f j) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    simp only [map_mul, bind₁_X_right, pderiv_mul, hp, pderiv_X, Pi.single_apply]
    rw [Finset.sum_mul]
    simp only [map_add, map_mul, bind₁_X_right, add_mul, Finset.sum_add_distrib]
    congr 1
    · apply Finset.sum_congr rfl
      intro a _
      ring
    · simp [apply_ite]

private theorem pderiv_totalDegree_lt [Fintype τ] {p : MvPolynomial τ K} {i : τ}
    (h : pderiv i p ≠ 0) : (pderiv i p).totalDegree < p.totalDegree := by
  classical
  have hm (s : τ →₀ ℕ) (hs : s ∈ (pderiv i p).support) :
      (s.sum fun _ e => e)+1 ≤ p.totalDegree := by
    rw [mem_support_iff, coeff_pderiv] at hs
    have hn : p.coeff (s + Finsupp.single i 1) ≠ 0 := left_ne_zero_of_mul hs
    have hb := le_totalDegree (mem_support_iff.mpr hn)
    simp only [Finsupp.sum_fintype _ (fun _ e => e) (fun _ => rfl), Finsupp.add_apply,
      Finset.sum_add_distrib, Finsupp.single_apply, ] at hb ⊢
    simpa [eq_comm] using hb
  have hp : 0 < p.totalDegree := by
    obtain ⟨s, hs⟩ := support_nonempty.mpr h
    have := hm s hs
    omega
  rw [totalDegree, Finset.sup_lt_iff hp]
  exact fun s hs => hm s hs

private theorem exists_pderiv_ne_zero [CharZero K] {p : MvPolynomial τ K}
    (hp : 0 < p.totalDegree) : ∃ i, pderiv i p ≠ 0 := by
  classical
  have hn : ∃ s ∈ p.support, s ≠ 0 := by
    by_contra! h
    have hz : p.totalDegree ≤ 0 := Finset.sup_le fun s hs => by simp [h s hs]
    omega
  obtain ⟨s,hs,hne⟩ := hn
  obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hi' := Finsupp.mem_support_iff.mp hi
  refine ⟨i, fun hz => ?_⟩
  have hc := congrArg (fun q : MvPolynomial τ K => q.coeff (s-Finsupp.single i 1)) hz
  rw [coeff_pderiv, Finsupp.sub_add_single_one_cancel hi'] at hc
  change _ = 0 at hc
  have he := (mul_eq_zero.mp hc).resolve_left (mem_support_iff.mp hs)
  norm_cast at he

/-- Independent rows of the Jacobian over the rational function field imply
algebraic independence of the coordinates. -/
theorem algebraicIndependent_of_genericJacobian [Fintype τ] [CharZero K]
    (f : τ → MvPolynomial σ K)
    (h : LinearIndependent (FractionRing (MvPolynomial σ K))
      ((jacobian f).map (algebraMap _ (FractionRing (MvPolynomial σ K)))).row) :
    AlgebraicIndependent K f := by
  classical
  let e := algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K))
  have stable (p : MvPolynomial τ K) (hp : bind₁ f p = 0) :
      ∀ j, bind₁ f (pderiv j p) = 0 := by
    have hl : ∑ j, e (bind₁ f (pderiv j p)) • ((jacobian f).map e).row j = 0 := by
      funext i
      have he := pderiv_bind f i p
      rw [hp, map_zero] at he
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.row,
        jacobian, Matrix.of_apply, Matrix.map_apply, map_sum, map_mul, map_zero] using
          (congrArg e he).symm
    exact fun j => (IsFractionRing.injective _ _) ((Fintype.linearIndependent_iff.mp h _ hl j).trans
      (map_zero _).symm)
  have main (p : MvPolynomial τ K) (hp : bind₁ f p = 0) : p = 0 := by
    generalize hd : p.totalDegree = n
    induction n using Nat.strong_induction_on generalizing p with
    | ind n ih =>
      by_cases hn : n=0
      · have he := (totalDegree_eq_zero_iff_eq_C.mp (hd.trans hn))
        rw [he, bind₁_C_right, C_eq_zero] at hp
        rw [he, hp, map_zero]
      · obtain ⟨j,hj⟩ := exists_pderiv_ne_zero (p := p) (by omega)
        exact (hj (ih _ ((pderiv_totalDegree_lt hj).trans_eq hd) _ (stable p hp j) rfl)).elim
  apply (algebraicIndependent_iff_ker_eq_bot).mpr
  ext p
  exact ⟨fun h => main p h, fun h => h.symm ▸ map_zero _⟩

/-- A surjective evaluated Jacobian at a single point proves dominance. -/
theorem algebraicIndependent_of_surjectiveJacobian [Fintype σ] [Fintype τ] [CharZero K]
    (f : τ → MvPolynomial σ K) (x : σ → K)
    (h : Function.Surjective ((jacobian f).map (eval x)).mulVec) :
    AlgebraicIndependent K f := by
  apply algebraicIndependent_of_genericJacobian f
  rw [linearIndependent_iff_card_le_finrank_span, Set.finrank, ← Matrix.rank_eq_finrank_span_row]
  have hf : Fintype.card τ = ((jacobian f).map (eval x)).rank := by
    rw [Matrix.rank, LinearMap.range_eq_top.mpr h, finrank_top, Module.finrank_pi]
  rw [hf]
  exact RankCertificate.rank_map_le_of_injective _ _ _ (IsFractionRing.injective _ _)

/-- Polynomial identities on a nonempty principal open subset of a dominant
parameterization hold on the entire target. -/
theorem identity_of_dominant_on_open [Infinite K]
    (f : τ → MvPolynomial σ K) (hf : AlgebraicIndependent K f)
    (p : MvPolynomial τ K)
    (h : PolynomialRank.Generic fun x : σ → K => eval (fun j => eval x (f j)) p = 0) :
    p = 0 := by
  obtain ⟨q,hq,hh⟩ := h
  have hz : q * bind₁ f p = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_mul, map_zero]
    by_cases hx : eval x q = 0
    · rw [hx, zero_mul]
    · rw [show eval x (bind₁ f p) = eval (fun j => eval x (f j)) p from eval₂Hom_bind₁ ..,
        hh x hx, mul_zero]
  exact hf (by simpa using (mul_eq_zero.mp hz).resolve_left hq)

end

end BDD.Geometry
