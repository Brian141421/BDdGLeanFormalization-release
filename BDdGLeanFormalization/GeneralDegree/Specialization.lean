module

public import BDdGLeanFormalization.GeneralDegree.Budgets
public import Mathlib.Algebra.MvPolynomial.Monad

/-! # Simultaneous genericity on a common polynomial parameter space -/

open Module MvPolynomial PolynomialRank

namespace BDD.GeneralDegree

@[expose] public section

variable {K σ τ : Type*} [Field K]

/-- Pull back a particular polynomial open locus. One lift of a point on the
locus certifies nonvanishing of the pulled-back polynomial. -/
theorem generic_of_polynomial_lift (f : τ → MvPolynomial σ K)
    {P : (τ → K) → Prop} (p : MvPolynomial τ K)
    (hp : ∀ y, eval y p ≠ 0 → P y)
    (witness : ∃ x : σ → K, eval (fun a => eval x (f a)) p ≠ 0) :
    Generic (fun x : σ → K => P (fun a => eval x (f a))) := by
  have he (x : σ → K) : eval x (bind₁ f p) = eval (fun a => eval x (f a)) p :=
    eval₂Hom_bind₁ _ _ _ _
  obtain ⟨x,hx⟩ := witness
  refine ⟨bind₁ f p, fun h => hx (by rw [← he, h, map_zero]), fun y hy => hp _ ?_⟩
  rwa [← he]

/-- Rank after polynomial substitution is generic as soon as the specialized
family has one successful witness. -/
theorem generic_specialized_rank {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n (MvPolynomial τ K)) (f : τ → MvPolynomial σ K)
    {b : ℕ} (h : ∃ x : σ → K, b ≤ (A.map (eval fun a => eval x (f a))).rank) :
    Generic (fun x : σ → K => b ≤ (A.map (eval fun a => eval x (f a))).rank) := by
  let B := A.map (bind₁ f)
  have he (x : σ → K) : B.map (eval x) = A.map (eval fun a => eval x (f a)) := by
    ext
    exact eval₂Hom_bind₁ _ _ _ _
  obtain ⟨x,hx⟩ := h
  rw [← he] at hx
  exact (generic_rank_ge B hx).mono fun y hy => he y ▸ hy

/-- Separate witnesses for the two polynomial substitutions suffice even when their
parameters overlap. The geometric trace containment and quotient rank comparisons
are assumed only on the indicated open domain. -/
theorem rank_glue_with_lifts {V W α β i j a b : Type*}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [AddCommGroup W] [Module K W]
    [Fintype i] [Fintype j] [Fintype a] [Fintype b]
    (π : V →ₗ[K] W) (S T : (σ → K) → Submodule K V)
    (L : Matrix i j (MvPolynomial α K)) (R : Matrix a b (MvPolynomial β K))
    (left : α → MvPolynomial σ K) (right : β → MvPolynomial σ K)
    {l r pl pr : ℕ} {valid : (σ → K) → Prop}
    (hc : Compatible ((pl : ℤ)+pr-l-r) ((pl : ℤ)-l) ((pr : ℤ)-r))
    (hv : Generic valid)
    (hl : ∃ x : σ → K, min l pl ≤ (L.map (eval fun z => eval x (left z))).rank)
    (hr : ∃ x : σ → K, min r pr ≤ (R.map (eval fun z => eval x (right z))).rank)
    (ht : ∀ x, valid x → T x ≤ S x ⊓ π.ker)
    (hL : ∀ x, valid x → (L.map (eval fun z => eval x (left z))).rank ≤ finrank K (T x))
    (hR : ∀ x, valid x → (R.map (eval fun z => eval x (right z))).rank ≤ finrank K ((S x).map π)) :
    Generic (fun x => valid x ∧ min (l+r) (pl+pr) ≤ finrank K (S x)) := by
  have h := hv.and ((generic_specialized_rank L left hl).and (generic_specialized_rank R right hr))
  apply h.mono
  intro x hx
  refine ⟨hx.1, ?_⟩
  rw [← target_split hc, add_comm]
  exact (Nat.add_le_add (hx.2.2.trans (hR x hx.1)) (hx.2.1.trans (hL x hx.1))).trans
    (Trivector.rank_glue π (S x) (T x) (ht x hx.1))

/-- A rank witnessed at a specialization is realized on any specified
nonempty polynomial open in the deformation parameter space. Taking one
variable gives the usual one-parameter polynomial deformation. -/
theorem rank_of_polynomial_deformation [Infinite K] {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n (MvPolynomial σ K)) (x₀ : σ → K) {r : ℕ}
    (h : r ≤ (A.map (eval x₀)).rank)
    {legal : (σ → K) → Prop} (hlegal : Generic legal) :
    ∃ x, legal x ∧ r ≤ (A.map (eval x)).rank :=
  (hlegal.and (generic_rank_ge A h)).exists

end

end BDD.GeneralDegree
