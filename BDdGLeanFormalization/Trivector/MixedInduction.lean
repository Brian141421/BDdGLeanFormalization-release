module

public import BDdGLeanFormalization.Trivector.FrameRank
public import BDdGLeanFormalization.Trivector.Rectangular

/-! # Mixed quotient problems and simultaneous trace gluing -/

open Module Set Set.powersetCard PolynomialRank MvPolynomial exteriorPower

namespace Trivector

@[expose] public section

variable {K I P σ : Type*} [Field K]

/-- Full row rank of a family represented by polynomial coefficient columns. -/
theorem generic_independent_columns [Fintype I] [Fintype P]
    (A : Matrix I P (MvPolynomial σ K))
    (h : ∃ x : σ → K, LinearIndependent K (A.map (eval x)).col) :
    Generic (fun x : σ → K => LinearIndependent K (A.map (eval x)).col) := by
  have he (x : σ → K) : LinearIndependent K (A.map (eval x)).col ↔
      Fintype.card P ≤ (A.map (eval x)).rank := by
    rw [Matrix.rank_eq_finrank_span_cols, linearIndependent_iff_card_le_finrank_span]
    rfl
  obtain ⟨x,hx⟩ := h
  exact (generic_rank_ge A ((he x).mp hx)).mono fun y hy => (he y).mpr hy

variable [Fintype I] [LinearOrder I] [Fintype P]

/-- A mixed rank witness uses full frames with the specified zero restrictions. -/
def MixedWitness (e : P → Fin 3 → I → Option σ) (J : Set (powersetCard I 3))
    [Fintype J] (k : ℕ) : Prop :=
  ∃ x : σ → K, (∀ p, LinearIndependent K (patternFrame e x p)) ∧
    k ≤ (restrictRows (J := J) (frameMatrix (patternFrame e x))).rank

theorem generic_of_mixedWitness (e : P → Fin 3 → I → Option σ) (J : Set (powersetCard I 3))
    [Fintype J] {k : ℕ} (h : MixedWitness (K := K) e J k) :
    Generic (fun x : σ → K => (∀ p, LinearIndependent K (patternFrame e x p)) ∧
      k ≤ (restrictRows (J := J) (frameMatrix (patternFrame e x))).rank) := by
  obtain ⟨x,hx,hk⟩ := h
  let F (p : P) : Matrix I (Fin 3) (MvPolynomial σ K) :=
    Matrix.of fun j i => patternFrame e X p i j
  have hF (y : σ → K) (p : P) : ((F p).map (eval y)).col = patternFrame e y p := by
    funext i j
    change eval y (patternFrame e X p i j) = patternFrame e y p i j
    cases h : e p i j <;> simp [patternFrame, h]
  have hg := Generic.forall_fintype (fun p y => LinearIndependent K (patternFrame e y p))
    (fun p => (generic_independent_columns (F p) ⟨x, by rw [hF]; exact hx p⟩).mono
      fun y hy => by rwa [hF] at hy)
  let A := restrictRows (J := J) (polynomialFrameMatrix (K := K) e)
  have he (y : σ → K) : A.map (eval y) = restrictRows (J := J) (frameMatrix (patternFrame e y)) := by
    change restrictRows (J := J) ((polynomialFrameMatrix e).map (eval y)) = _
    rw [eval_polynomialFrameMatrix]
  have hA : k ≤ (A.map (eval x)).rank := by rwa [he]
  exact hg.and ((generic_rank_ge A hA).mono fun y hy => by rwa [he] at hy)

/-- The two fixed blocks of width 27 in the ordered frame coordinates. -/
def inLeftBlock {n : ℕ} (i : Fin n) : Prop := i.val < 27
def inRightBlock {n : ℕ} (i : Fin n) : Prop := 27 ≤ i.val ∧ i.val < 54

instance {n : ℕ} (i : Fin n) : Decidable (inLeftBlock i) := inferInstanceAs (Decidable (i.val < 27))
instance {n : ℕ} (i : Fin n) : Decidable (inRightBlock i) :=
  inferInstanceAs (Decidable (27 ≤ i.val ∧ i.val < 54))

def keepF (n : ℕ) : Set (powersetCard (Fin n) 3) :=
  {s | ∃ i ∈ s.val, inLeftBlock i}

def keepB (n : ℕ) : Set (powersetCard (Fin n) 3) :=
  {s | (∃ i ∈ s.val, inLeftBlock i) ∧ (∃ i ∈ s.val, inRightBlock i)}

noncomputable instance (n : ℕ) : Fintype (keepF n) := Fintype.ofFinite _
noncomputable instance (n : ℕ) : Fintype (keepB n) := Fintype.ofFinite _

/-- A zero pattern on the ambient point labels. -/
def maskedPattern {N V : Type*} (allowed : N → V → Prop) [DecidableRel allowed] :
    N → Fin 3 → V → Option (N × Fin 3 × V) :=
  fun p i j => if allowed p j then some (p,i,j) else none

abbrev BPoints (n : ℕ) := Fin (restrictedCount n) ⊕ Fin (restrictedCount n) ⊕ Fin 81
abbrev FPoints (n e : ℕ) := Fin (insideCount n e) ⊕ Fin (freeCount n)

def bAllowed (n : ℕ) (p : BPoints n) (j : Fin n) : Prop :=
  match p with
  | .inl _ => ¬ inLeftBlock j
  | .inr (.inl _) => ¬ inRightBlock j
  | .inr (.inr _) => True

instance (n : ℕ) : DecidableRel (bAllowed n) :=
  fun p j => match p with
  | .inl _ => inferInstanceAs (Decidable (¬ inLeftBlock j))
  | .inr (.inl _) => inferInstanceAs (Decidable (¬ inRightBlock j))
  | .inr (.inr _) => inferInstanceAs (Decidable True)

def fAllowed (n e : ℕ) (p : FPoints n e) (j : Fin n) : Prop :=
  match p with
  | .inl _ => ¬ inLeftBlock j
  | .inr _ => True

instance (n e : ℕ) : DecidableRel (fAllowed n e) :=
  fun p j => match p with
  | .inl _ => inferInstanceAs (Decidable (¬ inLeftBlock j))
  | .inr _ => inferInstanceAs (Decidable True)

/-- The balanced two-block quotient problem of Theorem 35. -/
def B (K : Type*) [Field K] (n : ℕ) : Prop :=
  MixedWitness (K := K) (maskedPattern (bAllowed n)) (keepB n) (729*(n-28))

/-- The two orders of the one-block quotient problem of Theorem 36. -/
def F (K : Type*) [Field K] (n : ℕ) (e : Fin 2) : Prop :=
  MixedWitness (K := K) (maskedPattern (fAllowed n e.val)) (keepF n)
    (if e.val = 0 then W n-H n else W n)

section Gluing

variable {L R τ υ : Type*}
  [AddCommGroup L] [Module K L] [FiniteDimensional K L]
  [AddCommGroup R] [Module K R]

/-- The trace and quotient conditions can share any coordinates allowed by two
injective renamings. Their independent witnesses give one parent evaluation. -/
theorem glued_rank_of_shared_parameters [Infinite K]
    (π : L →ₗ[K] R) (S T : (σ → K) → Submodule K L)
    (eL : τ → σ) (eR : υ → σ) (hiL : Function.Injective eL) (hiR : Function.Injective eR)
    {leftRank rightRank : ℕ} {PL : (τ → K) → Prop} {PR : (υ → K) → Prop}
    {valid : (σ → K) → Prop}
    (hL : Generic PL) (hR : Generic PR) (hv : Generic valid)
    (htrace : ∀ x, valid x → PL (x ∘ eL) → T x ≤ S x ⊓ π.ker ∧ leftRank ≤ finrank K (T x))
    (hproj : ∀ x, valid x → PR (x ∘ eR) → rightRank ≤ finrank K ((S x).map π)) :
    ∃ x, valid x ∧ leftRank+rightRank ≤ finrank K (S x) := by
  obtain ⟨x, hx, hl, hr⟩ := (hv.and ((hL.rename eL hiL).and (hR.rename eR hiR))).exists
  obtain ⟨ht, hd⟩ := htrace x hx hl
  refine ⟨x, hx, ?_⟩
  rw [add_comm]
  exact (Nat.add_le_add (hproj x hx hr) hd).trans (rank_glue π (S x) (T x) ht)

end Gluing

/-- The preferred five mixed inputs propagate through the geometric B and F
step rules. Both rules have their exact mixed rank predicates as hypotheses. -/
theorem mixed_coverage
    (rect : ∀ d, 4 ≤ d → d ≤ 7 → Rect K d)
    (b0 : B K 54)
    (f0 : ∀ n, 31 ≤ n → n ≤ 57 → ∀ e, F K n e)
    (bStep : ∀ n d, 54 ≤ n → 4 ≤ d → d ≤ 7 → B K n → Rect K d → B K (n+d))
    (fStep : ∀ n e, 58 ≤ n → B K n → F K (n-27) e → F K n e) :
    (∀ n, 58 ≤ n → B K n) ∧ (∀ n, 31 ≤ n → ∀ e, F K n e) := by
  have hb := b_coverage (B K) b0 (fun n d hn hd hd' h => bStep n d hn hd hd' h (rect d hd hd'))
  exact ⟨hb, f_coverage (B K) (F K) hb f0 fStep⟩

end

end Trivector
