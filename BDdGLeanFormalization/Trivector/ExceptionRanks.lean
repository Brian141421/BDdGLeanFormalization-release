module

public import BDdGLeanFormalization.Trivector.Classification
public import BDdGLeanFormalization.Trivector.RankMaxima
public import BDdGLeanFormalization.Trivector.NormalRank7
public import BDdGLeanFormalization.Trivector.NormalRank9
public import BDdGLeanFormalization.Trivector.FillingNine

/-! # Exact exceptional generic ranks from the open normal forms -/

open PolynomialRank MvPolynomial

namespace Trivector

@[expose] public section

variable {K : Type*} [Field K]

theorem standard7_eq_cast : standard7 (K := K) = fun p i j => (normal7 p i j : K) := by
  have h₀ (u : Fin 2 → Fin 7 → K) (z : Fin 7 → K) :
      Fin.snoc (α := fun _ => Fin 7 → K) u z (0 : Fin 3) = u 0 := Fin.snoc_castSucc _ _ (0 : Fin 2)
  have h₁ (u : Fin 2 → Fin 7 → K) (z : Fin 7 → K) :
      Fin.snoc (α := fun _ => Fin 7 → K) u z (1 : Fin 3) = u 1 := Fin.snoc_castSucc _ _ (1 : Fin 2)
  have h₂ (u : Fin 2 → Fin 7 → K) (z : Fin 7 → K) :
      Fin.snoc (α := fun _ => Fin 7 → K) u z (2 : Fin 3) = z := Fin.snoc_last _ _
  funext p i j
  refine Fin.lastCases (motive := fun p => standard7 p i j = (normal7 p i j : K)) ?_ (fun q => ?_) p
  · rw [show Fin.last 2 = (2 : Fin 3) from rfl, standard7_last]
    fin_cases i <;> fin_cases j <;>
      norm_num [normal7, bitFrame, normalMasks7, h₀,h₁,h₂, standardBlock7, extra7,
        Pi.single_apply, blockLabel7, unitFinOne, finProdFinEquiv, finSumFinEquiv,
        Fin.natAdd, Fin.castSucc, Fin.ext_iff, Nat.testBit]
  · rw [show q.castSucc = firstBlock7 q from rfl, standard7_first]
    fin_cases q <;> fin_cases i <;> fin_cases j <;>
      norm_num [normal7, bitFrame, normalMasks7, standardBlock7, firstBlock7,
        Pi.single_apply, blockLabel7, unitFinOne, finProdFinEquiv, finSumFinEquiv,
        Fin.natAdd, Fin.castSucc, Fin.ext_iff, Nat.testBit]

set_option maxRecDepth 3000 in
theorem standard9_eq_cast : standard9 (K := K) = fun p i j => (normal9 p i j : K) := by
  funext p i j
  refine Fin.lastCases (motive := fun p => standard9 p i j = (normal9 p i j : K)) ?_ (fun q => ?_) p
  · rw [show Fin.last 3 = (3 : Fin 4) from rfl, standard9_last]
    change ((∑ l : Fin 3, standardBlock9 (K := K) l i) j) = _
    simp only [Finset.sum_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      norm_num [normal9, bitFrame, normalMasks9, standardBlock9, blockLabel9, finProdFinEquiv,
        Pi.single_apply, Fin.ext_iff, Nat.testBit]
  · rw [show q.castSucc = firstBlock9 q from rfl, standard9_first]
    fin_cases q <;> fin_cases i <;> fin_cases j <;>
      norm_num [normal9, bitFrame, normalMasks9, standardBlock9, firstBlock9, blockLabel9,
        finProdFinEquiv, Pi.single_apply, Fin.castSucc, Fin.ext_iff, Nat.testBit]

theorem exceptional_seven [Infinite K] : fullGenericRank K 7 3 = 34 := by
  rw [seven_rank_eq_normal, standard7_eq_cast]
  exact rank_normal7 K

theorem exceptional_nine [Infinite K] : fullGenericRank K 9 4 = 74 := by
  rw [nine_rank_eq_normal, standard9_eq_cast]
  exact rank_normal9 K

/-- A fourth coordinate plane supplies the missing monomial in dimension seven. -/
theorem seven_upper_neighbor : 35 ≤ fullGenericRank K 7 4 := by
  let f : Frame K (Fin 7) := fun i => Pi.single (missingSeven i) 1
  let w : Fin 4 → Frame K (Fin 7) := Fin.snoc (α := fun _ => Frame K (Fin 7)) standard7 f
  let A := frameMatrix w
  let e (c : Fin 3 × (Fin 3 × Fin 7)) : Fin 4 × (Fin 3 × Fin 7) :=
    (c.1.castSucc,c.2)
  let s := Set.powersetCard.ofFinEmbEquiv missingSeven
  have htrace : A.submatrix id e = frameMatrix (standard7 (K := K)) := by
    have hs : (fun p : Fin 3 => w p.castSucc) = standard7 := funext (Fin.snoc_castSucc _ _)
    change frameMatrix (fun p : Fin 3 => w p.castSucc) = _
    rw [hs]
  have hzero (i : Unit) (c : Fin 3 × (Fin 3 × Fin 7)) : A ((fun _ : Unit => s) i) (e c) = 0 := by
    change (A.submatrix id e) s c = 0
    rw [htrace]
    exact missingSeven_frameMatrix_zero c
  have hing := rank_restrict_add_trace A id e (fun _ : Unit => s) hzero
  rw [htrace, standard7_eq_cast, rank_normal7] at hing
  let c : Fin 4 × (Fin 3 × Fin 7) := (Fin.last 3, 2, missingSeven 2)
  have hentry : A s c = 1 := by
    have hw : w (Fin.last 3) = f := Fin.snoc_last _ _
    unfold A frameMatrix c
    simp only [Set.powersetCard.ofFinEmbEquiv, Matrix.of_apply, s]
    have hs : Set.powersetCard.ofFinEmbEquiv.symm s = missingSeven :=
      Equiv.symm_apply_apply _ _
    change (Matrix.of (fun i j : Fin 3 => if i = (2 : Fin 3) then
      (if Set.powersetCard.ofFinEmbEquiv.symm s j = missingSeven 2 then (1 : K) else 0)
      else w (Fin.last 3) i (Set.powersetCard.ofFinEmbEquiv.symm s j))).det = 1
    rw [hs, hw, Matrix.det_fin_three]
    simp [f, Pi.single_apply, missingSeven.injective.eq_iff]
  have hr : 1 ≤ (A.submatrix (fun _ : Unit => s) id).rank := by
    have hh : (A.submatrix (fun _ : Unit => s) (fun _ : Unit => c)) =
        (1 : Matrix Unit Unit K) := by
      ext i j
      cases i
      cases j
      simp [Matrix.submatrix_apply, hentry]
    have hl := Matrix.rank_submatrix_le (A.submatrix (fun _ : Unit => s) id) id
      (fun _ : Unit => c)
    change (A.submatrix (fun _ : Unit => s) (fun _ : Unit => c)).rank ≤ _ at hl
    rw [hh, Matrix.rank_one] at hl
    exact hl
  have hmax := rank_le_fullGenericRank w
  change A.rank ≤ _ at hmax
  omega

/-- The all-dimension classification with the exceptional ranks and their neighbors supplied. -/
theorem classification_with_checked_exceptions [Infinite K]
    (rect : ∀ d, 4 ≤ d → d ≤ 7 → Rect K d)
    (b54 : B K 54)
    (fBases : ∀ n, 31 ≤ n → n ≤ 57 → ∀ e, F K n e)
    (ordinaryBases : ∀ n, 8 ≤ n → n ≤ 43 → n ≠ 9 → OrdinaryCheckpoints K n) :
    ∀ n r, 6 ≤ n → fullGenericRank K n r = expectedRank n r := by
  apply classification_of_rectangular_extension rect b54 fBases ?_ exceptional_seven exceptional_nine
  intro n hn h43
  by_cases h : n=6
  · subst n
    exact checkpoint_six_symbolic
  · by_cases h7 : n=7
    · subst n
      exact ⟨seven_lower_neighbor, seven_upper_neighbor⟩
    · by_cases h9 : n=9
      · subst n
        exact ⟨nine_lower_neighbor, nine_filling K⟩
      · exact ordinaryBases n (by omega) h43 h9

end

end Trivector
