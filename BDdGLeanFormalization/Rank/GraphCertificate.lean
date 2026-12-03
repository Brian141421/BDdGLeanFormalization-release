module

public import BDdGLeanFormalization.Rank.Checker
public import BDdGLeanFormalization.Rank.ExteriorSigns
public import Mathlib.Data.Fintype.Powerset

/-! # Graph seeds, actual orbit frames, and critical rank certificates -/

open Module Set Set.powersetCard exteriorPower

namespace RankCertificate

@[expose] public section

variable {K β : Type*} [Field K] {k d : ℕ}

abbrev GraphRows (k d : ℕ) := powersetCard (Fin k ⊕ Fin d) k
abbrev GraphColumns (k d : ℕ) := Unit ⊕ (Fin k × Fin d)

/-- A graph seed carries the complementary block, so the identity pivot block
and all array dimensions are part of the construction. -/
structure GraphSeed (K β : Type*) (k d : ℕ) where
  bits : Finset β
  frame : Matrix (Fin k) (Fin d) K

def chartIndices (k d : ℕ) : List (Unit × GraphColumns k d) :=
  ((), .inl ()) :: (List.finRange k).flatMap fun i =>
    (List.finRange d).map fun j => ((), .inr (i, j))

theorem mem_chartIndices (x : Unit × GraphColumns k d) : x ∈ chartIndices k d := by
  rcases x with ⟨⟨⟩, ⟨⟩ | ⟨i, j⟩⟩
  · exact List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
      ⟨i, List.mem_finRange _, List.mem_map.mpr ⟨j, List.mem_finRange _, rfl⟩⟩)

variable [LinearOrder (Fin (k+1) ⊕ Fin d)]

/-- The finite list of determinant columns sent to the reference elimination. -/
def GraphSeed.toStage (s : GraphSeed K β (k+1) d) : Stage K (GraphRows (k+1) d) β :=
  ⟨s.bits, (chartIndices (k+1) d).map (graphTangentMatrix (fun _ : Unit => s.frame)).col⟩

/-- Normalize a graph frame after applying the selected diagonal signs. -/
def signedFrame (w : (Fin (k+1) ⊕ Fin d) → β → Bool) (g : Finset β)
    (A : Matrix (Fin (k+1)) (Fin d) K) : Matrix (Fin (k+1)) (Fin d) K :=
  signedGraph A (fun i => signScalar w g (.inl i)) (fun j => signScalar w g (.inr j))

/-- Each index names an actual normalized frame, with orbit multiplicity. -/
abbrev ExpandedIndex (cert : List (GraphSeed K β (k+1) d)) :=
  Σ i : Fin cert.length, Finset {t // t ∈ (cert.get i).bits}

def expand (w : (Fin (k+1) ⊕ Fin d) → β → Bool) (cert : List (GraphSeed K β (k+1) d))
    (ig : ExpandedIndex cert) : Matrix (Fin (k+1)) (Fin d) K :=
  signedFrame w (ig.2.map (Function.Embedding.subtype _)) (cert.get ig.1).frame

private theorem graph_span_one (A : Matrix (Fin (k+1)) (Fin d) K) :
    Submodule.span K (range (graphTangentMatrix (fun _ : Unit => A)).col) =
      (wedgePiece (Submodule.span K (range (graphFrame A))) k).map
        ((Pi.basisFun K (Fin (k+1) ⊕ Fin d)).exteriorPower (k+1)).equivFun.toLinearMap := by
  rw [span_col_graphTangentMatrix, iSup_const]

theorem span_signedFrame [DecidableEq β] (w : (Fin (k+1) ⊕ Fin d) → β → Bool)
    (g : Finset β) (A : Matrix (Fin (k+1)) (Fin d) K) :
    (Submodule.span K (range (graphTangentMatrix (fun _ : Unit => A)).col)).map
      (signEquiv (exteriorWeight w) g).toLinearMap =
    Submodule.span K (range (graphTangentMatrix (fun _ : Unit => signedFrame w g A)).col) := by
  rw [graph_span_one, graph_span_one, ← Submodule.map_comp]
  let E := ((Pi.basisFun K (Fin (k+1) ⊕ Fin d)).exteriorPower (k+1)).equivFun
  have he : ((signEquiv (exteriorWeight w) g).toLinearMap).comp E.toLinearMap =
      E.toLinearMap.comp (exteriorPower.map (k+1) (signEquiv w g).toLinearMap) :=
    LinearMap.ext fun x => (exterior_sign_coords w g x).symm
  change Submodule.map (((signEquiv (exteriorWeight w) g).toLinearMap).comp E.toLinearMap) _ = _
  rw [he, Submodule.map_comp, map_wedgePiece_equiv]
  congr 2
  rw [signedFrame, span_graphFrame_signedGraph _ _ _ (fun i => signScalar_sq w g (.inl i))]
  have h : Sum.elim (fun i => signScalar (K := K) w g (.inl i))
      (fun j => signScalar w g (.inr j)) = signScalar w g := by
    funext i
    cases i <;> rfl
  rw [h]
  rfl

private theorem orbitSpan_univ_eq_iSup {ι α : Type*} [Fintype α]
    (w : ι → α → Bool) (xs : List (ι → K)) :
    orbitSpan w Finset.univ xs.get =
      ⨆ g : Finset α, (columnSpan xs).map (signEquiv w g).toLinearMap := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨g, _, j, rfl⟩
    apply le_iSup (fun g : Finset α => (columnSpan xs).map (signEquiv w g).toLinearMap) g
    exact Submodule.mem_map_of_mem (Submodule.subset_span (List.get_mem xs j))
  · apply iSup_le
    intro g
    rw [columnSpan, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    exact Submodule.subset_span ⟨g, Finset.subset_univ _, ⟨j, hj⟩, rfl⟩

private theorem span_graphSeed [DecidableEq β]
    (w : (Fin (k+1) ⊕ Fin d) → β → Bool) (s : GraphSeed K β (k+1) d) :
    s.toStage.span (exteriorWeight w) =
      ⨆ g : Finset {t // t ∈ s.bits}, Submodule.span K
        (range (graphTangentMatrix (fun _ : Unit =>
          signedFrame w (g.map (Function.Embedding.subtype _)) s.frame)).col) := by
  unfold Stage.span
  rw [orbitSpan_univ_eq_iSup]
  apply iSup_congr
  intro g
  rw [show s.toStage.columns = (chartIndices (k+1) d).map
      (graphTangentMatrix (fun _ : Unit => s.frame)).col from rfl,
    columnSpan_matrixCols _ _ mem_chartIndices, ← span_signedFrame]
  congr 1
  apply LinearMap.ext
  intro x
  funext i
  change (∏ t ∈ g, if exteriorWeight w i t.val then (-1 : K) else 1) * x i =
    (∏ t ∈ g.map (Function.Embedding.subtype _), if exteriorWeight w i t then (-1 : K) else 1) * x i
  rw [Finset.prod_map]
  rfl

private theorem accumulated_eq_iSup [DecidableEq β]
    (w : (Fin (k+1) ⊕ Fin d) → β → Bool) (cert : List (GraphSeed K β (k+1) d))
    (S : Submodule K (GraphRows (k+1) d → K)) :
    accumulated (exteriorWeight w) (cert.map GraphSeed.toStage) S =
      S ⊔ ⨆ i : Fin cert.length, (cert.get i).toStage.span (exteriorWeight w) := by
  induction cert generalizing S with
  | nil =>
    change S = S ⊔ ⨆ i : Fin 0, _
    simp
  | cons a cs ih =>
    change accumulated (exteriorWeight w) (cs.map GraphSeed.toStage)
      (S ⊔ a.toStage.span (exteriorWeight w)) = _
    rw [ih, sup_assoc]
    congr 1
    apply le_antisymm
    · apply sup_le
      · exact le_iSup (fun i : Fin (cs.length+1) => ((a :: cs).get i).toStage.span
          (exteriorWeight w)) 0
      · exact iSup_le fun i => le_iSup (fun j : Fin (cs.length+1) =>
          ((a :: cs).get j).toStage.span (exteriorWeight w)) i.succ
    · apply iSup_le
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact le_sup_left
      · exact (le_iSup (fun j : Fin cs.length => (cs.get j).toStage.span
          (exteriorWeight w)) j).trans le_sup_right

/-- The computed rank on abstract stages is the rank of the matrix of the
actual expanded graph frames over the same field, with the specified signs. -/
theorem accumulated_rank_eq_expanded [DecidableEq β]
    (w : (Fin (k+1) ⊕ Fin d) → β → Bool) (cert : List (GraphSeed K β (k+1) d)) :
    finrank K (accumulated (exteriorWeight w) (cert.map GraphSeed.toStage) ⊥) =
      (graphTangentMatrix (expand w cert)).rank := by
  classical
  have he : accumulated (exteriorWeight w) (cert.map GraphSeed.toStage) ⊥ =
      Submodule.span K (range (graphTangentMatrix (expand w cert)).col) := by
    rw [accumulated_eq_iSup, bot_sup_eq, span_col_graphTangentMatrix, Submodule.map_iSup, iSup_sigma]
    apply iSup_congr
    intro i
    rw [span_graphSeed]
    apply iSup_congr
    intro g
    rw [graph_span_one]
    rfl
  rw [Matrix.rank_eq_finrank_span_cols]
  exact congrArg (fun S : Submodule K (GraphRows (k+1) d → K) => finrank K S) he

/-- Check both critical ranks of a graph certificate. The prefix boundary is
given as a number of seeds and is checked against the number of expanded frames. -/
def checkGraphCertificate [DecidableEq β] [DecidableEq K]
    (rows : List (GraphRows (k+1) d)) (w : (Fin (k+1) ⊕ Fin d) → β → Bool)
    (cert : List (GraphSeed K β (k+1) d)) (prefixLen : ℕ) : Bool :=
  let M := (k+1+d).choose (k+1)
  let D := (k+1)*d+1
  checkStages rows (exteriorWeight w) (cert.map GraphSeed.toStage) prefixLen
    (M/D) ((M+D-1)/D) ((M/D)*D) M

theorem checkGraphCertificate_sound [DecidableEq β] [DecidableEq K]
    (rows : List (GraphRows (k+1) d)) (hrows : ∀ i, i ∈ rows)
    (w : (Fin (k+1) ⊕ Fin d) → β → Bool) (h₂ : (2 : K) ≠ 0)
    (cert : List (GraphSeed K β (k+1) d)) (prefixLen : ℕ)
    (h : checkGraphCertificate rows w cert prefixLen = true) :
    let M := (k+1+d).choose (k+1)
    let D := (k+1)*d+1
    (pointCount ((cert.take prefixLen).map GraphSeed.toStage) = M/D ∧
      pointCount (cert.map GraphSeed.toStage) = (M+D-1)/D) ∧
      (graphTangentMatrix (expand w (cert.take prefixLen))).rank = (M/D)*D ∧
      (graphTangentMatrix (expand w cert)).rank = M := by
  dsimp only
  have hc := checkStages_sound rows hrows (exteriorWeight w) h₂ (cert.map GraphSeed.toStage)
    prefixLen _ _ _ _ h
  rw [← List.map_take, accumulated_rank_eq_expanded, accumulated_rank_eq_expanded] at hc
  exact hc

/-- The expanded index counts each group element once, even if some normalized
frames coincide as matrices. -/
theorem card_expandedIndex [DecidableEq β] (cert : List (GraphSeed K β (k+1) d)) :
    Fintype.card (ExpandedIndex cert) = pointCount (cert.map GraphSeed.toStage) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_finset, Fintype.card_coe]
  induction cert with
  | nil => simp [pointCount]
  | cons a cs ih =>
    change (∑ i : Fin (cs.length+1), 2 ^ ((a :: cs).get i).bits.card) = _
    rw [Fin.sum_univ_succ (fun i : Fin (cs.length+1) => 2 ^ ((a :: cs).get i).bits.card)]
    change 2 ^ a.bits.card + (∑ i : Fin cs.length, 2 ^ (cs.get i).bits.card) = _
    rw [ih]
    rfl

/-- A modular graph certificate supplies the same critical lower bounds for
the two generic characteristic-zero chart matrices. -/
theorem checkGraphCertificate_generic [DecidableEq β]
    (rows : List (GraphRows (k+1) d)) (hrows : ∀ i, i ∈ rows)
    (w : (Fin (k+1) ⊕ Fin d) → β → Bool)
    (cert : List (GraphSeed (ZMod 3) β (k+1) d)) (prefixLen : ℕ)
    (h : checkGraphCertificate rows w cert prefixLen = true) :
    let M := (k+1+d).choose (k+1)
    let D := (k+1)*d+1
    let I := ExpandedIndex (cert.take prefixLen)
    let J := ExpandedIndex cert
    (M/D)*D ≤ ((genericGraphMatrix I).map
      (algebraMap (MvPolynomial (I × Fin (k+1) × Fin d) ℤ)
        (FractionRing (MvPolynomial (I × Fin (k+1) × Fin d) ℤ)))).rank ∧
    M ≤ ((genericGraphMatrix J).map
      (algebraMap (MvPolynomial (J × Fin (k+1) × Fin d) ℤ)
        (FractionRing (MvPolynomial (J × Fin (k+1) × Fin d) ℤ)))).rank := by
  dsimp only
  have hc := (checkGraphCertificate_sound rows hrows w (by decide) cert prefixLen h).2
  constructor
  · exact hc.1 ▸ rank_graphTangentMatrix_le_generic (expand w (cert.take prefixLen))
  · exact hc.2 ▸ rank_graphTangentMatrix_le_generic (expand w cert)

/-- The fraction-field rank of the generic integer graph-chart matrix. -/
noncomputable def genericGraphRank (I : Type*) [Fintype I] : ℕ :=
  ((genericGraphMatrix (k := k+1) (d := d) I).map
    (algebraMap (MvPolynomial (I × Fin (k+1) × Fin d) ℤ)
      (FractionRing (MvPolynomial (I × Fin (k+1) × Fin d) ℤ)))).rank

/-- For an accepted certificate the modular lower bounds match the generic
matrix dimensions at both critical orders. -/
theorem checkGraphCertificate_generic_exact [DecidableEq β]
    (rows : List (GraphRows (k+1) d)) (hrows : ∀ i, i ∈ rows)
    (w : (Fin (k+1) ⊕ Fin d) → β → Bool)
    (cert : List (GraphSeed (ZMod 3) β (k+1) d)) (prefixLen : ℕ)
    (h : checkGraphCertificate rows w cert prefixLen = true) :
    let M := (k+1+d).choose (k+1)
    let D := (k+1)*d+1
    genericGraphRank (k := k) (d := d) (ExpandedIndex (cert.take prefixLen)) = (M/D)*D ∧
    genericGraphRank (k := k) (d := d) (ExpandedIndex cert) = M := by
  dsimp only
  have hp := (checkGraphCertificate_sound rows hrows w (by decide) cert prefixLen h).1.1
  have hg := checkGraphCertificate_generic rows hrows w cert prefixLen h
  dsimp only at hg
  constructor
  · apply le_antisymm _ hg.1
    apply (Matrix.rank_le_card_width _).trans
    rw [Fintype.card_prod, card_expandedIndex, hp]
    simp [add_comm]
  · apply le_antisymm _ hg.2
    apply (Matrix.rank_le_card_height _).trans
    rw [Fintype.card_eq_nat_card, Set.powersetCard.card,
      Nat.card_eq_fintype_card (α := Fin (k+1) ⊕ Fin d)]
    simp

end

end RankCertificate
