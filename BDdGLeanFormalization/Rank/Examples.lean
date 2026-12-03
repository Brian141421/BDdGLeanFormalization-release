module

public import BDdGLeanFormalization.Rank.GraphCertificate

/-! # Kernel-checked pilots over `ZMod 3` -/

open Module

namespace RankCertificate.Examples

@[expose] public section

def rows₃ : List (Fin 3) := [0, 1, 2]

private theorem mem_rows₃ (i : Fin 3) : i ∈ rows₃ := by
  revert i
  decide

def pilotWeights (i : Fin 3) (_ : Unit) : Bool := i == 1

def pilot : List (Stage (ZMod 3) (Fin 3) Unit) :=
  [⟨{()}, [![2, 1, 0], ![1, 2, 0], ![0, 0, 0]]⟩, ⟨∅, [![1, 0, 1]]⟩]

/-- The two-level schedule has a rank-two prefix and a rank-three final span. -/
theorem pilot_checked : checkStages rows₃ pilotWeights pilot 1 2 3 2 3 = true := by
  decide +kernel

theorem pilot_ranks :
    finrank (ZMod 3) (accumulated pilotWeights (pilot.take 1) ⊥) = 2 ∧
    finrank (ZMod 3) (accumulated pilotWeights pilot ⊥) = 3 :=
  (checkStages_sound rows₃ mem_rows₃ pilotWeights (by decide) pilot 1 2 3 2 3 pilot_checked).2

theorem pilot_overstatement_rejected : checkStages rows₃ pilotWeights pilot 1 2 3 3 3 = false := by
  decide +kernel

abbrev Ambient := Fin 2 ⊕ Fin 1

def ambientIndex : Ambient ≃ Fin 3 := finSumFinEquiv

instance ambientOrder : LinearOrder Ambient :=
  LinearOrder.lift' ambientIndex ambientIndex.injective

abbrev ExteriorRow := Set.powersetCard Ambient 2

def graphRows : List ExteriorRow :=
  [⟨{Sum.inl 0, Sum.inl 1}, by change (Finset.card ({Sum.inl 0, Sum.inl 1} : Finset Ambient)) = 2; decide⟩,
    ⟨{Sum.inl 0, Sum.inr 0}, by change (Finset.card ({Sum.inl 0, Sum.inr 0} : Finset Ambient)) = 2; decide⟩,
    ⟨{Sum.inl 1, Sum.inr 0}, by change (Finset.card ({Sum.inl 1, Sum.inr 0} : Finset Ambient)) = 2; decide⟩]

private def graphIndices : List (Unit × (Unit ⊕ (Fin 2 × Fin 1))) :=
  [((), Sum.inl ()), ((), Sum.inr (0, 0)), ((), Sum.inr (1, 0))]

def chart {R : Type*} [CommRing R] (_ : Unit) : Matrix (Fin 2) (Fin 1) R := 0

private theorem card_graphRows : Fintype.card ExteriorRow = 3 := by
  have h : Nat.card Ambient = 3 :=
    (Nat.card_eq_fintype_card (α := Ambient)).trans (by simp [Ambient, Fintype.card_sum])
  rw [Fintype.card_eq_nat_card, Set.powersetCard.card, h]
  rfl

private theorem mem_graphRows (i : ExteriorRow) : i ∈ graphRows := by
  have h : graphRows.toFinset = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup (by decide), card_graphRows]
    rfl
  exact List.mem_toFinset.mp (h.symm ▸ Finset.mem_univ i)

private theorem mem_graphIndices (j : Unit × (Unit ⊕ (Fin 2 × Fin 1))) :
    j ∈ graphIndices := by
  revert j
  decide

private def chartFast :
    Matrix ExteriorRow (Unit × (Unit ⊕ (Fin 2 × Fin 1))) (ZMod 3) :=
  Matrix.of fun s u =>
    let t := Set.powersetCard.ofFinEmbEquiv.symm s
    let G := graphGenerator (chart (R := ZMod 3) ()) u.2
    G 0 (t 0) * G 1 (t 1) - G 0 (t 1) * G 1 (t 0)

private theorem chartFast_eq : graphTangentMatrix (chart (R := ZMod 3)) = chartFast := by
  ext s u
  exact Matrix.det_fin_two _

private def chartLiteral : Matrix ExteriorRow (Unit × (Unit ⊕ (Fin 2 × Fin 1))) (ZMod 3) :=
  Matrix.of fun s u =>
    if u.2 = Sum.inl () then (if s = graphRows[0] then 1 else 0)
    else if u.2 = Sum.inr (0, 0) then (if s = graphRows[2] then 2 else 0)
    else if s = graphRows[1] then 1 else 0

private theorem sortedPair {a b : Ambient} (h : ambientIndex a < ambientIndex b)
    (hc : ({a, b} : Finset Ambient).card = 2) :
    (fun i => Set.powersetCard.ofFinEmbEquiv.symm
      (⟨{a, b}, hc⟩ : ExteriorRow) i) = (![a, b] : Fin 2 → Ambient) := by
  have hm : ∀ i : Fin 2, (![a, b] : Fin 2 → Ambient) i ∈ ({a, b} : Finset Ambient) := by
    simp [Fin.forall_fin_two]
  have hs : @StrictMono (Fin 2) Ambient _ ambientOrder.toPreorder
      (![a, b] : Fin 2 → Ambient) := by
    intro i j hij
    have hi : i = 0 := Fin.ext (by omega)
    have hj : j = 1 := Fin.ext (by omega)
    subst i
    subst j
    exact h
  exact (Finset.orderEmbOfFin_unique hc hm hs).symm

private theorem chartFast_eq_literal : chartFast = chartLiteral := by
  ext i j
  have hi := mem_graphRows i
  change i ∈ [graphRows[0], graphRows[1], graphRows[2]] at hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  have hj := mem_graphIndices j
  simp only [graphIndices, List.mem_cons, List.not_mem_nil, or_false] at hj
  have h₁ (p : Fin 2) :
      Set.powersetCard.ofFinEmbEquiv.symm graphRows[0] p =
        (![Sum.inl 0, Sum.inl 1] : Fin 2 → Ambient) p :=
    congrFun (sortedPair (by decide) (graphRows[0]).property) p
  have h₂ (p : Fin 2) :
      Set.powersetCard.ofFinEmbEquiv.symm graphRows[1] p =
        (![Sum.inl 0, Sum.inr 0] : Fin 2 → Ambient) p :=
    congrFun (sortedPair (by decide) (graphRows[1]).property) p
  have h₃ (p : Fin 2) :
      Set.powersetCard.ofFinEmbEquiv.symm graphRows[2] p =
        (![Sum.inl 1, Sum.inr 0] : Fin 2 → Ambient) p :=
    congrFun (sortedPair (by decide) (graphRows[2]).property) p
  rcases hi with rfl | rfl | rfl
  · rcases hj with rfl | rfl | rfl <;> simp only [chartFast, Matrix.of_apply, h₁] <;> decide +kernel
  · rcases hj with rfl | rfl | rfl <;> simp only [chartFast, Matrix.of_apply, h₂] <;> decide +kernel
  · rcases hj with rfl | rfl | rfl <;> simp only [chartFast, Matrix.of_apply, h₃] <;> decide +kernel

set_option maxHeartbeats 1500000 in
/-- Kernel-certified rank of a concrete graph tangent in degree two over F₃. -/
theorem small_graph_modular_rank : (graphTangentMatrix (chart (R := ZMod 3))).rank = 3 := by
  rw [chartFast_eq, chartFast_eq_literal, ← eliminate_matrix_rank _ graphRows graphIndices mem_graphRows mem_graphIndices]
  decide +kernel

/-- The same graph witness gives the maximal rank over the rationals. -/
theorem small_graph_rational_rank : (graphTangentMatrix (chart (R := ℚ))).rank = 3 := by
  have h := rank_zmod_le_charZero (L := ℚ) (graphTangentMatrix (chart (R := ℤ))) 3
  rw [graphTangentMatrix_map, graphTangentMatrix_map] at h
  have hfun₃ : (fun i => (chart (R := ℤ) i).map (Int.castRingHom (ZMod 3))) = chart := by
    funext i
    ext x y
    simp [chart]
  have hfunQ : (fun i => (chart (R := ℤ) i).map (Int.castRingHom ℚ)) = chart := by
    funext i
    ext x y
    simp [chart]
  rw [hfun₃, hfunQ, small_graph_modular_rank] at h
  apply le_antisymm _ h
  exact (Matrix.rank_le_card_height _).trans card_graphRows.le


instance ambientOrderSucc : LinearOrder (Fin (1+1) ⊕ Fin 1) := ambientOrder

/-- A graph witness of one plane, at the coincident critical orders for Gr(2,3). -/
def graphPilot : List (GraphSeed (ZMod 3) (Fin 0) 2 1) :=
  [⟨∅, chart ()⟩]

def graphPilotWeights : Ambient → Fin 0 → Bool := fun _ => Fin.elim0

theorem graphPilot_checked : checkGraphCertificate graphRows graphPilotWeights graphPilot 1 = true := by
  unfold checkGraphCertificate
  have h : graphPilot.map GraphSeed.toStage =
      [⟨∅, (chartIndices 2 1).map chartLiteral.col⟩] := by
    change ([⟨∅, (chartIndices 2 1).map (graphTangentMatrix (chart (R := ZMod 3))).col⟩] :
      List (Stage (ZMod 3) ExteriorRow (Fin 0))) = _
    rw [chartFast_eq, chartFast_eq_literal]
  rw [h]
  decide +kernel

/-- The accepted finite-field graph certificate proves the generic rank at the critical order. -/
theorem graphPilot_generic_rank :
    genericGraphRank (k := 1) (d := 1) (ExpandedIndex graphPilot) = 3 :=
  (checkGraphCertificate_generic_exact graphRows mem_graphRows graphPilotWeights
    graphPilot 1 graphPilot_checked).2

end

end RankCertificate.Examples
