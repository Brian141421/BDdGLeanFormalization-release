module

public import BDdGLeanFormalization.GeneralDegree.SquareReplay
public import BDdGLeanFormalization.GeneralDegree.OrdinaryChecks
public import BDdGLeanFormalization.GeneralDegree.OrdinaryReplay
public import BDdGLeanFormalization.PureConeHyperplane

/-! # Actual lower-bound semantics of ordinary mixed states -/

open Module exteriorPower Set

namespace BDD.GeneralDegree

@[expose] public section

def OrdinaryMixedRank (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    (q a b R : ℕ) : Prop :=
  ∃ T : Fin a → Submodule K V, ∃ C : Fin b → Submodule K V,
    (∀ i, finrank K (T i) = q) ∧ (∀ j, finrank K (C j) = q-1) ∧
    R ≤ finrank K ↥((⨆ i, PureCone.cone q (T i)) ⊔ ⨆ j, PureCone.cone q (C j))

def OrdinaryAchieves (K : Type*) [Field K] (s : MixedState) : Prop :=
  s.blocks = [] ∧ OrdinaryMixedRank K (ExteriorSquare.Coord K (s.degree+s.height))
    s.degree s.tangents s.cones
    (min (capacity s.degree s.height) (s.tangents*tangentSize s.degree s.height+s.cones*(s.height+1)))

variable {K H V : Type*} [Field K] [AddCommGroup H] [Module K H] [FiniteDimensional K H]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

omit [FiniteDimensional K H] in
theorem ordinaryMixedRank_succ_iff {k a b R : ℕ} :
    OrdinaryMixedRank K H (k+1) a b R ↔
      ∃ T : Fin a → Submodule K H, ∃ C : Fin b → Submodule K H,
      (∀ i, finrank K (T i) = k+1) ∧ (∀ i, finrank K (C i) = k) ∧
      R ≤ finrank K ↥((⨆ i, wedgePiece (T i) k) ⊔ ⨆ i, wedgePiece (C i) k) := by
  have hw (U : Submodule K H) : PureCone.cone (k+1) U = wedgePiece U k := degreeFiltration_succ U k
  unfold OrdinaryMixedRank
  have e (T : Fin a → Submodule K H) (C : Fin b → Submodule K H) :
      ((⨆ i, PureCone.cone (k+1) (T i)) ⊔ ⨆ j, PureCone.cone (k+1) (C j)) =
        ((⨆ i, wedgePiece (T i) k) ⊔ ⨆ j, wedgePiece (C j) k) :=
    congrArg₂ (· ⊔ ·) (iSup_congr fun i => hw (T i)) (iSup_congr fun j => hw (C j))
  constructor
  · rintro ⟨T,C,hT,hC,hR⟩
    exact ⟨T,C,hT,hC,(congrArg (fun U : Submodule K (⋀[K]^(k+1) H) => finrank K U) (e T C)) ▸ hR⟩
  · rintro ⟨T,C,hT,hC,hR⟩
    exact ⟨T,C,hT,hC,(congrArg (fun U : Submodule K (⋀[K]^(k+1) H) => finrank K U) (e T C)).symm ▸ hR⟩

omit [FiniteDimensional K H] [FiniteDimensional K V] in
theorem OrdinaryMixedRank.map {k a c R : ℕ}
    (e : H ≃ₗ[K] V) (h : OrdinaryMixedRank K H (k+1) a c R) :
    OrdinaryMixedRank K V (k+1) a c R := by
  rw [ordinaryMixedRank_succ_iff] at h ⊢
  obtain ⟨T,C,hT,hC,hr⟩ := h
  refine ⟨fun i => (T i).map e.toLinearMap, fun i => (C i).map e.toLinearMap,
    fun i => (e.finrank_map_eq _).trans (hT i), fun i => (e.finrank_map_eq _).trans (hC i),?_⟩
  let S := (⨆ i, wedgePiece (T i) k) ⊔ ⨆ i, wedgePiece (C i) k
  have he : S.map (exteriorPower.map (k+1) e.toLinearMap) =
      (⨆ i, wedgePiece ((T i).map e.toLinearMap) k) ⊔
        ⨆ i, wedgePiece ((C i).map e.toLinearMap) k := by
    simp only [S, Submodule.map_sup, Submodule.map_iSup, RankCertificate.map_wedgePiece_equiv]
  rw [← he, ← (Submodule.equivMapOfInjective _ (map_injective_field e.injective) _).finrank_eq]
  exact hr

theorem OrdinaryMixedFills.achieves {s : MixedState} (hb : s.blocks = [])
    (h : OrdinaryMixedFills K (ExteriorSquare.Coord K (s.degree+s.height))
      s.degree s.tangents s.cones) : OrdinaryAchieves K s := by
  obtain ⟨T,C,hT,hC,hfill⟩ := h
  refine ⟨hb,T,C,hT,hC,?_⟩
  change min _ _ ≤ finrank K ↥((⨆ i, degreeFiltration (T i) s.degree (s.degree-1)) ⊔
    ⨆ i, degreeFiltration (C i) s.degree (s.degree-1))
  rw [hfill, finrank_top, exteriorPower.finrank_eq, ExteriorSquare.finrank_coord]
  exact min_le_left ..

/-- Coordinate space transport uses the actual ambient dimension. -/
noncomputable def hyperplaneCoordEquiv (K : Type*) [Field K] (q h : ℕ) (hh : 1 ≤ h) :
    (ExteriorSquare.Coord K (q+h-1) × K) ≃ₗ[K] ExteriorSquare.Coord K (q+h) :=
  LinearEquiv.ofFinrankEq _ _ (by
    rw [finrank_prod, finrank_self, ExteriorSquare.finrank_coord, ExteriorSquare.finrank_coord]
    omega)

omit [FiniteDimensional K H] in
/-- Build the fixed-count mixed predicate from directly indexed families. -/
theorem ordinaryMixedRank_of_families {I J : Type*} [Fintype I] [Fintype J] {k a b R : ℕ}
    (T : I → Submodule K H) (C : J → Submodule K H)
    (hI : Fintype.card I = a) (hJ : Fintype.card J = b)
    (hT : ∀ i, finrank K (T i) = k+1) (hC : ∀ j, finrank K (C j) = k)
    (hr : R ≤ finrank K ↥((⨆ i, wedgePiece (T i) k) ⊔ ⨆ j, wedgePiece (C j) k)) :
    OrdinaryMixedRank K H (k+1) a b R := by
  rw [ordinaryMixedRank_succ_iff]
  let e := (finCongr hI.symm).trans (Fintype.equivFin I).symm
  let f := (finCongr hJ.symm).trans (Fintype.equivFin J).symm
  refine ⟨T ∘ e,C ∘ f,fun i => hT _,fun j => hC _,?_⟩
  change R ≤ finrank K ↥((⨆ i, wedgePiece (T (e i)) k) ⊔ ⨆ j, wedgePiece (C (f j)) k)
  rw [e.surjective.iSup_comp (fun i => wedgePiece (T i) k),
      f.surjective.iSup_comp (fun j => wedgePiece (C j) k)]
  exact hr

theorem ordinaryMixedRank_of_parent_frames {s : MixedState} {step : InternalStep} {k R : ℕ}
    (ha : step.insideTangents ≤ s.tangents) (hc : step.insideCones ≤ s.cones)
    (f : ∀ i : OrdinaryIndices s step, Fin ((ordinaryTag s step i).length k) → H)
    (hf : ∀ i, LinearIndependent K (f i))
    (hr : R ≤ finrank K ↥(⨆ i, (ordinaryTag s step i).parent k
      (ordinaryFrameSpan (K := K) k (ordinaryTag s step) f i))) :
    OrdinaryMixedRank K (H × K) (k+2) s.tangents s.cones R := by
  let U := ordinaryFrameSpan (K := K) k (ordinaryTag s step) f
  let P (i : OrdinaryIndices s step) := (ordinaryTag s step i).parentPlane (U i)
  let T : Fin step.insideTangents ⊕ Fin (s.tangents-step.insideTangents) → Submodule K (H×K)
    | .inl i => P (.inl i)
    | .inr i => P (.inr (.inl i))
  let C : Fin step.insideCones ⊕ Fin (s.cones-step.insideCones) → Submodule K (H×K)
    | .inl i => P (.inr (.inr (.inl i)))
    | .inr i => P (.inr (.inr (.inr i)))
  have hd (i : OrdinaryIndices s step) := (ordinaryTag s step i).finrank_parentPlane k
    ((finrank_span_eq_card (hf i)).trans (Fintype.card_fin _))
  apply ordinaryMixedRank_of_families (k := k+1) T C
  · simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  · simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  · rintro (i|i)
    · exact hd (.inl i)
    · exact hd (.inr (.inl i))
  · rintro (i|i)
    · exact hd (.inr (.inr (.inl i)))
    · exact hd (.inr (.inr (.inr i)))
  · have he : (⨆ i, wedgePiece (P i) (k+1)) =
        ((⨆ i, wedgePiece (T i) (k+1)) ⊔ ⨆ i, wedgePiece (C i) (k+1)) := by
      simp only [iSup_sum]
      exact (sup_assoc _ _ _).symm
    change R ≤ finrank K ↥(⨆ i, wedgePiece (P i) (k+1)) at hr
    exact (congrArg (fun A : Submodule K (⋀[K]^(k+2) (H×K)) => R ≤ finrank K A) he) ▸ hr

/-- Reindex the two families before making their frame spans. -/
theorem ordinaryLeftWitness {s : MixedState} {step : InternalStep} {k : ℕ}
    (h : OrdinaryMixedRank K H (k+2) step.insideTangents
      (s.tangents-step.insideTangents+step.insideCones)
      (min (capacity s.degree (s.height-1))
        (HyperplaneBudgets.leftBudget s.degree s.height s.tangents step.insideTangents step.insideCones))) :
    ∃ f : ∀ i : OrdinaryIndices s step, Fin ((ordinaryTag s step i).length k) → H,
      min (capacity s.degree (s.height-1))
        (HyperplaneBudgets.leftBudget s.degree s.height s.tangents step.insideTangents step.insideCones) ≤
        finrank K ↥(⨆ i, OrdinaryBlock.left k (ordinaryFrameSpan (K := K) k (ordinaryTag s step) f i)) := by
  rw [ordinaryMixedRank_succ_iff (k := k+1)] at h
  obtain ⟨T,C,hT,hC,hr⟩ := h
  let U : OrdinaryIndices s step → Submodule K H
    | .inl i => T i
    | .inr (.inl i) => C (i.castAdd step.insideCones)
    | .inr (.inr (.inl i)) => C (i.natAdd (s.tangents-step.insideTangents))
    | .inr (.inr (.inr _)) => ⊥
  have he (i : OrdinaryIndices s step) : ∃ f : Fin ((ordinaryTag s step i).length k) → H,
      Submodule.span K (range f) = U i := by
    rcases i with i | i | i | i
    · exact PureCone.HyperplaneStep.frame_of_plane (hT i)
    · exact PureCone.HyperplaneStep.frame_of_plane (hC _)
    · exact PureCone.HyperplaneStep.frame_of_plane (hC _)
    · exact ⟨0, Submodule.span_eq_bot.mpr (by rintro _ ⟨j,rfl⟩; rfl)⟩
  choose f hf using he
  refine ⟨f,hr.trans (Submodule.finrank_mono ?_)⟩
  have hh (i : OrdinaryIndices s step) : ordinaryFrameSpan (K := K) k (ordinaryTag s step) f i = U i := hf i
  simp only [hh, iSup_sum]
  rw [PureCone.iSup_partition (fun i => wedgePiece (C i) (k+1))]
  have h1 : (⨆ i, wedgePiece (T i) (k+1)) ≤
      ⨆ i : Fin step.insideTangents, OrdinaryBlock.left k (U (.inl i)) := le_rfl
  have h2 : (⨆ i : Fin (s.tangents-step.insideTangents), wedgePiece (C (i.castAdd step.insideCones)) (k+1)) ≤
      ⨆ i : Fin (s.tangents-step.insideTangents), OrdinaryBlock.left k (U (.inr (.inl i))) := le_rfl
  have h3 : (⨆ i : Fin step.insideCones, wedgePiece (C (i.natAdd (s.tangents-step.insideTangents))) (k+1)) ≤
      ⨆ i : Fin step.insideCones, OrdinaryBlock.left k (U (.inr (.inr (.inl i)))) := le_rfl
  exact sup_le_sup h1 (sup_le_sup h2 (h3.trans le_sup_left))

end
end BDD.GeneralDegree
