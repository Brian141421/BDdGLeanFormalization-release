module

public import BDdGLeanFormalization.ExteriorFiltration
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Coordinate incidences and extending a span by a radial line -/

open Module Set Set.powersetCard

namespace exteriorPower

@[expose] public section

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem finrank_coordinateSpan_finset (b : Basis ι K V) (s : Finset ι) :
    finrank K (coordinateSpan b (s : Set ι)) = s.card := by
  rw [finrank_coordinateSpan, ← Nat.card_eq_fintype_card]
  change Nat.card ↥s = _
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]

theorem coordinateSpan_inf (b : Basis ι K V) (S T : Set ι) :
    coordinateSpan b S ⊓ coordinateSpan b T = coordinateSpan b (S ∩ T) := by
  ext x
  simp only [coordinateSpan, Submodule.mem_inf, Basis.mem_span_image]
  exact Set.subset_inter_iff.symm

theorem coordinateSpan_iSup {J : Type*} (b : Basis ι K V) (s : J → Set ι) :
    (⨆ j, coordinateSpan b (s j)) = coordinateSpan b (⋃ j, s j) := by
  simp only [coordinateSpan, Set.image_iUnion, Submodule.span_iUnion]

theorem powerPiece_coordinateSpan [LinearOrder ι] (b : Basis ι K V) (J : Set ι) (q : ℕ) :
    powerPiece (coordinateSpan b J) q =
      coordinateSpan (b.exteriorPower q) {s | (↑(s : Finset ι) : Set ι) ⊆ J} := by
  apply Submodule.map_injective_of_injective (f := (⋀[K]^q V).subtype) Subtype.val_injective
  rw [powerPiece, map_gradedPart (embeddedPower_le_degree _ _), embeddedPower_coordinateSpan,
    coordinateSpan, coordinateSpan, Submodule.map_span, Set.image_image]
  congr 1
  ext z
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨⟨s, hs.1⟩, hs.2, (ExteriorAlgebra.basis_eq_coe_basis b ⟨s, hs.1⟩).symm⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, ⟨s.property, hs⟩, ExteriorAlgebra.basis_eq_coe_basis b s⟩

/-- The exterior power of a coordinate plane in its top degree is its basis line. -/
theorem powerPiece_coordinate_top [LinearOrder ι] (b : Basis ι K V) {q : ℕ}
    (s : powersetCard ι q) :
    powerPiece (coordinateSpan b (↑(s : Finset ι) : Set ι)) q =
      K ∙ b.exteriorPower q s := by
  rw [powerPiece_coordinateSpan]
  have he : {t : powersetCard ι q | (↑(t : Finset ι) : Set ι) ⊆ ↑(s : Finset ι)} = {s} := by
    ext t
    exact (powersetCard.eq_iff_subset).symm
  rw [he, coordinateSpan, Set.image_singleton]

/-- The sum of powers of coordinate planes consists of precisely the supports
contained in at least one plane's index set. -/
theorem iSup_powerPiece_coordinateSpan [LinearOrder ι] {J : Type*} (b : Basis ι K V)
    (s : J → Set ι) (q : ℕ) :
    (⨆ j, powerPiece (coordinateSpan b (s j)) q) =
      coordinateSpan (b.exteriorPower q)
        {t | ∃ j, (↑(t : Finset ι) : Set ι) ⊆ s j} := by
  simp_rw [powerPiece_coordinateSpan, coordinateSpan_iSup]
  congr 1
  ext t
  simp

/-- A proper span in an exterior degree can be enlarged by an exterior
power of a coordinate plane of that degree. -/
theorem exists_radial_finrank_sup [FiniteDimensional K V]
    {q : ℕ} {S : Submodule K (⋀[K]^q V)} (hS : S ≠ ⊤) :
    ∃ U : Submodule K V, finrank K U = q ∧
      finrank K ↥(S ⊔ powerPiece U q) = finrank K S + 1 := by
  classical
  let b := finBasis K V
  have h : ∃ s : powersetCard (Fin (finrank K V)) q, b.exteriorPower q s ∉ S := by
    by_contra! h
    exact hS (eq_top_iff.mpr (by
      rw [← (b.exteriorPower q).span_eq]
      exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact h i)))
  obtain ⟨s, hs⟩ := h
  refine ⟨coordinateSpan b (↑(s : Finset (Fin (finrank K V))) : Set (Fin (finrank K V))), ?_, ?_⟩
  · rw [finrank_coordinateSpan_finset, s.property]
  · rw [powerPiece_coordinate_top, Submodule.finrank_sup_span_singleton hs]

/-- A prescribed number of radial lines extends any span by their full
dimension, provided the resulting dimension fits in the exterior power. -/
theorem exists_radial_extension [FiniteDimensional K V] {q r : ℕ}
    (S : Submodule K (⋀[K]^q V))
    (h : finrank K S + r ≤ finrank K (⋀[K]^q V)) :
    ∃ W : Fin r → Submodule K V, (∀ i, finrank K (W i) = q) ∧
      finrank K ↥(S ⊔ ⨆ i, powerPiece (W i) q) = finrank K S+r := by
  induction r with
  | zero =>
    refine ⟨Fin.elim0, fun i => i.elim0, ?_⟩
    rw [iSup_of_empty, sup_bot_eq, add_zero]
  | succ r ih =>
    obtain ⟨W, hW, hr⟩ := ih (by omega)
    let P := S ⊔ ⨆ i, powerPiece (W i) q
    have hP : P ≠ ⊤ := by
      intro he
      change finrank K P = finrank K S+r at hr
      rw [he, finrank_top] at hr
      omega
    obtain ⟨U, hU, hu⟩ := exists_radial_finrank_sup hP
    let Z : Fin (r+1) → Submodule K V := Fin.lastCases U W
    refine ⟨Z, ?_, ?_⟩
    · intro i
      refine Fin.lastCases (motive := fun j => finrank K ↥(Z j) = q) ?_ (fun j => ?_) i
      · rw [show Z (Fin.last r) = U from Fin.lastCases_last]
        exact hU
      · rw [show Z j.castSucc = W j from Fin.lastCases_castSucc j]
        exact hW j
    have he : (⨆ i, powerPiece (Z i) q) = (⨆ i, powerPiece (W i) q) ⊔ powerPiece U q := by
      apply le_antisymm
      · apply iSup_le
        intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [Z]
        · simpa [Z] using (le_iSup (fun j => powerPiece (W j) q) j).trans
            (le_sup_left : (⨆ j, powerPiece (W j) q) ≤ _)
      · apply sup_le
        · exact iSup_le fun j => by simpa [Z] using le_iSup (fun i => powerPiece (Z i) q) j.castSucc
        · simpa [Z] using le_iSup (fun i => powerPiece (Z i) q) (Fin.last r)
    rw [he, ← sup_assoc]
    change finrank K ↥(P ⊔ powerPiece U q) = _
    rw [hu, show finrank K P = _ from hr, add_assoc]

end

end exteriorPower
