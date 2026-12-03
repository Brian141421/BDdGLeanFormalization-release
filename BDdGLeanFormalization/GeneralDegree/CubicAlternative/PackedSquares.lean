module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.IndexedLayers
import Mathlib.Tactic

/-! Independent marked squares from two actual packed layers. -/

open Module exteriorPower ExteriorSquare

namespace BDD.GeneralDegree.CubicAlternative

open ThreePlane ExteriorOrbit Multiway

@[expose] public section

universe u
variable {K : Type u} [Field K] [Infinite K]
    {G J : Type} [Fintype G] [DecidableEq G] [Fintype J] [DecidableEq J]

abbrev PlaneCount (f : G → SquareKind) := Σ i, Fin (f i).count

/-- Construct the independent exterior-square prefix for two arbitrary
layer allocations. The capacity uses constituent counts. The bounds on
the layer sizes use the different packing costs. -/
theorem packed_square_prefix (f : G → SquareKind) (g : J → SquareKind)
    {z₀ z₁ m b : ℕ} (hm : 5 ≤ m) (hz₀ : 2 ≤ z₀) (hz₁ : 2 ≤ z₁)
    (hd₀ : (∑ i, (f i).cost)+z₀ = m) (hd₁ : (∑ i, (g i).cost)+z₁ = m+3)
    (hb : 3*(b+Fintype.card (PlaneCount f)+Fintype.card (PlaneCount g)) ≤ (m+6).choose 2)
    (e₀ : ∀ i, (f i).seed K →ₗ[K] Space K (PackedIndex g z₁))
    (e₁ : ∀ i, (g i).seed K →ₗ[K] Space K (PackedIndex g z₁))
    (he₀ : ∀ i, Function.Injective (e₀ i)) (he₁ : ∀ i, Function.Injective (e₁ i)) :
    ∃ T : Fin b → Plane K (Space K (PackedIndex g z₁)),
      ∃ σ : (G⊕J) → Space K (PackedIndex g z₁) ≃ₗ[K] Space K (PackedIndex g z₁),
        3*(b+Fintype.card (PlaneCount f)+Fintype.card (PlaneCount g)) ≤
          finrank K ↥((⨆ i, powerPiece (T i).val 2) ⊔
            orbitSum (Sum.elim
              (fun i => ⨆ j, powerPiece ((((f i).graph K).planes j).map (e₀ i)) 2)
              (fun i => ⨆ j, powerPiece ((((g i).graph K).planes j).map (e₁ i)) 2)) σ) := by
  classical
  let I₀ := PackedIndex f z₀
  let I₁ := PackedIndex g z₁
  have hc₀ : Fintype.card I₀ = m := (packedIndex_card f z₀).trans hd₀
  have hc₁ : Fintype.card I₁ = m+3 := (packedIndex_card g z₁).trans hd₁
  obtain ⟨U,hU⟩ := hasBlocks_fin (K := K) z₀ hz₀
  obtain ⟨W,hW⟩ := hasBlocks_fin (K := K) z₁ hz₁
  let e : Space K I₀ ≃ₗ[K] (I₁ → K) := LinearEquiv.ofFinrankEq _ _ (by
    change finrank K ((I₀ → K) × Triple K) = finrank K (I₁ → K)
    simp only [Module.finrank_prod,Module.finrank_pi,Fintype.card_fin,hc₀,hc₁])
  obtain ⟨l,hl,hr⟩ := ordinary_prefix (K := K) (V := I₀ → K) hm (by rw [Module.finrank_pi,hc₀])
  let A := Fin l.length
  let S := (A ⊕ Option I₀) ⊕ Option I₁
  let T₀ : A → Plane K (I₀ → K) := l.get
  let T₁ := indexedLayer (packedArray f U) (LinearEquiv.refl K _) T₀
  let T₂ : S → Plane K (Space K I₁) := indexedLayer (packedArray g W) e T₁
  have htotal : finrank K ↥(⨆ i, powerPiece (T₂ i).val 2) = 3*Fintype.card S := by
    change finrank K ↥(⨆ i, powerPiece (indexedLayer (packedArray g W) e T₁ i).val 2) = _
    rw [indexedLayer_rank _ (packedArray_kernel g W hW)]
    change finrank K ↥(⨆ i, powerPiece (indexedLayer (packedArray f U) (LinearEquiv.refl K _) T₀ i).val 2) +
      3*(Fintype.card I₁+1) = _
    rw [indexedLayer_rank _ (packedArray_kernel f U hU)]
    change finrank K ↥(⨆ i : Fin l.length, powerPiece (l.get i).val 2)+_+_ = _
    rw [← spanPlanes_eq_iSup,hr]
    simp only [S,A,Fintype.card_sum,Fintype.card_option,Fintype.card_fin,hc₀,hc₁]
    rw [← hc₀]
    simp only [I₀,PackedIndex,Fintype.card_sum,Fintype.card_fin]
    ring
  let mark₀ : PlaneCount f ↪ S :=
    ⟨fun i => .inl (.inr (some (component f z₀ i.1 (((f i.1).graph K).column i.2)))), by
      rintro ⟨i,a⟩ ⟨j,b⟩ h
      obtain he := Sum.inl.inj (Option.some.inj (Sum.inr.inj (Sum.inl.inj h)))
      rcases Sigma.mk.inj_iff.mp he with ⟨rfl,h'⟩
      exact congrArg (Sigma.mk i) (((f i).graph K).column.injective (eq_of_heq h'))⟩
  let mark₁ : PlaneCount g ↪ S :=
    ⟨fun i => .inr (some (component g z₁ i.1 (((g i.1).graph K).column i.2))), by
      rintro ⟨i,a⟩ ⟨j,b⟩ h
      obtain he := Sum.inl.inj (Option.some.inj (Sum.inr.inj h))
      rcases Sigma.mk.inj_iff.mp he with ⟨rfl,h'⟩
      exact congrArg (Sigma.mk i) (((g i).graph K).column.injective (eq_of_heq h'))⟩
  let mark : PlaneCount f ⊕ PlaneCount g ↪ S := ⟨Sum.elim mark₀ mark₁, by
    intro i j h
    rcases i with i|i <;> rcases j with j|j
    · exact congrArg Sum.inl (mark₀.injective h)
    · cases h
    · cases h
    · exact congrArg Sum.inr (mark₁.injective h)⟩
  have hSize : Fintype.card S = (m+6).choose 2 / 3 := by
    simp only [S,A,Fintype.card_sum,Fintype.card_option,Fintype.card_fin,hc₀,hc₁,hl]
    exact (twoLayer_capacity m).symm
  have hb' : b+Fintype.card (PlaneCount f ⊕ PlaneCount g) ≤ Fintype.card S := by
    rw [Fintype.card_sum,hSize]
    omega
  obtain ⟨ord,_,hord⟩ := square_select T₂ mark b hb' htotal
  let E (i : G⊕J) : Type u := (i.elim f g).seed K
  let M (i : G⊕J) := Fin (i.elim f g).count
  let D (i : G⊕J) (j : M i) := ((i.elim f g).graph K).planes j
  let src (i : G⊕J) : E i →ₗ[K] Space K I₁ := match i with
    | .inl i => e₀ i
    | .inr i => e₁ i
  let F (i : G⊕J) : E i →ₗ[K] Space K I₁ := match i with
    | .inl i => (oldInjection e).comp (packedRealization f z₀ i)
    | .inr i => packedRealization g z₁ i
  have hleft (i : PlaneCount f) : (T₂ (mark₀ i)).val = (((f i.1).graph K).planes i.2).map (F (.inl i.1)) := by
    change (((graphMap (packedArray f U) (component f z₀ i.1 (((f i.1).graph K).column i.2))).range).map
      (oldInjection e)) = _
    rw [← packedRealization_planes f U,← Submodule.map_comp]
    rfl
  have hright (i : PlaneCount g) : (T₂ (mark₁ i)).val = (((g i.1).graph K).planes i.2).map (F (.inr i.1)) :=
    (packedRealization_planes g W _ _).symm
  have hrank : 3*(b+Fintype.card (PlaneCount f)+Fintype.card (PlaneCount g)) ≤
    finrank K ↥((⨆ i, powerPiece (T₂ (ord i)).val 2) ⊔
      ⨆ i : G⊕J, ⨆ j : M i, powerPiece ((D i j).map (F i)) 2) := by
    rw [iSup_sum] at hord
    change finrank K ↥((⨆ i, powerPiece (T₂ (ord i)).val 2) ⊔
      ((⨆ i, powerPiece (T₂ (mark₀ i)).val 2) ⊔ ⨆ i, powerPiece (T₂ (mark₁ i)).val 2)) =
        3*(b+Fintype.card (PlaneCount f ⊕ PlaneCount g)) at hord
    rw [iSup_congr (fun i => congrArg (fun A => powerPiece A 2) (hleft i)),
      iSup_congr (fun i => congrArg (fun A => powerPiece A 2) (hright i)),
      iSup_sigma,iSup_sigma,Fintype.card_sum] at hord
    rw [iSup_sum]
    change _ ≤ finrank K ↥((⨆ i, powerPiece (T₂ (ord i)).val 2) ⊔
      ((⨆ i : G, ⨆ j, powerPiece ((((f i).graph K).planes j).map (F (.inl i))) 2) ⊔
        (⨆ i : J, ⨆ j, powerPiece ((((g i).graph K).planes j).map (F (.inr i))) 2)))
    rw [hord]
    omega
  obtain ⟨T,σ,hσ⟩ := square_orbits_of_realizations E M D src F
    (fun i => Sum.rec he₀ he₁ i) (fun i => T₂ (ord i)) hrank
  have hQ : (fun i => ⨆ j, powerPiece ((D i j).map (src i)) 2) =
      Sum.elim (fun i => ⨆ j, powerPiece ((((f i).graph K).planes j).map (e₀ i)) 2)
        (fun i => ⨆ j, powerPiece ((((g i).graph K).planes j).map (e₁ i)) 2) := by
    funext i
    cases i <;> rfl
  exact ⟨T,σ,hQ ▸ hσ⟩

/-- An independent packed square prefix admits any number of ordinary
decomposable radial lines. The lower bound saturates at capacity. -/
theorem packed_square_prefix_radials (f : G → SquareKind) (g : J → SquareKind)
    {z₀ z₁ m b : ℕ} (hm : 5 ≤ m) (hz₀ : 2 ≤ z₀) (hz₁ : 2 ≤ z₁)
    (hd₀ : (∑ i, (f i).cost)+z₀ = m) (hd₁ : (∑ i, (g i).cost)+z₁ = m+3)
    (hb : 3*(b+Fintype.card (PlaneCount f)+Fintype.card (PlaneCount g)) ≤ (m+6).choose 2)
    (e₀ : ∀ i, (f i).seed K →ₗ[K] Space K (PackedIndex g z₁))
    (e₁ : ∀ i, (g i).seed K →ₗ[K] Space K (PackedIndex g z₁))
    (he₀ : ∀ i, Function.Injective (e₀ i)) (he₁ : ∀ i, Function.Injective (e₁ i)) (ell : ℕ) :
    ∃ T : Fin b → Plane K (Space K (PackedIndex g z₁)),
      ∃ σ : (G⊕J) → Space K (PackedIndex g z₁) ≃ₗ[K] Space K (PackedIndex g z₁),
      ∃ W : Fin ell → Submodule K (Space K (PackedIndex g z₁)),
        (∀ i, finrank K (W i) = 2) ∧
          min ((m+6).choose 2) (3*(b+Fintype.card (PlaneCount f)+Fintype.card (PlaneCount g))+ell) ≤
            finrank K ↥(((⨆ i, powerPiece (T i).val 2) ⊔
              orbitSum (Sum.elim
                (fun i => ⨆ j, powerPiece ((((f i).graph K).planes j).map (e₀ i)) 2)
                (fun i => ⨆ j, powerPiece ((((g i).graph K).planes j).map (e₁ i)) 2)) σ) ⊔
                ⨆ i, powerPiece (W i) 2) := by
  obtain ⟨T,σ,hσ⟩ := packed_square_prefix f g hm hz₀ hz₁ hd₀ hd₁ hb e₀ e₁ he₀ he₁
  let V := Space K (PackedIndex g z₁)
  have hd : finrank K V = m+6 := by
    change finrank K (((PackedIndex g z₁) → K) × Triple K) = m+6
    rw [Module.finrank_prod,Module.finrank_pi,tripleDim,packedIndex_card,hd₁]
  let P := (⨆ i, powerPiece (T i).val 2) ⊔ orbitSum (Sum.elim
      (fun i => ⨆ j, powerPiece ((((f i).graph K).planes j).map (e₀ i)) 2)
      (fun i => ⨆ j, powerPiece ((((g i).graph K).planes j).map (e₁ i)) 2)) σ
  have hV : 2 ≤ finrank K V := by rw [hd]; omega
  obtain ⟨W,hW,hR⟩ := radial_padding hV P ell
  refine ⟨T,σ,W,hW,?_⟩
  change _ ≤ finrank K ↥(P ⊔ ⨆ i, powerPiece (W i) 2)
  rw [hR,exteriorPower.finrank_eq,hd]
  exact min_le_min le_rfl (Nat.add_le_add_right hσ _)

end
end BDD.GeneralDegree.CubicAlternative
