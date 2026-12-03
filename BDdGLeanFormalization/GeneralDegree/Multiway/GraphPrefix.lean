module

public import BDdGLeanFormalization.GeneralDegree.Multiway.GraphPair
public import BDdGLeanFormalization.ExteriorIncidence
public import BDdGLeanFormalization.GeneralDegree.SmallBlocks.SeedRanks
import Mathlib.Tactic

/-! Exact graph extension of an old prefix, with arbitrary radial padding. -/

open Module exteriorPower

namespace BDD.GeneralDegree.Multiway

open ThreePlane

@[expose] public section

variable {K I : Type*} [Field K] [Fintype I]

/-- A graph layer contributes its entire nominal rank to any prefix in the
old square space. It works for any arrangement whose contraction is injective. -/
theorem graph_prefix_rank (u : I → I → Triple K)
    (hu : ∀ x, contractionSum u x = 0 → x = 0)
    (S : Submodule K (⋀[K]^2 (Space K I))) (hS : S ≤ oldPower) :
    finrank K ↥(S ⊔ basePower ⊔ ⨆ i, powerPiece (graphMap u i).range 2) =
      finrank K S + 3*(Fintype.card I+1) := by
  apply le_antisymm _ (finrank_graph_extension_le u hu S hS)
  have hS' := Submodule.finrank_sup_add_finrank_inf_eq S (basePower (K := K) (I := I))
  rw [finrank_basePower] at hS'
  have hG : finrank K ↥(⨆ i, powerPiece (graphMap u i).range 2) ≤ Fintype.card I * 3 := by
    classical
    have h (i : I) : finrank K (powerPiece (graphMap u i).range 2) = 3 := by
      rw [finrank_powerPiece,LinearMap.finrank_range_of_inj (graphMap_injective u i)]
      simp [Triple]
    let e := (Fintype.equivFin I).symm
    rw [← e.surjective.iSup_comp]
    exact SmallBlocks.finrank_fin_iSup_le _ (fun i => (h (e i)).le)
  have hAll := Submodule.finrank_sup_add_finrank_inf_eq (S ⊔ basePower) (⨆ i, powerPiece (graphMap u i).range 2)
  omega

/-- Decomposable radial lines add exactly the available remaining dimension.
Extra slots can be filled by an arbitrary plane of the required dimension. -/
theorem radial_padding {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {q : ℕ} (hq : q ≤ finrank K V) (P : Submodule K (⋀[K]^q V)) (ell : ℕ) :
    ∃ W : Fin ell → Submodule K V, (∀ i, finrank K (W i) = q) ∧
      finrank K ↥(P ⊔ ⨆ i, powerPiece (W i) q) =
        min (finrank K (⋀[K]^q V)) (finrank K P+ell) := by
  let cap := finrank K (⋀[K]^q V)
  let r := min ell (cap-finrank K P)
  have hp := Submodule.finrank_le P
  have hr : finrank K P+r ≤ cap := by dsimp [r, cap] at *; omega
  obtain ⟨U,hU,hRank⟩ := exists_radial_extension P hr
  have hle : r ≤ ell := min_le_left _ _
  let init : Fin r ↪ Fin ell := ⟨Fin.castLE hle,Fin.castLE_injective hle⟩
  let e : Fin q ↪ Fin (finrank K V) := ⟨Fin.castLE hq,Fin.castLE_injective hq⟩
  let F := Finset.univ.map e
  let W0 := coordinateSpan (Module.finBasis K V) (F : Set (Fin (finrank K V)))
  have hW0 : finrank K W0 = q := by simp [W0,F,finrank_coordinateSpan_finset]
  let W (i : Fin ell) : Submodule K V := if hi : i.val < r then U ⟨i.val,hi⟩ else W0
  have hw (i : Fin ell) : finrank K (W i) = q := by
    by_cases hi : i.val < r
    · rw [show W i = U ⟨i.val,hi⟩ from dite_eq_left hi]; exact hU _
    · rw [show W i = W0 from dite_eq_right hi]; exact hW0
  refine ⟨W,hw,?_⟩
  have he (i : Fin r) : W (init i) = U i := by
    change (if h : i.val < r then U ⟨i.val,h⟩ else W0) = U i
    exact dite_eq_left i.isLt
  have hl : (⨆ i, powerPiece (U i) q) ≤ ⨆ i, powerPiece (W i) q := by
    apply iSup_le
    intro i
    rw [← he i]
    exact le_iSup (fun j => powerPiece (W j) q) (init i)
  have hLow := Submodule.finrank_mono (sup_le_sup_left hl P)
  rw [hRank] at hLow
  apply le_antisymm _ (by dsimp [cap,r] at *; omega)
  have hHi := Submodule.finrank_le (P ⊔ ⨆ i, powerPiece (W i) q)
  apply le_min hHi
  have hFamily : finrank K ↥(⨆ i, powerPiece (W i) q) ≤ ell := by
    classical
    simpa only [mul_one] using SmallBlocks.finrank_fin_iSup_le (d := 1)
      (fun i => powerPiece (W i) q) (fun i => by simp [finrank_powerPiece,hw])
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq P (⨆ i, powerPiece (W i) q)
  omega

end
end BDD.GeneralDegree.Multiway
