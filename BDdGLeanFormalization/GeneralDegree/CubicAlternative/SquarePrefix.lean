module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.GraphBlocks
public import BDdGLeanFormalization.ExteriorSquareInterpolation
import Mathlib.Tactic

/-! Exact independent square prefixes through two prescribed graph layers. -/

open Module exteriorPower ExteriorSquare

namespace BDD.GeneralDegree.CubicAlternative

open ThreePlane Multiway

@[expose] public section

variable {K I V : Type*} [Field K] [Fintype I]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem tripleDim : finrank K (Triple K) = 3 := by simp [Triple]

/-- Realize the ordinary base 3-plane and all graph columns as actual planes. -/
noncomputable def graphPlanes (u : I → I → Triple K) : List (Plane K (Space K I)) :=
  ⟨(LinearMap.inr K (I → K) (Triple K)).range,
      (LinearMap.finrank_range_of_inj LinearMap.inr_injective).trans tripleDim⟩ ::
  List.ofFn (fun i => ⟨(graphMap u ((Fintype.equivFin I).symm i)).range,
    (LinearMap.finrank_range_of_inj (graphMap_injective u _)).trans tripleDim⟩)

@[simp] theorem graphPlanes_length (u : I → I → Triple K) :
    (graphPlanes u).length = Fintype.card I+1 := by simp [graphPlanes]

set_option maxHeartbeats 1200000 in
theorem graphPlanes_span (u : I → I → Triple K) :
    spanPlanes (graphPlanes u) = basePower ⊔ ⨆ i, powerPiece (graphMap u i).range 2 := by
  rw [graphPlanes,spanPlanes,spanPlanes_ofFn, powerPiece_range]
  congr 1
  exact (Fintype.equivFin I).symm.surjective.iSup_comp (fun i : I => powerPiece (graphMap u i).range 2)

/-- The old injection selects the coordinate complement in the new graph
space via a single basis identification. -/
noncomputable def oldInjection (e : V ≃ₗ[K] (I → K)) : V →ₗ[K] Space K I :=
  (LinearMap.inl K _ _).comp e.toLinearMap

omit [Fintype I] [FiniteDimensional K V] in
theorem oldInjection_injective (e : V ≃ₗ[K] (I → K)) :
    Function.Injective (oldInjection e) := LinearMap.inl_injective.comp e.injective

omit [FiniteDimensional K V] in
/-- A graph layer extends an arbitrary old list by its entire fixed set of
planes. This applies to independent prefixes that leave unused dimensions. -/
theorem graph_append_rank (u : I → I → Triple K)
    (hu : ∀ x, contractionSum u x = 0 → x = 0)
    (e : V ≃ₗ[K] (I → K)) (l : List (Plane K V)) :
    finrank K (spanPlanes (l.map (mapPlane (oldInjection e) (oldInjection_injective e)) ++ graphPlanes u)) =
      finrank K (spanPlanes l) + 3*(Fintype.card I+1) := by
  let L := l.map (mapPlane (oldInjection e) (oldInjection_injective e))
  have hS : spanPlanes L ≤ oldPower := by
    rw [show L = l.map (mapPlane (oldInjection e) (oldInjection_injective e)) from rfl,
      spanPlanes_map,oldInjection,exteriorPower.map_comp,Submodule.map_comp,oldPower]
    rintro _ ⟨x,_,rfl⟩
    exact LinearMap.mem_range_self _ x
  change finrank K (spanPlanes (L ++ graphPlanes u)) = _
  rw [spanPlanes_append,graphPlanes_span,← sup_assoc,graph_prefix_rank u hu _ hS]
  rw [finrank_spanPlanes_map]

/-- The base prefix exists with the full nominal dimension of the maximum
number of independent ordinary squares. -/
theorem ordinary_prefix {m : ℕ} (hm : 5 ≤ m) (hd : finrank K V = m) :
    ∃ l : List (Plane K V), l.length = m.choose 2 / 3 ∧
      finrank K (spanPlanes l) = 3*l.length := by
  obtain ⟨l,hl,hr⟩ := (square_interpolation (K := K) (V := V) (by omega) (m.choose 2 / 3)).2
  refine ⟨l,hl,?_⟩
  simp only [hd] at hr
  rw [ite_eq_right (by omega),min_eq_left (by omega)] at hr
  exact hr.trans (congrArg (3*·) hl.symm)

/-- Two graph layers add precisely the necessary whole number of slots,
even when the initial square dimension has a nonzero remainder modulo three. -/
theorem twoLayer_capacity (m : ℕ) :
    (m+6).choose 2 / 3 = m.choose 2 / 3+(m+1)+(m+3+1) := by
  rw [show m+6=m+3+3 by omega,choose_add_three,choose_add_three]
  omega

omit [FiniteDimensional K V] in
theorem spanPlanes_perm {l r : List (Plane K V)} (h : l.Perm r) :
    spanPlanes l = spanPlanes r := by
  induction h with
  | nil => rfl
  | cons p _ ih => simp only [spanPlanes,ih]
  | swap a b l => simp only [spanPlanes,sup_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Keeping a designated sublist of a full nominal-rank list preserves
the full nominal rank of the retained planes. -/
theorem square_sublist_rank {l kept : List (Plane K V)}
    (h : kept.Sublist l) (hl : finrank K (spanPlanes l) = 3*l.length) :
    finrank K (spanPlanes kept) = 3*kept.length := by
  obtain ⟨rest, hp⟩ := h.exists_perm_append
  have he : finrank K (spanPlanes (kept ++ rest)) = 3*(kept ++ rest).length := by
    rw [← spanPlanes_perm hp,← hp.length_eq]
    exact hl
  have ht := rank_take_eq (kept ++ rest) he (r := kept.length) (by simp)
  rw [List.take_left] at ht
  exact ht


/-- Full independent list for two prescribed contraction arrays. Both
layers may consist of heterogeneous blocks. The statement displays the
old-plane embeddings and the actual graph planes of each layer. -/
theorem two_graph_layers {J : Type*} [Fintype J] {m : ℕ} (hm : 5 ≤ m)
    (hI : Fintype.card I = m) (hJ : Fintype.card J = m+3)
    (u : I → I → Triple K) (v : J → J → Triple K)
    (hu : ∀ x, contractionSum u x = 0 → x = 0)
    (hv : ∀ x, contractionSum v x = 0 → x = 0)
    (e : Space K I ≃ₗ[K] (J → K)) :
    ∃ l : List (Plane K (I → K)), l.length = m.choose 2 / 3 ∧
      let first := l.map (mapPlane (oldInjection (LinearEquiv.refl K (I → K)))
        (oldInjection_injective _)) ++ graphPlanes u
      let final := first.map (mapPlane (oldInjection e) (oldInjection_injective e)) ++ graphPlanes v
      final.length = (m+6).choose 2 / 3 ∧ finrank K (spanPlanes final) = 3*final.length := by
  have hd : finrank K (I → K) = m := by rw [Module.finrank_pi,hI]
  obtain ⟨l,hl,hr⟩ := ordinary_prefix (K := K) (V := I → K) hm hd
  refine ⟨l,hl,?_⟩
  dsimp only
  simp only [List.length_append,List.length_map,graphPlanes_length,hI,hJ,hl,twoLayer_capacity]
  rw [graph_append_rank v hv,graph_append_rank u hu,hr,hl,hI,hJ]
  constructor
  · trivial
  · omega

/-- A retained sublist of square planes can be extended by any number of
radial slots up to the ambient capacity. -/
theorem square_sublist_radials {l kept : List (Plane K V)} (hV : 2 ≤ finrank K V)
    (h : kept.Sublist l) (hl : finrank K (spanPlanes l) = 3*l.length) (r : ℕ) :
    ∃ W : Fin r → Submodule K V, (∀ i, finrank K (W i) = 2) ∧
      finrank K ↥(spanPlanes kept ⊔ ⨆ i, powerPiece (W i) 2) =
        min ((finrank K V).choose 2) (3*kept.length+r) := by
  simpa only [square_sublist_rank h hl, exteriorPower.finrank_eq] using
    radial_padding hV (spanPlanes kept) r

end
end BDD.GeneralDegree.CubicAlternative
