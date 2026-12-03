module

public import BDdGLeanFormalization.ExteriorSquareInterpolation
public import BDdGLeanFormalization.TangentCoordinates
public import BDdGLeanFormalization.Trivector.SupportQuotient
import Mathlib.Tactic

/-! # The ordinary height-two endpoint with a tangent -/

open Module exteriorPower ExteriorSquare

namespace BDD.GeneralDegree

@[expose] public section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Quotienting the exterior square by the tangent at a two-plane is
exactly exterior square of the ambient quotient. -/
theorem square_quotient_kernel (U : Submodule K V) (hU : finrank K U = 2) :
    (exteriorPower.map 2 U.mkQ).ker = wedgePiece U 1 := by
  classical
  let f : Fin 2 → V := U.subtype ∘ finBasisOfFinrankEq K U hU
  have hf : Submodule.span K (Set.range f) = U := by
    rw [show f = U.subtype ∘ finBasisOfFinrankEq K U hU from rfl,
      Set.range_comp, ← Submodule.map_span, Basis.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hle : wedgePiece U 1 ≤ (exteriorPower.map 2 U.mkQ).ker := by
    rw [← hf, wedgePiece_eq_span_replacements, Submodule.span_le]
    rintro _ ⟨⟨i,x⟩,rfl⟩
    change (exteriorPower.map 2 (Submodule.span K (Set.range f)).mkQ)
      (ιMulti K 2 (Function.update f i x)) = 0
    rw [map_apply_ιMulti]
    let j : Fin 2 := i+1
    have hji : j ≠ i := by fin_cases i <;> decide
    apply (ιMulti K 2).map_coord_zero j
    rw [Function.comp_apply, Function.update_of_ne hji]
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span (Set.mem_range_self _)
  symm
  apply Submodule.eq_of_le_of_finrank_eq hle
  have hz := U.finrank_quotient_add_finrank
  rw [hU] at hz
  have hr := (exteriorPower.map 2 U.mkQ).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 (exteriorPower.map_surjective U.mkQ_surjective), finrank_top,
    exteriorPower.finrank_eq, exteriorPower.finrank_eq, ← hz] at hr
  have hchoose (m : ℕ) : (m+2).choose 2 = m.choose 2 + (1+2*m) := by
    have h2 : (m+2).choose 2 = (m+1).choose 1+(m+1).choose 2 :=
      Nat.choose_succ_succ' (m+1) 1
    have h1 : (m+1).choose 2 = m.choose 1+m.choose 2 := Nat.choose_succ_succ' m 1
    rw [h2, h1, Nat.choose_one_right, Nat.choose_one_right]
    omega
  rw [hchoose] at hr
  have hdim : finrank K (wedgePiece U 1) = 1+2*finrank K (V ⧸ U) := by
    rw [finrank_tangent U hU]
    change 1+2*(finrank K V-2) = _
    rw [← hz, Nat.add_sub_cancel]
  rw [hdim]
  change (finrank K (V ⧸ U)).choose 2 + finrank K (exteriorPower.map 2 U.mkQ).ker =
    (finrank K (V ⧸ U)).choose 2 + (1+2*finrank K (V ⧸ U)) at hr
  exact (Nat.add_left_cancel hr).symm

/-- Lift independently chosen three-planes from the quotient by one tangent.
The quotient has the prescribed square count. -/
theorem square_filling_with_tangent (U : Submodule K V) (hU : finrank K U = 2) (b : ℕ)
    (hV : 3 ≤ finrank K (V ⧸ U)) (hex : finrank K (V ⧸ U) ≠ 4)
    (hb : 3*b = (finrank K (V ⧸ U)).choose 2) :
    ∃ l : List (ExteriorSquare.Plane K V), l.length = b ∧
      wedgePiece U 1 ⊔ spanPlanes l = ⊤ := by
  let f := exteriorPower.map 2 U.mkQ
  obtain ⟨l,hlen,hr⟩ := (square_interpolation hV b).2
  simp only [hex, false_and, ↓reduceIte, hb, min_self] at hr
  have htop : spanPlanes l = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rwa [exteriorPower.finrank_eq])
  obtain ⟨g,hg⟩ := U.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 U.mkQ_surjective)
  have hright : Function.RightInverse g U.mkQ := fun x => LinearMap.congr_fun hg x
  let lift := l.map (mapPlane g hright.injective)
  have hmap : (spanPlanes lift).map f = ⊤ := by
    rw [show spanPlanes lift = _ from spanPlanes_map g hright.injective l, ← Submodule.map_comp]
    change (spanPlanes l).map
      ((exteriorPower.map 2 U.mkQ).comp (exteriorPower.map 2 g)) = ⊤
    rw [← exteriorPower.map_comp, hg, exteriorPower.map_id, Submodule.map_id, htop]
  refine ⟨lift, by simpa [lift] using hlen, ?_⟩
  rw [← square_quotient_kernel U hU]
  apply top_le_iff.mp
  intro x _
  obtain ⟨y,hy,he⟩ := Submodule.mem_map.mp (hmap ▸ Submodule.mem_top (x := f x))
  have hxy : x-y ∈ f.ker := by
    rw [LinearMap.mem_ker, map_sub, he, sub_self]
  have hL : f.ker ≤ f.ker ⊔ spanPlanes lift := le_sup_left
  have hR : spanPlanes lift ≤ f.ker ⊔ spanPlanes lift := le_sup_right
  have hsum := Submodule.add_mem _ (hL hxy) (hR hy)
  simpa using hsum

end

end BDD.GeneralDegree
