module

public import BDdGLeanFormalization.GeneralDegree.CommonFactor
public import BDdGLeanFormalization.ExteriorSquareInterpolation
import Mathlib.Tactic

/-! # Actual square-quotient ranks for a common-line cubic group -/

open Module exteriorPower ExteriorSquare

namespace BDD.GeneralDegree

@[expose] public section

variable {K H I : Type*} [Field K] [AddCommGroup H] [Module K H] [FiniteDimensional K H]

omit [FiniteDimensional K H] in
private theorem powerPiece_one_eq (U : Submodule K H) :
    powerPiece U 1 = U.map (oneEquiv K H).symm.toLinearMap := by
  let e := oneEquiv K H
  apply Submodule.map_injective_of_injective (f := e.toLinearMap) e.injective
  rw [powerPiece_eq_range, ← LinearMap.range_comp, show e = oneEquiv K H from rfl,
    oneEquiv_naturality, LinearMap.range_comp, LinearEquiv.range,
    Submodule.map_top, Submodule.range_subtype,
    ← Submodule.map_comp, LinearEquiv.comp_symm, Submodule.map_id]

/-- The square projection of the common-line group depends only on the
sum of the supporting two-planes, even when those planes overlap. -/
theorem iSup_square_wedge (X : I → Submodule K H) :
    (⨆ i, wedgePiece (X i) 1) = wedgePiece (⨆ i, X i) 1 := by
  simp_rw [wedgePiece_eq_iSup_wedgeRight (finBasis K H), powerPiece_one_eq,
    Submodule.map_iSup]
  exact iSup_comm

/-- The right subsystem of a cubic common-line peel achieves the sum of the
group rank and the exact square quotient rank. Any specified group span
allows independent lifts of the quotient three-planes and radial planes. -/
theorem commonLine_right_rank (X : I → Submodule K H) (b c : ℕ)
    (hn : 3 ≤ finrank K H - finrank K ↥(⨆ i, X i))
    (hne : finrank K H - finrank K ↥(⨆ i, X i) ≠ 4)
    (hbudget : 3*b+c ≤ (finrank K H - finrank K ↥(⨆ i, X i)).choose 2) :
    ∃ A : List (Plane K H), ∃ R : Fin c → Submodule K H,
      A.length = b ∧ (∀ i, finrank K (R i) = 2) ∧
      finrank K ↥((⨆ i, wedgePiece (X i) 1) ⊔ (spanPlanes A ⊔ ⨆ i, powerPiece (R i) 2)) =
        finrank K ↥(⨆ i, wedgePiece (X i) 1) + (3*b+c) := by
  let U := ⨆ i, X i
  let π := exteriorPower.map 2 U.mkQ
  have hQ : finrank K (H ⧸ U) = finrank K H-finrank K U := by
    have h := U.finrank_quotient_add_finrank
    omega
  have hQn : 3 ≤ finrank K (H ⧸ U) := by rwa [hQ]
  obtain ⟨A, hl, hr⟩ := (square_interpolation hQn b).2
  have hA : finrank K (spanPlanes A) = 3*b := by
    have he : 3*b ≤ (finrank K (H ⧸ U)).choose 2 := by
      rw [hQ]
      exact (Nat.le_add_right _ _).trans hbudget
    have hne' : finrank K (H ⧸ U) ≠ 4 := by rw [hQ]; exact hne
    simpa [hne', min_eq_left he] using hr
  obtain ⟨R, hR, hrank⟩ := exists_radial_extension (r := c) (spanPlanes A) (by
    rw [hA, exteriorPower.finrank_eq, hQ]
    exact hbudget)
  obtain ⟨g, hg⟩ := U.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 U.mkQ_surjective)
  have hright : Function.RightInverse g U.mkQ := fun x => LinearMap.congr_fun hg x
  let Z (i : Fin c) := (R i).map g
  let T := spanPlanes (A.map (mapPlane g hright.injective)) ⊔ ⨆ i, powerPiece (Z i) 2
  refine ⟨A.map (mapPlane g hright.injective), Z, by simpa using hl, ?_, ?_⟩
  · intro i
    exact (Submodule.equivMapOfInjective _ hright.injective (R i)).finrank_eq.symm.trans (hR i)
  have hid : π.comp (exteriorPower.map 2 g) = LinearMap.id := by
    change (exteriorPower.map 2 U.mkQ).comp (exteriorPower.map 2 g) = _
    rw [← exteriorPower.map_comp, hg, exteriorPower.map_id]
  have hrad (i : Fin c) : (powerPiece (Z i) 2).map π = powerPiece (R i) 2 := by
    change (powerPiece ((R i).map g) 2).map π = _
    rw [powerPiece_map_linear, ← Submodule.map_comp, hg, Submodule.map_id]
  have hm : T.map π = spanPlanes A ⊔ ⨆ i, powerPiece (R i) 2 := by
    unfold T
    rw [Submodule.map_sup, Submodule.map_iSup, spanPlanes_map,
      ← Submodule.map_comp, hid, Submodule.map_id, iSup_congr hrad]
  have hk : π.ker = wedgePiece U 1 := square_projection_ker U
  have hz : π.ker.map π = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact LinearMap.mem_ker.mp hx
  have hgdim := Trivector.finrank_map_add_trace π (π.ker ⊔ T)
  rw [Submodule.map_sup, hz, bot_sup_eq, hm, inf_eq_right.mpr le_sup_left,
    hrank, hA] at hgdim
  rw [iSup_square_wedge]
  rw [← hk]
  exact hgdim.trans (add_comm _ _)

/-- The archived Gr(4,253) common-line step has an unconditional projected
rank of 31,123 as soon as its supporting planes span the required thirty
directions. The remaining cubic trace is a separate rank problem. -/
theorem archived_253_right_rank (X : Fin 15 → Submodule K H)
    (hH : finrank K H = 250) (hX : finrank K ↥(⨆ i, X i) = 30) :
    ∃ A : List (Plane K H), ∃ R : Submodule K H,
      A.length = 8029 ∧ finrank K R = 2 ∧
      finrank K ↥((⨆ i, wedgePiece (X i) 1) ⊔ (spanPlanes A ⊔ powerPiece R 2)) = 31123 := by
  have hdim : finrank K ↥(⨆ i, wedgePiece (X i) 1) = 7035 := by
    rw [iSup_square_wedge, finrank_wedgePiece, hX, hH]
    decide
  obtain ⟨A,R,hA,hR,h⟩ := commonLine_right_rank X 8029 1
    (by rw [hH,hX]; decide) (by rw [hH,hX]; decide) (by rw [hH,hX]; norm_num [Nat.choose_two_right])
  rw [iSup_unique (f := fun i : Fin 1 => powerPiece (R i) 2), hdim] at h
  exact ⟨A,R 0,hA,hR 0,h⟩

/-- Concrete attainment of the archived projected bound in the prescribed
250-dimensional hyperplane, with fifteen independent two-plane supports. -/
theorem archived_253_right_exists (K : Type*) [Field K] :
    ∃ X : Fin 15 → Submodule K (ExteriorSquare.Coord K 250),
      ∃ A : List (Plane K (ExteriorSquare.Coord K 250)),
      ∃ R : Submodule K (ExteriorSquare.Coord K 250),
        (∀ i, finrank K (X i) = 2) ∧ iSupIndep X ∧ A.length = 8029 ∧
        finrank K R = 2 ∧
        finrank K ↥((⨆ i, wedgePiece (X i) 1) ⊔ (spanPlanes A ⊔ powerPiece R 2)) = 31123 := by
  let e : (Fin 15 × Fin 2) ↪ Fin 250 :=
    finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb (by decide : 15*2 ≤ 250))
  let f (i : Fin 15) : Fin 2 ↪ Fin 250 :=
    ⟨fun j => e (i,j), fun j k h => congrArg Prod.snd (e.injective h)⟩
  let P (i : Fin 15) := (Finset.univ : Finset (Fin 2)).map (f i)
  let B := Pi.basisFun K (Fin 250)
  let X (i : Fin 15) := coordinateSpan B (P i : Set (Fin 250))
  have h2 (i : Fin 15) : finrank K (X i) = 2 := by
    change finrank K (coordinateSpan B (P i : Set (Fin 250))) = _
    rw [finrank_coordinateSpan_finset]
    simp [P]
  have hd : Pairwise fun i j => Disjoint (P i : Set (Fin 250)) (P j : Set (Fin 250)) := by
    intro i j hij
    refine Set.disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨b,_,hh⟩ := Finset.mem_map.mp hz'
    exact hij (congrArg Prod.fst (e.injective hh)).symm
  have hi : iSupIndep X := independent_of_coordinate_supports B _ hd X (fun _ => le_rfl)
  have hX : finrank K ↥(⨆ i, X i) = 30 := by
    rw [finrank_iSup_of_indep X hi]
    simp [h2]
  obtain ⟨A,R,hA,hR,hr⟩ := archived_253_right_rank X (finrank_coord K 250) hX
  exact ⟨X,A,R,h2,hi,hA,hR,hr⟩

/-- The two pieces of a coordinate common-factor group have the prescribed
exact ranks. The cubic pieces have disjoint monomial supports. The square
pieces together form the kernel of projection away from all their supports. -/
theorem commonFactor_plane_piece_ranks {ι : Type*} [LinearOrder ι] [Fintype I]
    (b : Basis ι K H) (P : I → Finset ι)
    (hsize : ∀ i, (P i).card = 2)
    (hd : Pairwise fun i j => Disjoint (P i : Set ι) (P j : Set ι)) :
    let X := fun i => coordinateSpan b (P i : Set ι)
    let s := Fintype.card I
    let m := finrank K H
    finrank K ↥(⨆ i, wedgePiece (X i) 2) = s*(m-2) ∧
    finrank K ↥(⨆ i, wedgePiece (X i) 1) = m.choose 2 - (m-2*s).choose 2 := by
  intro X s m
  have h2 (i : I) : finrank K (X i) = 2 :=
    (finrank_coordinateSpan_finset b (P i)).trans (hsize i)
  have hi : iSupIndep X := independent_of_coordinate_supports b _ hd _ (fun _ => le_rfl)
  have hC : iSupIndep (fun i => wedgePiece (X i) 2) := by
    simp_rw [← degreeFiltration_succ]
    exact independent_pair_supports b (fun i => (P i : Set ι)) hd (by decide)
  have hU : finrank K ↥(⨆ i, X i) = 2*s := by
    rw [finrank_iSup_of_indep _ hi]
    simp [h2, s, Nat.mul_comm]
  constructor
  · rw [finrank_iSup_of_indep _ hC]
    simp only [finrank_cone _ (h2 _), Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rfl
  · let U := ⨆ i, X i
    let π := exteriorPower.map 2 U.mkQ
    have hv : finrank K (H ⧸ U) = m-2*s := by
      have h := U.finrank_quotient_add_finrank
      change finrank K (H ⧸ U) + finrank K ↥(⨆ i, X i) = m at h
      omega
    have hr := π.finrank_range_add_finrank_ker
    have hp : π.range = ⊤ := LinearMap.range_eq_top.mpr (exteriorPower.map_surjective U.mkQ_surjective)
    rw [hp, finrank_top, exteriorPower.finrank_eq, exteriorPower.finrank_eq,
      square_projection_ker, hv] at hr
    rw [iSup_square_wedge]
    exact Nat.eq_sub_of_add_eq (by simpa [add_comm] using hr)

/-- The signed capacity calculation in the archived common-line obstruction. -/
theorem archived_253_budgets :
    (250 : ℕ).choose 2 - (220 : ℕ).choose 2 = 7035 ∧
    3*(2628+5401)+1 = 24088 ∧
    2628*(3*250-8)+(1+15)*(250-2)+4*(156904-5401) = 2559956 ∧
    2559956+5401 = 2565357 ∧
    2565357+31123 = 2596480 := by
  norm_num [Nat.choose_two_right]


end

end BDD.GeneralDegree
