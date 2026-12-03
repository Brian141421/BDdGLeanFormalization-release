module

public import BDdGLeanFormalization.AmbientExtension
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.OrdinaryCubic
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.ReverseEnhancement
import Mathlib.Tactic

open Module Set exteriorPower exteriorPower.Hyperplane ExteriorSquare

namespace BDD.GeneralDegree.CubicAlternative

@[expose] public section

universe u
variable {K H V : Type u} {I : Type*} [Field K] [AddCommGroup H] [Module K H]
  [AddCommGroup V] [Module K V]

theorem wedge_cubic_mono {U W : Submodule K H} (hle : U ≤ W) :
    wedgePiece U 2 ≤ wedgePiece W 2 := by
  apply Submodule.comap_mono
  rw [supportFiltration,supportFiltration]
  unfold embeddedPower
  gcongr

private theorem wedgeRight_mem_cubic {U : Submodule K H} {x : ⋀[K]^2 H}
    (hx : x ∈ powerPiece U 2) (h : H) : wedgeRight 2 h x ∈ wedgePiece U 2 := by
  rw [powerPiece,gradedPart,Submodule.mem_comap] at hx
  change ((wedgeRight 2 h x : ⋀[K]^3 H) : ExteriorAlgebra K H) ∈ supportFiltration U 2 1
  rw [coe_wedgeRight,supportFiltration,ExteriorAlgebra.exteriorPower,pow_one]
  exact Submodule.mul_mem_mul hx ⟨h,rfl⟩

private theorem coe_cubic_ιMulti {r : ℕ} (v : Fin r → H) :
    ((ιMulti K r v : ⋀[K]^r H) : ExteriorAlgebra K H) = ExteriorAlgebra.ιMulti K r v := rfl

private theorem alg_single (v : H) :
    ExteriorAlgebra.ιMulti K 1 (fun _ => v) = ExteriorAlgebra.ι K v := by
  rw [ExteriorAlgebra.ιMulti_succ_apply,ExteriorAlgebra.ιMulti_zero_apply,mul_one]

private theorem cubicPower_indep [FiniteDimensional K H]
    (hH : 3 ≤ finrank K H) (U : I → Submodule K H)
    (hi : iSupIndep fun i => wedgePiece (U i) 2) :
    iSupIndep fun i => powerPiece (U i) 2 := by
  apply iSupIndep_of_wedge (d := 2) (e := 1) hH hi
  intro i x hx y
  obtain ⟨v,rfl⟩ := (oneEquiv K H).symm.surjective y
  have he : wedge K H 2 1 x ((oneEquiv K H).symm v) = wedgeRight 2 v x := by
    apply Subtype.ext
    simp only [wedge,DirectSum.gMulLHom_apply_apply,SetLike.coe_gMul,
      coe_wedgeRight,oneEquiv_symm_apply,coe_cubic_ιMulti,alg_single]
  rw [he]
  exact wedgeRight_mem_cubic hx v

private noncomputable def cubicCoefficients (U : Submodule K H) :
    (d : ℕ) → Submodule K (⋀[K]^d H)
  | 2 => powerPiece U 2
  | 3 => wedgePiece U 2
  | _ => ⊥

private theorem cubic_wedge_le_ambient [FiniteDimensional K H] [FiniteDimensional K V]
    (U : Submodule K H) :
    wedgePiece (U.map (LinearMap.inl K H V)) 2 ≤ ambientExtension V 3 (cubicCoefficients U) := by
  let F := LinearMap.inl K H V
  let G := LinearMap.inr K H V
  rw [wedgePiece_eq_iSup_wedgeRight ((finBasis K H).prod (finBasis K V))]
  apply iSup_le
  rintro (j|j) y ⟨z,hz,rfl⟩
  · have hz' : z ∈ (powerPiece U 2).map (map 2 F) := by
      rw [powerPiece_map_linear]
      exact hz
    obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hz'
    rw [Basis.prod_apply]
    change wedgeRight 2 (F (finBasis K H j)) (map 2 F x) ∈ _
    rw [← wedgeRight_natural 2 F x (finBasis K H j)]
    apply Submodule.subset_span
    refine ⟨3,0,rfl,wedgeRight 2 (finBasis K H j) x,wedgeRight_mem_cubic hx _,
      ιMulti K 0 Fin.elim0,?_⟩
    simp only [coe_map,coe_cubic_ιMulti,ExteriorAlgebra.ιMulti_zero_apply,map_one,mul_one]
    rfl
  · have hz' : z ∈ (powerPiece U 2).map (map 2 F) := by
      rw [powerPiece_map_linear]
      exact hz
    obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hz'
    rw [Basis.prod_apply]
    change wedgeRight 2 (G (finBasis K V j)) (map 2 F x) ∈ _
    apply Submodule.subset_span
    refine ⟨2,1,rfl,x,hx,ιMulti K 1 (fun _ => finBasis K V j),?_⟩
    simp only [coe_wedgeRight,coe_map,coe_cubic_ιMulti,alg_single,
      ExteriorAlgebra.map_apply_ι]
    rfl

/-- Independent ordinary cubic wedge pieces stay independent after adjoining
an arbitrary finite complement and extending their free wedge factor. -/
theorem cubic_wedge_ambient_indep [FiniteDimensional K H] [FiniteDimensional K V]
    (hH : 3 ≤ finrank K H) (U : I → Submodule K H)
    (hi : iSupIndep fun i => wedgePiece (U i) 2) :
    iSupIndep fun i => wedgePiece ((U i).map (LinearMap.inl K H V)) 2 := by
  have hC : ∀ d ≤ 3, iSupIndep (fun i : I => cubicCoefficients (U i) d) := by
    intro d hd
    interval_cases d
    · intro i; exact disjoint_bot_left
    · intro i; exact disjoint_bot_left
    · exact cubicPower_indep hH U hi
    · exact hi
  apply (iSupIndep_ambientExtension (W := V) hC).mono
  intro i
  exact cubic_wedge_le_ambient (U i)

/-- Adjoining unused coordinates preserves independence of cubic wedge
pieces together with fixed cubic subspaces included in the old summand. -/
theorem cubic_ambient_indep_with_fixed [FiniteDimensional K H] [FiniteDimensional K V]
    {J : Type*} (hH : 3 ≤ finrank K H) (U : I → Submodule K H)
    (Q : J → Submodule K (⋀[K]^3 H))
    (hi : iSupIndep (Sum.elim (fun i => wedgePiece (U i) 2) Q)) :
    iSupIndep (Sum.elim
      (fun i => wedgePiece ((U i).map (LinearMap.inl K H V)) 2)
      (fun j => (Q j).map (exteriorPower.map 3 (LinearMap.inl K H V)))) := by
  let F := LinearMap.inl K H V
  let D (j : J) (d : ℕ) : Submodule K (⋀[K]^d H) :=
    match d with
    | 3 => Q j
    | _ => ⊥
  let C (i : I ⊕ J) (d : ℕ) : Submodule K (⋀[K]^d H) :=
    Sum.elim (fun i => cubicCoefficients (U i) d) (fun j => D j d) i
  have hcoeff : ∀ d ≤ 3, iSupIndep (fun i => C i d) := by
    intro d hd
    interval_cases d
    · intro i; cases i <;> exact disjoint_bot_left
    · intro i; cases i <;> exact disjoint_bot_left
    · have hp := cubicPower_indep hH U (hi.comp Sum.inl_injective)
      intro i
      cases i with
      | inr j => exact disjoint_bot_left
      | inl i =>
        refine (hp i).mono_right ?_
        apply iSup_le
        rintro (j|j) <;> apply iSup_le <;> intro hj
        · exact le_iSup_of_le j (le_iSup_of_le (fun e => hj (congrArg Sum.inl e)) le_rfl)
        · exact bot_le
    · exact hi
  apply (iSupIndep_ambientExtension (W := V) hcoeff).mono
  rintro (i|j)
  · exact cubic_wedge_le_ambient (U i)
  · rintro _ ⟨x,hx,rfl⟩
    apply Submodule.subset_span
    refine ⟨3,0,rfl,x,hx,ιMulti K 0 Fin.elim0,?_⟩
    simp only [coe_map,coe_cubic_ιMulti,ExteriorAlgebra.ιMulti_zero_apply,map_one,mul_one]


/-- A pointwise fixer of the support fixes the cubic wedge subspace as a
subspace, while acting freely on the remaining wedge factor. -/
theorem stable_group_cubic (Q : I → Submodule K H) :
    InvariantSubmodule.Stable (pointwiseAction K H V 3)
      (⨆ i, wedgePiece ((Q i).map (LinearMap.inl K H V)) 2) := by
  apply (stable_pointwiseAction_iff _).mpr
  intro e he
  apply (Submodule.map_le_iff_le_comap).mp
  rw [Submodule.map_iSup]
  refine iSup_le fun i => ?_
  rw [RankCertificate.map_wedgePiece_equiv,← Submodule.map_comp]
  have hcomp : e.toLinearMap.comp (LinearMap.inl K H V) = LinearMap.inl K H V :=
    LinearMap.ext fun x => he x
  rw [hcomp]
  exact le_iSup (fun i => wedgePiece ((Q i).map (LinearMap.inl K H V)) 2) i

private theorem coordinate_prod_left {ι κ : Type*} (b : Basis ι K H) (c : Basis κ K V) :
    coordinateSpan (b.prod c) (range Sum.inl) = (LinearMap.inl K H V).range := by
  rw [coordinateSpan,← Set.range_comp,← Submodule.map_top,← b.span_eq,Submodule.map_span,← Set.range_comp]
  congr 2
  funext j
  exact Basis.prod_apply b c (.inl j)

private theorem coordinate_prod_right {ι κ : Type*} (b : Basis ι K H) (c : Basis κ K V) :
    coordinateSpan (b.prod c) (range Sum.inr) = (LinearMap.inr K H V).range := by
  rw [coordinateSpan,← Set.range_comp,← Submodule.map_top,← c.span_eq,Submodule.map_span,← Set.range_comp]
  congr 2
  funext j
  exact Basis.prod_apply b c (.inr j)

private theorem supports_disjoint {ι κ : Type*} [LinearOrder (ι ⊕ κ)] :
    Disjoint
      {T : powersetCard (ι ⊕ κ) 3 | 2 ≤ supportCount T.val (range Sum.inl)}
      {T : powersetCard (ι ⊕ κ) 3 | 2 ≤ supportCount T.val (range Sum.inr)} := by
  classical
  apply Set.disjoint_left.mpr
  intro T hL hR
  let p : ι ⊕ κ → Prop := fun j => j ∈ (range Sum.inl : Set (ι ⊕ κ))
  let q : ι ⊕ κ → Prop := fun j => j ∈ (range Sum.inr : Set (ι ⊕ κ))
  let A := @Finset.filter _ p (Classical.decPred _) T.val
  let B := @Finset.filter _ q (Classical.decPred _) T.val
  have hAB : Disjoint A B := by
    refine Finset.disjoint_left.mpr fun j hA hB => ?_
    have ha : p j := (@Finset.mem_filter _ p (Classical.decPred _) _ _).mp hA |>.2
    have hb : q j := (@Finset.mem_filter _ q (Classical.decPred _) _ _).mp hB |>.2
    obtain ⟨x,rfl⟩ := ha
    obtain ⟨y,h⟩ := hb
    cases h
  have hu : (A ∪ B).card ≤ T.val.card := Finset.card_le_card
    (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  rw [Finset.card_union_of_disjoint hAB,powersetCard.card_eq] at hu
  change 2 ≤ A.card at hL
  change 2 ≤ B.card at hR
  omega

/-- A cubic monomial cannot use at least two coordinates in each of two
disjoint complementary supports. -/
theorem cubic_product_support_disjoint [FiniteDimensional K H] [FiniteDimensional K V] :
    Disjoint (wedgePiece (LinearMap.inl K H V).range 2)
      (wedgePiece (LinearMap.inr K H V).range 2) := by
  let b := finBasis K H
  let c := finBasis K V
  let : LinearOrder (Fin (finrank K H) ⊕ Fin (finrank K V)) :=
    LinearOrder.lift' finSumFinEquiv finSumFinEquiv.injective
  rw [← coordinate_prod_left b c,← coordinate_prod_right b c,← degreeFiltration_succ,
    ← degreeFiltration_succ,degreeFiltration_coordinateSpan,degreeFiltration_coordinateSpan,
    disjoint_iff_inf_le,coordinateSpan_inf,supports_disjoint.inter_eq,coordinateSpan]
  simp

/-- Two separated support families of cubic wedge pieces have disjoint spans. -/
theorem cubic_separated_sums [FiniteDimensional K H] [FiniteDimensional K V] {J : Type*}
    (L : I → Submodule K H) (R : J → Submodule K V) :
    Disjoint (⨆ i, wedgePiece ((L i).map (LinearMap.inl K H V)) 2)
      (⨆ j, wedgePiece ((R j).map (LinearMap.inr K H V)) 2) := by
  apply cubic_product_support_disjoint.mono
  · exact iSup_le fun i => wedge_cubic_mono (by
      rintro _ ⟨x,_,rfl⟩
      exact LinearMap.mem_range_self _ x)
  · exact iSup_le fun j => wedge_cubic_mono (by
      rintro _ ⟨x,_,rfl⟩
      exact LinearMap.mem_range_self _ x)

/-- Adding local cubic vectors supported on the fixed summand preserves
stability for the pointwise stabilizer. -/
theorem stable_group_cubic_with_local (Q : I → Submodule K H) (L : Submodule K (⋀[K]^3 H)) :
    InvariantSubmodule.Stable (pointwiseAction K H V 3)
      ((⨆ i, wedgePiece ((Q i).map (LinearMap.inl K H V)) 2) ⊔
        L.map (exteriorPower.map 3 (LinearMap.inl K H V))) := by
  apply (stable_pointwiseAction_iff _).mpr
  intro e he
  apply (Submodule.map_le_iff_le_comap).mp
  rw [Submodule.map_sup]
  apply sup_le
  · exact ((Submodule.map_le_iff_le_comap).mpr
      ((stable_pointwiseAction_iff _).mp (stable_group_cubic Q) e he)).trans le_sup_left
  · rw [← Submodule.map_comp,← exteriorPower.map_comp]
    have hm : e.toLinearMap.comp (LinearMap.inl K H V) = LinearMap.inl K H V :=
      LinearMap.ext fun x => he x
    rw [hm]
    exact le_sup_right

end
end BDD.GeneralDegree.CubicAlternative
