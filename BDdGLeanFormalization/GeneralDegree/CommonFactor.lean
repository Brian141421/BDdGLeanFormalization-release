module

public import BDdGLeanFormalization.GeneralDegree.MultigradedSupport
public import BDdGLeanFormalization.GeneralDegree.OrdinarySplit
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic

/-! # The exact exterior support of a common-factor tangent group -/

open Module exteriorPower exteriorPower.Hyperplane Set Set.powersetCard
open scoped Classical

namespace BDD.GeneralDegree

@[expose] public section

variable {K V ι I : Type*} [Field K] [AddCommGroup V] [Module K V]

private theorem supportCount_union {A B : Set ι} (h : Disjoint A B) (x : Finset ι) :
    supportCount x (A ∪ B) = supportCount x A + supportCount x B := by
  classical
  let F (S : Set ι) := @Finset.filter ι (· ∈ S) (Classical.decPred _) x
  have he : F (A ∪ B) = F A ∪ F B := by
    ext z
    simp only [F, Finset.mem_filter, Set.mem_union, Finset.mem_union]
    tauto
  have hd : Disjoint (F A) (F B) := by
    refine Finset.disjoint_left.mpr fun z hz hz' => ?_
    exact Set.disjoint_left.mp h (Finset.mem_filter.mp hz).2 (Finset.mem_filter.mp hz').2
  change (F (A ∪ B)).card = (F A).card + (F B).card
  exact (congrArg Finset.card he).trans (Finset.card_union_of_disjoint hd)

private theorem supportCount_finset_le (x z : Finset ι) :
    supportCount x (z : Set ι) ≤ z.card := by
  let P : ι → Prop := fun i => i ∈ (z : Set ι)
  let _ : DecidablePred P := Classical.decPred P
  change (x.filter P).card ≤ z.card
  apply Finset.card_le_card
  intro i hi
  exact (Finset.mem_filter.mp hi).2

/-- Exact monomial support in degree `a+2` of tangents through a common
coordinate `a`-plane with two extra directions per tangent frame. This works
for arbitrary fields and includes the empty family. -/
theorem commonFactor_coordinate_span [LinearOrder ι] (b : Basis ι K V) {a : ℕ}
    (ha : 0 < a) (A : Finset ι) (hA : A.card = a) (X : I → Finset ι)
    (hX : ∀ i, (X i).card = 2) (hd : ∀ i, Disjoint (A : Set ι) (X i : Set ι)) :
    let J := {t : powersetCard ι (a+2) |
      supportCount t.val A = a ∧ ∃ i, 1 ≤ supportCount t.val (X i)}
    let C := {t : powersetCard ι (a+2) |
      supportCount t.val A = a-1 ∧ ∃ i, supportCount t.val (X i) = 2}
    (⨆ i, wedgePiece (coordinateSpan b ((A : Set ι) ∪ X i)) (a+1)) =
      coordinateSpan (b.exteriorPower (a+2)) J ⊔ coordinateSpan (b.exteriorPower (a+2)) C := by
  intro J C
  simp_rw [← degreeFiltration_succ, degreeFiltration_coordinateSpan]
  rw [coordinateSpan_iSup]
  have he : (⋃ i, {t : powersetCard ι (a+2) |
      a+1 ≤ supportCount t.val ((A : Set ι) ∪ X i)}) = J ∪ C := by
    ext t
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, supportCount_union (hd _),
      Set.mem_union, J, C]
    have hbound : supportCount t.val A ≤ a := (supportCount_finset_le t.val A).trans_eq hA
    have hbounded (i : I) : supportCount t.val (X i) ≤ 2 :=
      (supportCount_finset_le t.val (X i)).trans_eq (hX i)
    constructor
    · rintro ⟨i,h⟩
      have hh := hbounded i
      by_cases heq : supportCount t.val A = a
      · exact Or.inl ⟨heq,i,by omega⟩
      · exact Or.inr ⟨by omega,i,by omega⟩
    · rintro (⟨h,i,hi⟩ | ⟨h,i,hi⟩) <;> exact ⟨i,by omega⟩
  rw [he, coordinateSpan, Set.image_union, Submodule.span_union]
  rfl

/-- The two support pieces of the common-factor group are separated from any
ordinary prefix occupying grades zero and one once the factor has dimension
at least three. -/
theorem commonFactor_disjoint_low_grades [LinearOrder ι] (b : Basis ι K V) {a : ℕ}
    (ha : 3 ≤ a) (A : Finset ι) (hA : A.card = a) (X : I → Finset ι)
    (hX : ∀ i, (X i).card = 2) (hd : ∀ i, Disjoint (A : Set ι) (X i : Set ι))
    (S : Submodule K (⋀[K]^(a+2) V))
    (hS : S ≤ coordinateSpan (b.exteriorPower (a+2)) {t | supportCount t.val A ≤ 1}) :
    Disjoint S (⨆ i, wedgePiece (coordinateSpan b ((A : Set ι) ∪ X i)) (a+1)) := by
  rw [commonFactor_coordinate_span b (by omega) A hA X hX hd]
  apply Disjoint.mono_left hS
  let J : Set (powersetCard ι (a+2)) :=
    {t | supportCount t.val A = a ∧ ∃ i, 1 ≤ supportCount t.val (X i)}
  let C : Set (powersetCard ι (a+2)) :=
    {t | supportCount t.val A = a-1 ∧ ∃ i, supportCount t.val (X i) = 2}
  let e := b.exteriorPower (a+2)
  change Disjoint (coordinateSpan e {t | supportCount t.val A ≤ 1})
    (coordinateSpan e J ⊔ coordinateSpan e C)
  have he : coordinateSpan e (J ∪ C) = coordinateSpan e J ⊔ coordinateSpan e C := by
    simp only [coordinateSpan, Set.image_union, Submodule.span_union]
  rw [← he]
  apply Trivector.coordinateSpan_disjoint
  apply Set.disjoint_left.mpr
  rintro t h (hl | hl)
  · exact (by have h' := hl.1; change supportCount t.val A ≤ 1 at h; omega)
  · exact (by have h' := hl.1; change supportCount t.val A ≤ 1 at h; omega)

/-- In exterior degree five or more the common-factor group and a prefix
supported in degrees zero and one contribute additively. -/
theorem commonFactor_rank_add_of_low_grades [LinearOrder ι] [FiniteDimensional K V]
    (b : Basis ι K V) {a : ℕ}
    (ha : 3 ≤ a) (A : Finset ι) (hA : A.card = a) (X : I → Finset ι)
    (hX : ∀ i, (X i).card = 2) (hd : ∀ i, Disjoint (A : Set ι) (X i : Set ι))
    (S : Submodule K (⋀[K]^(a+2) V))
    (hS : S ≤ coordinateSpan (b.exteriorPower (a+2)) {t | supportCount t.val A ≤ 1}) :
    let Q := ⨆ i, wedgePiece (coordinateSpan b ((A : Set ι) ∪ X i)) (a+1)
    finrank K ↥(S ⊔ Q) = finrank K S + finrank K Q := by
  intro Q
  have h := Submodule.finrank_sup_add_finrank_inf_eq S Q
  rw [(commonFactor_disjoint_low_grades b ha A hA X hX hd S hS).eq_bot,
    finrank_bot, Nat.add_zero] at h
  exact h

section SquareQuotient

variable [FiniteDimensional K V]

/-- Quotienting the square by the factors in an arbitrary fixed subspace
removes precisely the span of products having at least one such factor. -/
theorem square_projection_ker (U : Submodule K V) :
    (exteriorPower.map 2 U.mkQ).ker = wedgePiece U 1 := by
  have hle : wedgePiece U 1 ≤ (exteriorPower.map 2 U.mkQ).ker := by
    let b := finBasis K V
    rw [wedgePiece_eq_iSup_wedgeRight b]
    refine iSup_le fun j => ?_
    rw [powerPiece_eq_range]
    rintro _ ⟨_, ⟨z,rfl⟩, rfl⟩
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    rw [exteriorPower.coe_map, coe_wedgeRight, map_mul, ← exteriorPower.coe_map]
    have hz : exteriorPower.map 1 U.mkQ (exteriorPower.map 1 U.subtype z) = 0 := by
      apply (oneEquiv K (V ⧸ U)).injective
      have he (w : ⋀[K]^1 V) :
          (oneEquiv K (V ⧸ U)) (exteriorPower.map 1 U.mkQ w) =
            U.mkQ ((oneEquiv K V) w) :=
        LinearMap.congr_fun (oneEquiv_naturality U.mkQ) w
      have hsub : (oneEquiv K V) (exteriorPower.map 1 U.subtype z) =
          U.subtype ((oneEquiv K U) z) :=
        LinearMap.congr_fun (oneEquiv_naturality U.subtype) z
      rw [he, hsub, map_zero]
      simp
    rw [hz]
    simp
  symm
  apply Submodule.eq_of_le_of_finrank_eq hle
  have hN := U.finrank_quotient_add_finrank
  have h := (exteriorPower.map 2 U.mkQ).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (exteriorPower.map_surjective U.mkQ_surjective),
    finrank_top, exteriorPower.finrank_eq, exteriorPower.finrank_eq, ← hN] at h
  rw [finrank_wedgePiece, Nat.choose_one_right, ← hN, Nat.add_sub_cancel]
  have hc (a b : ℕ) : (a+b).choose 2 = a.choose 2 + a*b + b.choose 2 := by
    rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Finset.sum_range_succ, Nat.choose_one_right, add_comm, add_left_comm, add_assoc]
  rw [hc, mul_comm (finrank K (V ⧸ U)) (finrank K U)] at h
  change finrank K U * finrank K (V ⧸ U) + (finrank K U).choose 2 =
    finrank K ↥(exteriorPower.map 2 U.mkQ).ker
  omega

end SquareQuotient

section Cubic

variable {H : Type*} [AddCommGroup H] [Module K H] [FiniteDimensional K H]

omit [FiniteDimensional K H] in
private theorem outside_group_split (k : ℕ) (X : I → Submodule K H) :
    (⨆ i, wedgePiece (outside (X i) 0) (k+1)) =
      ((⨆ i, wedgePiece (X i) (k+1)).prod (⨆ i, wedgePiece (X i) k)).map (join (k+1)) := by
  simpa [OrdinaryBlock.parent, OrdinaryBlock.parentPlane, OrdinaryBlock.left,
    OrdinaryBlock.right, OrdinaryBlock.inside] using
    (ordinary_split_span (K := K) k (fun _ : I => .outsideTangent) X)

private theorem rank_join_sup (k : ℕ) (S U : Submodule K (⋀[K]^(k+1) H))
    (P W : Submodule K (⋀[K]^k H)) :
    finrank K ↥((S.prod P).map (join k) ⊔ (U.prod W).map (join k)) =
      finrank K ↥(S ⊔ U) + finrank K ↥(P ⊔ W) := by
  rw [← Submodule.map_sup]
  have hprod : S.prod P ⊔ U.prod W = (S ⊔ U).prod (P ⊔ W) := by
    simp only [LinearMap.prod_eq_sup_map, Submodule.map_sup]
    ac_rfl
  rw [hprod, ← (Submodule.equivMapOfInjective _ (join_injective _) _).finrank_eq,
    PureCone.finrank_trace, PureCone.leftTrace, PureCone.rightTrace,
    Submodule.prod_comap_inl, Submodule.prod_map_snd]

/-- The common-line cubic group and an arbitrary two-grade prefix have an
exact rank identity, including both possible overlaps. Here `S` is an
arbitrary pure hyperplane cubic span and `P` its independent grade-one data. -/
theorem commonLine_cubic_rank (X : I → Submodule K H)
    (S : Submodule K (⋀[K]^3 H)) (P : Submodule K (⋀[K]^2 H)) :
    finrank K ↥((S.prod P).map (join 2) ⊔ (⨆ i, wedgePiece (outside (X i) 0) 2)) =
      finrank K ↥(S ⊔ (⨆ i, wedgePiece (X i) 2)) +
      finrank K ↥(P ⊔ (⨆ i, wedgePiece (X i) 1)) := by
  rw [outside_group_split 1]
  exact rank_join_sup 2 _ _ _ _

/-- Two transverse lines give the common two-plane in quartic degree. An
ordinary prefix supported in degrees zero and one overlaps exactly in the
two copies of its cubic generator space. -/
theorem commonTwoPlane_quartic_rank (X : I → Submodule K H)
    (hdim : ∀ i, finrank K (X i) = 2)
    (S : Submodule K (⋀[K]^4 H)) (P : Submodule K (⋀[K]^3 H)) :
    let L := (S.prod P).map (join 3)
    let R := (P.prod (⊥ : Submodule K (⋀[K]^2 H))).map (join 2)
    finrank K ↥((L.prod R).map (join 3) ⊔
      (⨆ i, wedgePiece (outside (outside (X i) 0) 0) 3)) =
      finrank K S + 2*finrank K ↥(P ⊔ (⨆ i, wedgePiece (X i) 2)) +
        finrank K ↥(⨆ i, wedgePiece (X i) 1) := by
  intro L R
  rw [outside_group_split 2, rank_join_sup]
  have hleft (i : I) : wedgePiece (X i) 3 = ⊥ := by
    apply Submodule.finrank_eq_zero.mp
    rw [finrank_wedgePiece, hdim]
    simp [Nat.choose_eq_zero_of_lt]
  have hzero : (⨆ i, wedgePiece (X i) 3) = ⊥ := by simp [hleft]
  rw [outside_group_split 2 X, hzero]
  change finrank K ↥((S.prod P).map (join 3) ⊔
      ((⊥ : Submodule K (⋀[K]^4 H)).prod (⨆ i, wedgePiece (X i) 2)).map (join 3)) +
    finrank K ↥((P.prod (⊥ : Submodule K (⋀[K]^2 H))).map (join 2) ⊔
      (⨆ i, wedgePiece (outside (X i) 0) 2)) = _
  rw [rank_join_sup, commonLine_cubic_rank, sup_bot_eq, bot_sup_eq]
  ring

end Cubic

end

end BDD.GeneralDegree
