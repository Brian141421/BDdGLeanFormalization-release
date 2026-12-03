module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Data.Finset.Sum
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Support filtrations of exterior powers
-/

open Module Set Set.powersetCard
open scoped Classical Pointwise

namespace exteriorPower

@[expose] public section

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The span of a set of indices of a specified basis. -/
noncomputable def coordinateSpan (b : Basis ι K V) (P : Set ι) : Submodule K V :=
  Submodule.span K (b '' P)

/-- Count the indices in a finite support that belong to the distinguished set. -/
noncomputable def supportCount (s : Finset ι) (J : Set ι) : ℕ :=
  (@Finset.filter ι (· ∈ J) (Classical.decPred _) s).card

theorem basis_mem_coordinateSpan (b : Basis ι K V) {P : Set ι} {i : ι} (hi : i ∈ P) :
    b i ∈ coordinateSpan b P :=
  Submodule.subset_span ⟨i, hi, rfl⟩

theorem coordinateSpan_le (b : Basis ι K V) {P : Set ι} {W : Submodule K V} :
    coordinateSpan b P ≤ W ↔ ∀ i ∈ P, b i ∈ W := by
  rw [coordinateSpan, Submodule.span_le]
  exact Set.image_subset_iff

theorem finrank_coordinateSpan (b : Basis ι K V) (P : Set ι) [Fintype P] :
    finrank K (coordinateSpan b P) = Fintype.card P := by
  rw [coordinateSpan, ← Set.range_domRestrict]
  exact finrank_span_eq_card (b.linearIndependent.comp Subtype.val Subtype.val_injective)

variable [LinearOrder ι]

private theorem basis_mul_of_disjoint_finset (b : Basis ι K V) {s t : Finset ι}
    (h : Disjoint s t) :
    ∃ sign : ℤˣ, b.ExteriorAlgebra s * b.ExteriorAlgebra t =
      sign • b.ExteriorAlgebra (s ∪ t) := by
  let a : powersetCard ι s.card := ofCard (s := s) rfl
  let c : powersetCard ι t.card := ofCard (s := t) rfl
  have hc : Disjoint a.val c.val := h
  refine ⟨(permOfDisjoint hc).sign, ?_⟩
  have hm := ExteriorAlgebra.basis_mul_of_disjoint b a c hc
  rw [coe_disjUnion, Finset.disjUnion_eq_union] at hm
  exact hm

private theorem basis_mul_of_not_disjoint_finset (b : Basis ι K V) {s t : Finset ι}
    (h : ¬ Disjoint s t) : b.ExteriorAlgebra s * b.ExteriorAlgebra t = 0 :=
  ExteriorAlgebra.basis_mul_of_not_disjoint b (ofCard (s := s) rfl) (ofCard (s := t) rfl) h

/-- Multiplication of exterior coordinate spans is disjoint union of their allowed supports. -/
theorem coordinateSpan_mul (b : Basis ι K V) (P Q : Set (Finset ι)) :
    coordinateSpan b.ExteriorAlgebra P * coordinateSpan b.ExteriorAlgebra Q =
      coordinateSpan b.ExteriorAlgebra
        {u | ∃ s ∈ P, ∃ t ∈ Q, Disjoint s t ∧ s ∪ t = u} := by
  classical
  have hh : coordinateSpan b.ExteriorAlgebra P * coordinateSpan b.ExteriorAlgebra Q =
      Submodule.span K ((b.ExteriorAlgebra '' P) * (b.ExteriorAlgebra '' Q)) := by
    exact Submodule.span_mul_span _ _ _
  apply le_antisymm
  · rw [hh, Submodule.span_le]
    rintro _ ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩
    change b.ExteriorAlgebra s * b.ExteriorAlgebra t ∈ coordinateSpan b.ExteriorAlgebra _
    by_cases h : Disjoint s t
    · obtain ⟨z, hz⟩ := basis_mul_of_disjoint_finset b h
      rw [hz, Submodule.smul_mem_iff']
      exact basis_mem_coordinateSpan _ ⟨s, hs, t, ht, h, rfl⟩
    · rw [basis_mul_of_not_disjoint_finset b h]
      exact Submodule.zero_mem _
  · apply (coordinateSpan_le _).mpr
    rintro _ ⟨s, hs, t, ht, hst, rfl⟩
    obtain ⟨z, hz⟩ := basis_mul_of_disjoint_finset b hst
    rw [← Submodule.smul_mem_iff' _ z, ← hz]
    exact Submodule.mul_mem_mul (basis_mem_coordinateSpan _ hs) (basis_mem_coordinateSpan _ ht)

@[simp] theorem exteriorBasis_empty (b : Basis ι K V) : b.ExteriorAlgebra ∅ = 1 := by
  rw [ExteriorAlgebra.basis_apply_ofCard b (show (∅ : Finset ι).card = 0 by simp),
    ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_zero_apply]

@[simp] theorem exteriorBasis_singleton (b : Basis ι K V) (i : ι) :
    b.ExteriorAlgebra {i} = ExteriorAlgebra.ι K (b i) := by
  rw [ExteriorAlgebra.basis_apply_ofCard b (Finset.card_singleton i),
    ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_apply]
  simp [ofFinEmbEquiv_symm_apply, Finset.orderEmbOfFin_singleton]

/-- A homogeneous exterior power of a subspace, embedded in the ambient algebra. -/
noncomputable def embeddedPower (U : Submodule K V) (a : ℕ) :
    Submodule K (ExteriorAlgebra K V) :=
  (U.map (ExteriorAlgebra.ι K)) ^ a

/-- The embedded power is exactly the image of the canonical exterior inclusion. -/
theorem embeddedPower_eq_range (U : Submodule K V) (a : ℕ) :
    embeddedPower U a = (map a U.subtype).range.map (⋀[K]^a V).subtype := by
  rw [embeddedPower, ← LinearMap.range_comp, subtype_comp_map_eq, LinearMap.range_comp,
    Submodule.range_subtype]
  change _ = Submodule.map (ExteriorAlgebra.map U.subtype).toLinearMap
    ((ExteriorAlgebra.ι K : U →ₗ[K] _).range ^ a)
  rw [Submodule.map_pow]
  congr 1
  rw [← LinearMap.range_comp]
  have h : (ExteriorAlgebra.map U.subtype).toLinearMap.comp (ExteriorAlgebra.ι K) =
      (ExteriorAlgebra.ι K).comp U.subtype := by
    ext x
    exact ExteriorAlgebra.map_apply_ι _ _
  rw [h, LinearMap.range_comp, Submodule.range_subtype]

/-- The embedded exterior power of a coordinate subspace has exactly the corresponding
homogeneous basis supports. -/
theorem embeddedPower_coordinateSpan (b : Basis ι K V) (J : Set ι) (a : ℕ) :
    embeddedPower (coordinateSpan b J) a =
      coordinateSpan b.ExteriorAlgebra {s | s.card = a ∧ (↑s : Set ι) ⊆ J} := by
  classical
  have h₁ : (coordinateSpan b J).map (ExteriorAlgebra.ι K) =
      coordinateSpan b.ExteriorAlgebra {s | s.card = 1 ∧ (↑s : Set ι) ⊆ J} := by
    rw [coordinateSpan, Submodule.map_span]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      rw [← exteriorBasis_singleton b i]
      exact basis_mem_coordinateSpan _ (by simp [hi])
    · apply (coordinateSpan_le _).mpr
      rintro s ⟨hs, hJ⟩
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hs
      rw [exteriorBasis_singleton]
      exact Submodule.subset_span ⟨b i, ⟨i, hJ (by simp), rfl⟩, rfl⟩
  induction a with
  | zero =>
    rw [embeddedPower, pow_zero, Submodule.one_eq_span, coordinateSpan]
    congr 1
    ext z
    constructor
    · intro hz
      have he : z = 1 := Set.mem_singleton_iff.mp hz
      exact ⟨∅, by simp, (exteriorBasis_empty b).trans he.symm⟩
    · rintro ⟨s, ⟨hs, _⟩, rfl⟩
      rw [Finset.card_eq_zero.mp hs, exteriorBasis_empty]
      exact Set.mem_singleton _
  | succ a ih =>
    rw [embeddedPower] at ih
    rw [embeddedPower, pow_succ, ih, h₁, coordinateSpan_mul]
    congr 1
    ext s
    constructor
    · rintro ⟨u, ⟨hu, huJ⟩, v, ⟨hv, hvJ⟩, huv, rfl⟩
      exact ⟨by rw [Finset.card_union_of_disjoint huv, hu, hv],
        by simpa only [Finset.coe_union] using Set.union_subset huJ hvJ⟩
    · rintro ⟨hs, hsJ⟩
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
      refine ⟨s.erase i, ⟨by rw [Finset.card_erase_of_mem hi, hs]; omega,
        fun k hk => hsJ (Finset.mem_of_mem_erase hk)⟩,
        {i}, ⟨Finset.card_singleton _, by simpa using hsJ hi⟩, ?_, ?_⟩
      · simp
      · rw [Finset.union_comm, Finset.singleton_union, Finset.insert_erase hi]

/-- The support filtration in the ambient exterior algebra, in degree `a + e`. -/
noncomputable def supportFiltration (U : Submodule K V) (a e : ℕ) :
    Submodule K (ExteriorAlgebra K V) :=
  embeddedPower U a * ⋀[K]^e V

theorem supportFiltration_le_degree (U : Submodule K V) (a e : ℕ) :
    supportFiltration U a e ≤ ⋀[K]^(a + e) V := by
  rw [supportFiltration, embeddedPower]
  change _ ≤ (LinearMap.range (ExteriorAlgebra.ι K : V →ₗ[K] _)) ^ (a + e)
  rw [pow_add]
  exact mul_le_mul' (pow_le_pow_left' (LinearMap.map_le_range) a) le_rfl

/-- The degree-`a+e` basis supports with at least `a` indices in the distinguished set. -/
theorem supportFiltration_coordinateSpan (b : Basis ι K V) (J : Set ι) (a e : ℕ) :
    supportFiltration (coordinateSpan b J) a e =
      coordinateSpan b.ExteriorAlgebra {s | s.card = a + e ∧ a ≤ supportCount s J} := by
  unfold supportCount
  classical
  have hall : coordinateSpan b Set.univ = ⊤ := by
    rw [coordinateSpan, Set.image_univ, Basis.span_eq]
  have he : (⋀[K]^e V) =
      coordinateSpan b.ExteriorAlgebra {s | s.card = e ∧ (↑s : Set ι) ⊆ (Set.univ : Set ι)} := by
    rw [← embeddedPower_coordinateSpan, hall, embeddedPower, Submodule.map_top]
  rw [supportFiltration, he, embeddedPower_coordinateSpan, coordinateSpan_mul]
  congr 1
  ext s
  constructor
  · rintro ⟨u, ⟨hu, huJ⟩, v, ⟨hv, _⟩, huv, rfl⟩
    refine ⟨by rw [Finset.card_union_of_disjoint huv, hu, hv], ?_⟩
    rw [← hu]
    exact Finset.card_le_card fun k hk => Finset.mem_filter.mpr
      ⟨Finset.mem_union_left _ hk, huJ hk⟩
  · rintro ⟨hs, ha⟩
    obtain ⟨u, hu, hua⟩ := Finset.exists_subset_card_eq ha
    have hsub : u ⊆ s := hu.trans (Finset.filter_subset _ _)
    refine ⟨u, ⟨hua, fun k hk => (Finset.mem_filter.mp (hu hk)).2⟩, s \ u,
      ⟨by rw [Finset.card_sdiff_of_subset hsub, hs, hua, Nat.add_sub_cancel_left],
        Set.subset_univ _⟩, Finset.disjoint_sdiff, ?_⟩
    rw [Finset.union_comm, Finset.sdiff_union_of_subset hsub]

variable {V' : Type*} [AddCommGroup V'] [Module K V']

theorem embeddedPower_map (f : V →ₗ[K] V') (U : Submodule K V) (a : ℕ) :
    (embeddedPower U a).map (ExteriorAlgebra.map f).toLinearMap = embeddedPower (U.map f) a := by
  rw [embeddedPower, embeddedPower, Submodule.map_pow, ← Submodule.map_comp,
    ← Submodule.map_comp, ExteriorAlgebra.map_comp_ι]

theorem finrank_embeddedPower [FiniteDimensional K V] (U : Submodule K V) (a : ℕ) :
    finrank K (embeddedPower U a) = (finrank K U).choose a := by
  rw [embeddedPower_eq_range, Submodule.finrank_map_subtype_eq,
    LinearMap.finrank_range_of_inj (map_injective_field Subtype.val_injective), finrank_eq]

theorem supportFiltration_map (f : V ≃ₗ[K] V') (U : Submodule K V) (a e : ℕ) :
    (supportFiltration U a e).map (ExteriorAlgebra.map f.toLinearMap).toLinearMap =
      supportFiltration (U.map f.toLinearMap) a e := by
  rw [supportFiltration, supportFiltration, Submodule.map_mul, embeddedPower_map]
  change _ * Submodule.map (ExteriorAlgebra.map f.toLinearMap).toLinearMap
    ((ExteriorAlgebra.ι K : V →ₗ[K] _).range ^ e) = _
  rw [Submodule.map_pow, ExteriorAlgebra.ι_range_map_map, f.range, Submodule.map_top]

private theorem card_filtered_sum_support {α β : Type*} [Fintype α] [Fintype β] (a d : ℕ) :
    Nat.card {s : Finset (α ⊕ β) // s.card = d ∧ a ≤ s.toLeft.card} =
      ∑ i ∈ Finset.Icc a d, (Fintype.card α).choose i * (Fintype.card β).choose (d - i) := by
  classical
  let block (i : ℕ) : Finset (Finset (α ⊕ β)) :=
    (((Finset.univ : Finset α).powersetCard i).product
      ((Finset.univ : Finset β).powersetCard (d - i))).map Finset.sumEquiv.symm.toEmbedding
  have hb (i : ℕ) (s : Finset (α ⊕ β)) : s ∈ block i ↔
      s.toLeft.card = i ∧ s.toRight.card = d - i := by
    dsimp only [block]
    rw [Finset.mem_map]
    constructor
    · rintro ⟨⟨u, v⟩, hm, h⟩
      have hs : u.disjSum v = s := h
      rw [← hs, Finset.toLeft_disjSum, Finset.toRight_disjSum]
      have hmem := Finset.mem_product.mp hm
      exact ⟨(Finset.mem_powersetCard.mp hmem.1).2, (Finset.mem_powersetCard.mp hmem.2).2⟩
    · rintro ⟨hl, hr⟩
      exact ⟨(s.toLeft, s.toRight), Finset.mem_product.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hl⟩,
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hr⟩⟩, Finset.toLeft_disjSum_toRight⟩
  have hd : (↑(Finset.Icc a d) : Set ℕ).PairwiseDisjoint block := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro s hi hj
    exact hij (((hb _ _).mp hi).1.symm.trans ((hb _ _).mp hj).1)
  let T := (Finset.Icc a d).biUnion block
  have hT : {s : Finset (α ⊕ β) | s.card = d ∧ a ≤ s.toLeft.card} = ↑T := by
    ext s
    change (_ ∧ _) ↔ s ∈ T
    rw [show T = (Finset.Icc a d).biUnion block from rfl, Finset.mem_biUnion]
    constructor
    · rintro ⟨hs, ha⟩
      have he := Finset.card_toLeft_add_card_toRight (u := s)
      exact ⟨_, Finset.mem_Icc.mpr ⟨ha, by omega⟩, (hb _ _).mpr ⟨rfl, by omega⟩⟩
    · rintro ⟨i, hi, hsi⟩
      have he := Finset.card_toLeft_add_card_toRight (u := s)
      obtain ⟨hl, hr⟩ := (hb _ _).mp hsi
      obtain ⟨hia, hid⟩ := Finset.mem_Icc.mp hi
      exact ⟨by omega, by omega⟩
  change Nat.card ↑{s : Finset (α ⊕ β) | s.card = d ∧ a ≤ s.toLeft.card} = _
  rw [hT]
  change Nat.card ↥T = _
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_biUnion hd]
  simp [block, Finset.card_powersetCard]

private theorem filter_range_inl {α β : Type*} (s : Finset (α ⊕ β)) :
    s.filter (· ∈ Set.range (@Sum.inl α β)) = s.toLeft.map Function.Embedding.inl := by
  classical
  ext k
  cases k <;> simp

/-- For a basis adapted to a direct sum, the distinguished support condition counts
the indices in the left summand. This statement allows arbitrary ordering of the sum basis. -/
theorem supportFiltration_prodBasis {α β : Type*} [LinearOrder (α ⊕ β)]
    (b : Basis (α ⊕ β) K V) (a e : ℕ) :
    supportFiltration (coordinateSpan b (Set.range Sum.inl)) a e =
      coordinateSpan b.ExteriorAlgebra {s | s.card = a + e ∧ a ≤ s.toLeft.card} := by
  rw [supportFiltration_coordinateSpan]
  simp only [supportCount, filter_range_inl, Finset.card_map]

theorem coordinateSpan_adaptedBasis {W : Submodule K V} (U : Submodule K V)
    (hW : IsCompl U W) {α β : Type*} (bU : Basis α K U) (bW : Basis β K W) :
    coordinateSpan ((bU.prod bW).map (U.prodEquivOfIsCompl W hW))
      (Set.range Sum.inl) = U := by
  rw [coordinateSpan, ← Set.range_comp]
  have h : ((bU.prod bW).map (U.prodEquivOfIsCompl W hW)) ∘ Sum.inl = U.subtype ∘ bU := by
    funext i
    simp [Basis.prod_apply, Submodule.coe_prodEquivOfIsCompl']
  rw [h, Set.range_comp, ← Submodule.map_span, Basis.span_eq,
    Submodule.map_top, Submodule.range_subtype]

/-- The dimension of the exterior support filtration, including impossible degrees. -/
theorem finrank_supportFiltration [FiniteDimensional K V] (U : Submodule K V) (a e : ℕ) :
    finrank K (supportFiltration U a e) =
      ∑ i ∈ Finset.Icc a (a + e),
        (finrank K U).choose i * (finrank K V - finrank K U).choose (a + e - i) := by
  classical
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl U
  let bU := finBasis K U
  let bW := finBasis K W
  let E := U.prodEquivOfIsCompl W hW
  let b := (bU.prod bW).map E
  let : LinearOrder (Fin (finrank K U) ⊕ Fin (finrank K W)) :=
    IsWellOrder.linearOrder WellOrderingRel
  have hU : coordinateSpan b (Set.range Sum.inl) = U :=
    coordinateSpan_adaptedBasis U hW bU bW
  rw [show supportFiltration U a e = supportFiltration (coordinateSpan b (Set.range Sum.inl)) a e
    from congrArg (fun p => supportFiltration p a e) hU.symm, supportFiltration_prodBasis]
  rw [finrank_coordinateSpan, ← Nat.card_eq_fintype_card]
  change Nat.card {s : Finset (_ ⊕ _) // s.card = a + e ∧ a ≤ s.toLeft.card} = _
  rw [card_filtered_sum_support]
  simp only [Fintype.card_fin]
  have hd := E.finrank_eq
  rw [Module.finrank_prod] at hd
  have he : finrank K W = finrank K V - finrank K U := by omega
  simp only [he]


/-- The part of a submodule in the specified exterior degree, as a submodule of
the homogeneous exterior power itself. -/
def gradedPart (q : ℕ) (P : Submodule K (ExteriorAlgebra K V)) :
    Submodule K (⋀[K]^q V) := P.comap (⋀[K]^q V).subtype

theorem map_gradedPart {q : ℕ} {P : Submodule K (ExteriorAlgebra K V)}
    (hP : P ≤ ⋀[K]^q V) : (gradedPart q P).map (⋀[K]^q V).subtype = P := by
  rw [gradedPart, Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hP]

theorem embeddedPower_le_degree (U : Submodule K V) (q : ℕ) :
    embeddedPower U q ≤ ⋀[K]^q V := by
  rw [embeddedPower_eq_range]
  exact (⋀[K]^q V).map_subtype_le _

/-- The homogeneous image of an included exterior power. Its input dimension determines
whether this is a radial line or a cofactor space. -/
noncomputable def powerPiece (U : Submodule K V) (q : ℕ) : Submodule K (⋀[K]^q V) :=
  gradedPart q (embeddedPower U q)

/-- Wedge the included degree-`k` power with an arbitrary vector.
For input dimension `k+1` this is the affine tangent space, and for
input dimension `k` it is a cone piece. -/
noncomputable def wedgePiece (U : Submodule K V) (k : ℕ) : Submodule K (⋀[K]^(k+1) V) :=
  gradedPart (k + 1) (supportFiltration U k 1)

theorem powerPiece_eq_range (U : Submodule K V) (q : ℕ) :
    powerPiece U q = (map q U.subtype).range := by
  rw [powerPiece, gradedPart, embeddedPower_eq_range, Submodule.comap_map_eq_of_injective
    (f := (⋀[K]^q V).subtype) Subtype.val_injective]

theorem finrank_powerPiece [FiniteDimensional K V] (U : Submodule K V) (q : ℕ) :
    finrank K (powerPiece U q) = (finrank K U).choose q := by
  rw [← Submodule.finrank_map_subtype_eq, powerPiece, map_gradedPart
    (embeddedPower_le_degree U q), finrank_embeddedPower]

theorem embeddedPower_eq_bot_of_finrank_lt [FiniteDimensional K V]
    (U : Submodule K V) {q : ℕ} (h : finrank K U < q) : embeddedPower U q = ⊥ := by
  have hz := finrank_powerPiece U q
  rw [Nat.choose_eq_zero_of_lt h] at hz
  have he := map_gradedPart (embeddedPower_le_degree U q)
  change (powerPiece U q).map _ = _ at he
  rw [← he, Submodule.finrank_eq_zero.mp hz, Submodule.map_bot]

theorem finrank_wedgePiece [FiniteDimensional K V] (U : Submodule K V) (k : ℕ) :
    finrank K (wedgePiece U k) =
      (finrank K U).choose k * (finrank K V - finrank K U) +
      (finrank K U).choose (k + 1) := by
  have hi : Finset.Icc k (k + 1) = {k, k + 1} := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [← Submodule.finrank_map_subtype_eq, wedgePiece, map_gradedPart
    (supportFiltration_le_degree U k 1), finrank_supportFiltration, hi,
    Finset.sum_insert (by simp), Finset.sum_singleton]
  simp

theorem finrank_tangent [FiniteDimensional K V] (U : Submodule K V) {k : ℕ}
    (h : finrank K U = k + 1) :
    finrank K (wedgePiece U k) = 1 + (k+1) * (finrank K V - (k+1)) := by
  rw [finrank_wedgePiece, h, Nat.choose_succ_self_right, Nat.choose_self, add_comm]

theorem finrank_cone [FiniteDimensional K V] (U : Submodule K V) {k : ℕ}
    (h : finrank K U = k) :
    finrank K (wedgePiece U k) = finrank K V - k := by
  rw [finrank_wedgePiece, h, Nat.choose_self, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k)]
  simp

theorem finrank_radial [FiniteDimensional K V] (U : Submodule K V) {q : ℕ}
    (h : finrank K U = q) : finrank K (powerPiece U q) = 1 := by
  rw [finrank_powerPiece, h, Nat.choose_self]

theorem finrank_cofactor [FiniteDimensional K V] (U : Submodule K V) {q : ℕ}
    (h : finrank K U = q + 1) : finrank K (powerPiece U q) = q + 1 := by
  rw [finrank_powerPiece, h, Nat.choose_succ_self_right]

/-- The coordinate of a frame wedge in the ordered exterior basis is the corresponding
minor. Applying this to an updated frame gives the same formula for a replacement wedge. -/
theorem repr_ιMulti_eq_det (b : Basis ι K V) {q : ℕ} (v : Fin q → V)
    (s : powersetCard ι q) :
    (b.exteriorPower q).repr (ιMulti K q v) s =
      (Matrix.of fun i j : Fin q => b.coord (ofFinEmbEquiv.symm s j) (v i)).det := by
  rw [basis_repr_apply, ιMultiDual_apply_ιMulti]

/-- The support filtration as a coordinate subspace inside the homogeneous
exterior power. The index set itself can be used to construct a basis. -/
theorem graded_supportFiltration_coordinateSpan
    (b : Basis ι K V) (J : Set ι) (a e : ℕ) :
    gradedPart (a+e) (supportFiltration (coordinateSpan b J) a e) =
      coordinateSpan (b.exteriorPower (a+e))
        {s | a ≤ supportCount s.val J} := by
  apply Submodule.map_injective_of_injective (f := (⋀[K]^(a+e) V).subtype)
    Subtype.val_injective
  rw [map_gradedPart (supportFiltration_le_degree _ _ _), supportFiltration_coordinateSpan,
    coordinateSpan, coordinateSpan, Submodule.map_span, Set.image_image]
  congr 1
  ext z
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨⟨s, hs.1⟩, hs.2, (ExteriorAlgebra.basis_eq_coe_basis b ⟨s, hs.1⟩).symm⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, ⟨s.property, hs⟩, ExteriorAlgebra.basis_eq_coe_basis b s⟩

/-- The restricted coordinate vectors form a basis of their coordinate span. -/
noncomputable def coordinateSpanBasis {ι' V' : Type*} [AddCommGroup V'] [Module K V']
    (b : Basis ι' K V') (P : Set ι') : Basis P K (coordinateSpan b P) := by
  have h : Set.range (fun i : P => b i.val) = b '' P := Set.range_domRestrict b P
  exact (Basis.span (b.linearIndependent.comp (Subtype.val : P → ι') Subtype.val_injective)).map
    (LinearEquiv.ofEq _ _ (congrArg (Submodule.span K) h))

/-- For an adapted basis, the degree-`k+1` wedge piece has a basis indexed by
the supports containing at least `k` inside indices. -/
noncomputable def wedgePieceBasis (b : Basis ι K V) (J : Set ι) (k : ℕ) :
    Basis {s : powersetCard ι (k+1) | k ≤ supportCount s.val J} K
      (wedgePiece (coordinateSpan b J) k) :=
  (coordinateSpanBasis (b.exteriorPower (k+1)) _).map
    (LinearEquiv.ofEq _ _ (graded_supportFiltration_coordinateSpan b J k 1).symm)

/-- The filtration indexed by total degree and threshold. An impossible
threshold is the zero subspace. -/
noncomputable def degreeFiltration (U : Submodule K V) (q a : ℕ) :
    Submodule K (⋀[K]^q V) :=
  if a ≤ q then gradedPart q (supportFiltration U a (q-a)) else ⊥

theorem degreeFiltration_coordinateSpan (b : Basis ι K V) (J : Set ι) (q a : ℕ) :
    degreeFiltration (coordinateSpan b J) q a =
      coordinateSpan (b.exteriorPower q) {s | a ≤ supportCount s.val J} := by
  by_cases h : a ≤ q
  · rw [degreeFiltration, ite_eq_left h]
    have he : a + (q-a) = q := by omega
    generalize q-a = e at he ⊢
    subst q
    exact graded_supportFiltration_coordinateSpan b J a e
  · have he : {s : powersetCard ι q | a ≤ supportCount s.val J} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro s hs
      have hm := Finset.card_filter_le (s := (s : Finset ι)) (· ∈ J)
      rw [s.property] at hm
      exact h (hs.trans hm)
    rw [degreeFiltration, ite_eq_right h, he, coordinateSpan, Set.image_empty, Submodule.span_empty]

end

end exteriorPower
