module

public import BDdGLeanFormalization.ExteriorFiltration
public import BDdGLeanFormalization.ExteriorMultiplication
public import BDdGLeanFormalization.GraphTransfer
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Product
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Exterior powers of a hyperplane and one extra coordinate

The extra vector is wedged on the right throughout.
-/

open Module
open scoped Classical Pointwise TensorProduct

namespace exteriorPower.Hyperplane

@[expose] public section

variable {K H : Type*} [Field K] [AddCommGroup H] [Module K H]

/-- Inclusion of the hyperplane into the ambient exterior algebra. -/
noncomputable def includeAlgebra : ExteriorAlgebra K H →ₐ[K] ExteriorAlgebra K (H × K) :=
  ExteriorAlgebra.map (LinearMap.inl K H K)

/-- A vector viewed in degree one. -/
noncomputable def degreeOne {V : Type*} [AddCommGroup V] [Module K V] (v : V) : ⋀[K]^1 V :=
  ιMulti K 1 (fun _ => v)

@[simp] theorem coe_degreeOne {V : Type*} [AddCommGroup V] [Module K V] (v : V) :
    (degreeOne (K := K) v : ExteriorAlgebra K V) = ExteriorAlgebra.ι K v := by
  change ExteriorAlgebra.ιMulti K 1 (fun _ => v) = _
  rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one]

/-- In degree `k+1` join the included left block and the right block wedged with
the extra coordinate. -/
noncomputable def join (k : ℕ) :
    (⋀[K]^(k+1) H) × (⋀[K]^k H) →ₗ[K] ⋀[K]^(k+1) (H × K) :=
  (map (k+1) (LinearMap.inl K H K)).coprod
    (((wedge K (H × K) k 1).flip (degreeOne (0, 1))).comp (map k (LinearMap.inl K H K)))

theorem coe_join (k : ℕ) (l : ⋀[K]^(k+1) H) (r : ⋀[K]^k H) :
    (join k (l, r) : ExteriorAlgebra K (H × K)) =
      includeAlgebra (l : ExteriorAlgebra K H) +
        includeAlgebra (r : ExteriorAlgebra K H) * ExteriorAlgebra.ι K (0, 1) := by
  simp [join, includeAlgebra, wedge, DirectSum.gMulLHom_apply_apply, SetLike.coe_gMul, coe_map]

theorem join_injective (k : ℕ) : Function.Injective (join (K := K) (H := H) k) := by
  let b := (Basis.singleton Unit K).ExteriorAlgebra
  let T := ExteriorAlgebra.prodEquivTensor K H K
  let G := GradedTensorProduct.of K (fun d => ⋀[K]^d H) (fun d => ⋀[K]^d K)
  let E := T.toLinearEquiv ≪≫ₗ G.symm ≪≫ₗ
    TensorProduct.equivFinsuppOfBasisRight (M := ExteriorAlgebra K H) b
  have hempty : b ∅ = 1 := exteriorBasis_empty (Basis.singleton Unit K)
  have hsingle : b {()} = ExteriorAlgebra.ι K (1 : K) := by
    rw [exteriorBasis_singleton, Basis.singleton_apply]
  have hc (l : ⋀[K]^(k+1) H) (r : ⋀[K]^k H) (s : Finset Unit) :
      E (join k (l, r) : ExteriorAlgebra K (H × K)) s =
        b.repr (b ∅) s • (l : ExteriorAlgebra K H) +
          b.repr (b {()}) s • (r : ExteriorAlgebra K H) := by
    have hl : T.symm ((l : ExteriorAlgebra K H) ᵍ⊗ₜ[K] b ∅) = includeAlgebra l := by
      rw [ExteriorAlgebra.prodEquivTensor_symm_tmul, hempty, map_one, mul_one]
      rfl
    have hr : T.symm ((r : ExteriorAlgebra K H) ᵍ⊗ₜ[K] b {()}) =
        includeAlgebra r * ExteriorAlgebra.ι K (0, 1) := by
      rw [ExteriorAlgebra.prodEquivTensor_symm_tmul, hsingle]
      change includeAlgebra r * ExteriorAlgebra.map (LinearMap.inr K H K) (ExteriorAlgebra.ι K 1) = _
      rw [ExteriorAlgebra.map_apply_ι]
      rfl
    rw [coe_join, ← hl, ← hr]
    simp only [E, LinearEquiv.trans_apply, AlgEquiv.toLinearEquiv_apply, map_add,
      AlgEquiv.apply_symm_apply, Finsupp.add_apply]
    change (TensorProduct.equivFinsuppOfBasisRight b)
        (G.symm (G ((l : ExteriorAlgebra K H) ⊗ₜ[K] b ∅))) s + _ = _
    rw [LinearEquiv.symm_apply_apply]
    change _ + (TensorProduct.equivFinsuppOfBasisRight b)
        (G.symm (G ((r : ExteriorAlgebra K H) ⊗ₜ[K] b {()}))) s = _
    rw [LinearEquiv.symm_apply_apply, TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply,
      TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply]
  rintro ⟨l, r⟩ ⟨l', r'⟩ h
  apply Prod.ext
  · apply Subtype.ext
    have h₀ := congrArg (fun z : ⋀[K]^(k+1) (H × K) => E z.val ∅) h
    simpa [hc] using h₀
  · apply Subtype.ext
    have h₁ := congrArg (fun z : ⋀[K]^(k+1) (H × K) => E z.val {()}) h
    simpa [hc] using h₁

/-- The e-last decomposition of the homogeneous exterior power. -/
noncomputable def decomposition [FiniteDimensional K H] (k : ℕ) :
    ((⋀[K]^(k+1) H) × (⋀[K]^k H)) ≃ₗ[K] ⋀[K]^(k+1) (H × K) :=
  LinearEquiv.ofBijective (join (K := K) (H := H) k) ⟨join_injective k, by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := join (K := K) (H := H) k) _).mp
      (join_injective k)
    rw [Module.finrank_prod, finrank_eq, finrank_eq, finrank_eq, Module.finrank_prod,
      Module.finrank_self, Nat.choose_succ_succ, add_comm]⟩

/-- The degree-one subspace spanned by a fixed vector of the exterior algebra. -/
noncomputable def vectorLine {V : Type*} [AddCommGroup V] [Module K V] (v : V) :
    Submodule K (ExteriorAlgebra K V) :=
  Submodule.span K {ExteriorAlgebra.ι K v}

private theorem vectorLine_sq {V : Type*} [AddCommGroup V] [Module K V] (v : V) :
    vectorLine (K := K) v * vectorLine v = ⊥ := by
  rw [vectorLine, Submodule.span_mul_span, Set.singleton_mul_singleton,
    ExteriorAlgebra.ι_sq_zero, Submodule.span_zero_singleton]

private theorem vectorLine_comm {V : Type*} [AddCommGroup V] [Module K V]
    (U : Submodule K V) (v : V) :
    Commute (U.map (ExteriorAlgebra.ι K)) (vectorLine v) := by
  have hline : vectorLine (K := K) v = (K ∙ v).map (ExteriorAlgebra.ι K) := by
    rw [Submodule.map_span, Set.image_singleton, vectorLine]
  have h {x y : V} : ExteriorAlgebra.ι K x * ExteriorAlgebra.ι K y =
      -(ExteriorAlgebra.ι K y * ExteriorAlgebra.ι K x) :=
    eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap x y)
  rw [hline]
  apply le_antisymm
  · rw [Submodule.mul_le]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [h]
    exact Submodule.neg_mem _ (Submodule.mul_mem_mul ⟨y, hy, rfl⟩ ⟨x, hx, rfl⟩)
  · rw [Submodule.mul_le]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [h]
    exact Submodule.neg_mem _ (Submodule.mul_mem_mul ⟨y, hy, rfl⟩ ⟨x, hx, rfl⟩)

private theorem pow_sup_vectorLine {V : Type*} [AddCommGroup V] [Module K V]
    (U : Submodule K V) (v : V) (k : ℕ) :
    (U.map (ExteriorAlgebra.ι K) ⊔ vectorLine v) ^ (k+1) =
      (U.map (ExteriorAlgebra.ι K)) ^ (k+1) ⊔ (U.map (ExteriorAlgebra.ι K)) ^ k * vectorLine v := by
  let P := U.map (ExteriorAlgebra.ι K)
  let L := vectorLine (K := K) v
  have hc : L * P = P * L := (vectorLine_comm U v).eq.symm
  have hz : L * L = ⊥ := vectorLine_sq v
  change (P ⊔ L) ^ (k+1) = P ^ (k+1) ⊔ P ^ k * L
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (P ⊔ L), ih, Submodule.sup_mul, Submodule.mul_sup, Submodule.mul_sup,
      mul_assoc (P ^ k) L P, hc, ← mul_assoc (P ^ k) P L, ← pow_succ,
      mul_assoc (P ^ k) L L, hz, Submodule.mul_bot, sup_bot_eq, sup_assoc, ← pow_succ P k, sup_idem]

private theorem degreeOne_split (u : H) :
    (⋀[K]^1 (H × K)) =
      (⋀[K]^1 H).map includeAlgebra.toLinearMap ⊔ vectorLine (u, (1 : K)) := by
  let f := LinearMap.inl K H K
  have he : (⊤ : Submodule K (H × K)) = LinearMap.range f ⊔ K ∙ (u, (1 : K)) := by
    symm
    apply top_unique
    rintro ⟨x, a⟩ _
    refine Submodule.mem_sup.mpr ⟨(x - a • u, 0), ⟨x - a • u, rfl⟩,
      a • (u, 1), Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)), ?_⟩
    ext <;> simp
  change (ExteriorAlgebra.ι K : H × K →ₗ[K] _).range ^ 1 = _
  rw [pow_one, show (⋀[K]^1 H) = (ExteriorAlgebra.ι K : H →ₗ[K] _).range from pow_one _,
    show includeAlgebra.toLinearMap = (ExteriorAlgebra.map f).toLinearMap from rfl,
    ExteriorAlgebra.ι_range_map_map, LinearMap.range_eq_map, he, Submodule.map_sup,
    Submodule.map_span, Set.image_singleton, vectorLine]

/-- The linear map which wedges on the right with the specified degree-one vector. -/
noncomputable def wedgeRight {V : Type*} [AddCommGroup V] [Module K V] (k : ℕ) (v : V) :
    (⋀[K]^k V) →ₗ[K] ⋀[K]^(k+1) V := (wedge K V k 1).flip (degreeOne v)

@[simp] theorem coe_wedgeRight {V : Type*} [AddCommGroup V] [Module K V]
    (k : ℕ) (v : V) (x : ⋀[K]^k V) :
    (wedgeRight k v x : ExteriorAlgebra K V) = (x : ExteriorAlgebra K V) * ExteriorAlgebra.ι K v := by
  simp [wedgeRight, wedge, DirectSum.gMulLHom_apply_apply, SetLike.coe_gMul]

/-- A subspace of the ambient vector space obtained by adjoining a vector with
extra coordinate one to an included hyperplane subspace. -/
def outside (W : Submodule K H) (u : H) : Submodule K (H × K) :=
  W.map (LinearMap.inl K H K) ⊔ K ∙ (u, (1 : K))

/-- Every subspace with a nonzero last coordinate has a graph-plane
presentation over its intersection with the hyperplane. -/
theorem exists_eq_outside (U : Submodule K (H × K))
    (hU : ¬ U ≤ (LinearMap.inl K H K).range) :
    ∃ u : H, U = outside (U.comap (LinearMap.inl K H K)) u := by
  obtain ⟨⟨x, a⟩, hx, ha⟩ := IsConcreteLE.not_le_iff_exists.mp hU
  have ha' : a ≠ 0 := by
    intro h
    exact ha ⟨x, by simp [h]⟩
  let u := a⁻¹ • x
  have hu : (u, (1 : K)) ∈ U := by
    have he : a⁻¹ • (x, a) = (u, (1 : K)) := by
      apply Prod.ext
      · rfl
      · exact inv_mul_cancel₀ ha'
    exact he ▸ U.smul_mem _ hx
  refine ⟨u, le_antisymm ?_ ?_⟩
  · rintro ⟨y, b⟩ hy
    have hz : (LinearMap.inl K H K) (y - b • u) = (y, b) - b • (u, (1 : K)) := by
      ext <;> simp
    have hw : y - b • u ∈ U.comap (LinearMap.inl K H K) := by
      change (LinearMap.inl K H K) (y - b • u) ∈ U
      rw [hz]
      exact U.sub_mem hy (U.smul_mem _ hu)
    refine Submodule.mem_sup.mpr ⟨_, Submodule.mem_map_of_mem hw, b • (u, 1),
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)), ?_⟩
    rw [hz, sub_add_cancel]
  · exact sup_le (Submodule.map_comap_le _ _) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu))

/-- Adjoining the extra vector increases the dimension by one. -/
theorem finrank_outside [FiniteDimensional K H] (W : Submodule K H) (u : H) :
    finrank K (outside W u) = finrank K W + 1 := by
  have hu : (u, (1 : K)) ∉ W.map (LinearMap.inl K H K) := by
    rintro ⟨x, _, hx⟩
    exact one_ne_zero (congrArg Prod.snd hx).symm
  rw [outside, Submodule.finrank_sup_span_singleton hu]
  rw [(Submodule.equivMapOfInjective (LinearMap.inl K H K) LinearMap.inl_injective W).finrank_eq]

private theorem outside_map_ι (W : Submodule K H) (u : H) :
    (outside W u).map (ExteriorAlgebra.ι K) =
      (W.map (LinearMap.inl K H K)).map (ExteriorAlgebra.ι K) ⊔ vectorLine (u, (1 : K)) := by
  rw [outside, Submodule.map_sup, Submodule.map_span, Set.image_singleton, vectorLine]

private theorem embeddedPower_outside (W : Submodule K H) (u : H) (k : ℕ) :
    embeddedPower (outside W u) (k+1) =
      (embeddedPower W (k+1)).map includeAlgebra.toLinearMap ⊔
        (embeddedPower W k).map includeAlgebra.toLinearMap * vectorLine (u, (1 : K)) := by
  rw [includeAlgebra, embeddedPower_map, embeddedPower_map]
  unfold embeddedPower
  rw [outside_map_ι, pow_sup_vectorLine]

private theorem included_power_le_filtration (W : Submodule K H) (k : ℕ) :
    embeddedPower W (k+1) ≤ supportFiltration W k 1 := by
  rw [embeddedPower, supportFiltration, embeddedPower, pow_succ]
  change _ ≤ _ * (ExteriorAlgebra.ι K : H →ₗ[K] _).range ^ 1
  rw [pow_one]
  exact Submodule.smul_mono le_rfl (by rw [← Submodule.map_top]; exact Submodule.map_mono le_top)

private theorem supportFiltration_inside (W : Submodule K H) (k : ℕ) :
    supportFiltration (W.map (LinearMap.inl K H K)) k 1 =
      (supportFiltration W k 1).map includeAlgebra.toLinearMap ⊔
        (embeddedPower W k).map includeAlgebra.toLinearMap * vectorLine (0, (1 : K)) := by
  rw [supportFiltration, degreeOne_split (0 : H), Submodule.mul_sup, supportFiltration,
    Submodule.map_mul, show includeAlgebra.toLinearMap =
      (ExteriorAlgebra.map (LinearMap.inl K H K)).toLinearMap from rfl, embeddedPower_map]

private theorem supportFiltration_outside (W : Submodule K H) (u : H) (k : ℕ) :
    supportFiltration (outside W u) (k+1) 1 =
      (supportFiltration W (k+1) 1).map includeAlgebra.toLinearMap ⊔
        (supportFiltration W k 1).map includeAlgebra.toLinearMap * vectorLine (u, (1 : K)) := by
  let P := (embeddedPower W (k+1)).map includeAlgebra.toLinearMap
  let Q := (embeddedPower W k).map includeAlgebra.toLinearMap
  let E := (⋀[K]^1 H).map includeAlgebra.toLinearMap
  let L := vectorLine (K := K) (u, (1 : K))
  have he : E = (LinearMap.inl K H K).range.map (ExteriorAlgebra.ι K) := by
    change ((ExteriorAlgebra.ι K : H →ₗ[K] _).range ^ 1).map
        (ExteriorAlgebra.map (LinearMap.inl K H K)).toLinearMap = _
    rw [pow_one, ExteriorAlgebra.ι_range_map_map]
  have hc : L * E = E * L := by
    rw [he]
    exact (vectorLine_comm _ _).eq.symm
  have hle : P ≤ Q * E := by
    change _ ≤ (embeddedPower W k).map includeAlgebra.toLinearMap *
      (⋀[K]^1 H).map includeAlgebra.toLinearMap
    rw [← Submodule.map_mul]
    exact Submodule.map_mono (included_power_le_filtration W k)
  have hz : L * L = ⊥ := vectorLine_sq _
  rw [supportFiltration, embeddedPower_outside, degreeOne_split u, supportFiltration,
    supportFiltration, Submodule.map_mul, Submodule.map_mul]
  change (P ⊔ Q * L) * (E ⊔ L) = P * E ⊔ Q * E * L
  rw [Submodule.sup_mul, Submodule.mul_sup, Submodule.mul_sup, mul_assoc Q L E, hc,
    ← mul_assoc Q E L, mul_assoc Q L L, hz, Submodule.mul_bot, sup_bot_eq, sup_assoc,
    show P * L ⊔ Q * E * L = Q * E * L from sup_eq_right.mpr (Submodule.smul_mono hle le_rfl)]

/-- In e-last coordinates, a wedge on the right with `(u,1)` is the graph of
wedging with `u` on the right. This comparison includes any left background. -/
theorem map_graphSum_join (k : ℕ) (L : Submodule K (⋀[K]^(k+1) H))
    (R : Submodule K (⋀[K]^k H)) (u : H) :
    ((GraphTransfer.graphSum (X := R) L R.subtype ((wedgeRight (K := K) k u).domRestrict R)).map (join k)).map
        (⋀[K]^(k+1) (H × K)).subtype =
      (L.map (⋀[K]^(k+1) H).subtype).map includeAlgebra.toLinearMap ⊔
        (R.map (⋀[K]^k H).subtype).map includeAlgebra.toLinearMap * vectorLine (u, (1 : K)) := by
  rw [GraphTransfer.graphSum, ← Submodule.map_comp, Submodule.map_sup,
    ← Submodule.map_comp, LinearMap.range_eq_map, ← Submodule.map_comp, ← LinearMap.range_eq_map,
    ← Submodule.map_comp]
  congr 1
  · congr 1
    ext x
    simp [coe_join, LinearMap.inl]
  · ext z
    rw [LinearMap.mem_range]
    change _ ↔ z ∈ _ * Submodule.span K {_}
    rw [Submodule.mem_mul_span_singleton]
    have hf (x : R) :
        ((⋀[K]^(k+1) (H × K)).subtype.comp ((join k).comp
          (((wedgeRight (K := K) k u).domRestrict R).prod R.subtype))) x =
        includeAlgebra (x.val : ExteriorAlgebra K H) * ExteriorAlgebra.ι K (u, (1 : K)) := by
      change (join k (wedgeRight k u x.val, x.val) : ExteriorAlgebra K (H × K)) = _
      rw [coe_join, coe_wedgeRight, map_mul, ← mul_add]
      congr 1
      rw [includeAlgebra, ExteriorAlgebra.map_apply_ι, ← map_add]
      congr 1
      ext <;> simp [LinearMap.inl]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨includeAlgebra x.val, ⟨x.val, ⟨x.val, x.property, rfl⟩, rfl⟩, (hf x).symm⟩
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      exact ⟨⟨x, hx⟩, hf ⟨x, hx⟩⟩

private theorem map_graphSum_join_zero (k : ℕ) (L : Submodule K (⋀[K]^(k+1) H))
    (R : Submodule K (⋀[K]^k H)) :
    (GraphTransfer.graphSum (X := R) L R.subtype 0).map (join k) =
      (GraphTransfer.graphSum (X := R) L R.subtype ((wedgeRight (K := K) k (0 : H)).domRestrict R)).map (join k) := by
  have hz : wedgeRight (K := K) k (0 : H) = 0 := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    simp
  rw [hz]
  rfl

/-- Inside tangent and cone pieces split into a wedge piece and a power piece. -/
theorem wedgePiece_inside (W : Submodule K H) (k : ℕ) :
    wedgePiece (W.map (LinearMap.inl K H K)) k =
      (GraphTransfer.graphSum (X := powerPiece W k) (wedgePiece W k) (powerPiece W k).subtype 0).map (join k) := by
  apply Submodule.map_injective_of_injective (f := (⋀[K]^(k+1) (H × K)).subtype)
    Subtype.val_injective
  rw [map_graphSum_join_zero, map_graphSum_join]
  simp only [wedgePiece, powerPiece, map_gradedPart (supportFiltration_le_degree _ _ _),
    map_gradedPart (embeddedPower_le_degree _ _)]
  exact supportFiltration_inside W k

/-- Outside tangent and cone pieces split into a left wedge piece and a moving
graph on a smaller wedge piece. -/
theorem wedgePiece_outside (W : Submodule K H) (u : H) (k : ℕ) :
    wedgePiece (outside W u) (k+1) =
      (GraphTransfer.graphSum (X := wedgePiece W k) (wedgePiece W (k+1)) (wedgePiece W k).subtype
        ((wedgeRight (K := K) (k+1) u).domRestrict (wedgePiece W k))).map (join (k+1)) := by
  apply Submodule.map_injective_of_injective (f := (⋀[K]^(k+1+1) (H × K)).subtype)
    Subtype.val_injective
  rw [map_graphSum_join]
  simp only [wedgePiece, map_gradedPart (supportFiltration_le_degree _ _ _)]
  exact supportFiltration_outside W u k

/-- An outside cofactor or radial power splits into an inside power and a graph
on the preceding power. -/
theorem powerPiece_outside (W : Submodule K H) (u : H) (k : ℕ) :
    powerPiece (outside W u) (k+1) =
      (GraphTransfer.graphSum (X := powerPiece W k) (powerPiece W (k+1)) (powerPiece W k).subtype
        ((wedgeRight (K := K) k u).domRestrict (powerPiece W k))).map (join k) := by
  apply Submodule.map_injective_of_injective (f := (⋀[K]^(k+1) (H × K)).subtype)
    Subtype.val_injective
  rw [map_graphSum_join]
  simp only [powerPiece, map_gradedPart (embeddedPower_le_degree _ _)]
  exact embeddedPower_outside W u k

/-- An inside cofactor or radial power has only a left component. -/
theorem powerPiece_inside (W : Submodule K H) (k : ℕ) :
    powerPiece (W.map (LinearMap.inl K H K)) (k+1) =
      ((powerPiece W (k+1)).map (LinearMap.inl K _ (⋀[K]^k H))).map (join k) := by
  apply Submodule.map_injective_of_injective (f := (⋀[K]^(k+1) (H × K)).subtype)
    Subtype.val_injective
  rw [powerPiece, map_gradedPart (embeddedPower_le_degree _ _), ← embeddedPower_map,
    ← map_gradedPart (embeddedPower_le_degree W (k+1))]
  simp only [← Submodule.map_comp]
  congr 1
  ext x
  simp [coe_join, includeAlgebra]

/-- The right wedge by zero is the zero map. -/
@[simp] theorem wedgeRight_zero (k : ℕ) : wedgeRight (K := K) k (0 : H) = 0 := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  simp

/-- The left block of an outside cone vanishes when its hyperplane subspace
has dimension less than the required exterior degree. -/
theorem wedgePiece_outside_of_finrank_lt [FiniteDimensional K H]
    (W : Submodule K H) (u : H) (k : ℕ) (h : finrank K W < k+1) :
    wedgePiece (outside W u) (k+1) =
      (GraphTransfer.graphSum (X := wedgePiece W k) ⊥ (wedgePiece W k).subtype
        ((wedgeRight (K := K) (k+1) u).domRestrict (wedgePiece W k))).map (join (k+1)) := by
  rw [wedgePiece_outside]
  have hz : wedgePiece W (k+1) = ⊥ := by
    rw [wedgePiece, supportFiltration, embeddedPower_eq_bot_of_finrank_lt W h, Submodule.bot_mul]
    exact LinearMap.ker_eq_bot.mpr Subtype.val_injective
  rw [hz]

/-- The left block of an outside radial line vanishes. -/
theorem powerPiece_outside_of_finrank_lt [FiniteDimensional K H]
    (W : Submodule K H) (u : H) (k : ℕ) (h : finrank K W < k+1) :
    powerPiece (outside W u) (k+1) =
      (GraphTransfer.graphSum (X := powerPiece W k) ⊥ (powerPiece W k).subtype
        ((wedgeRight (K := K) k u).domRestrict (powerPiece W k))).map (join k) := by
  rw [powerPiece_outside]
  have hz : powerPiece W (k+1) = ⊥ := by
    rw [powerPiece, embeddedPower_eq_bot_of_finrank_lt W h]
    exact LinearMap.ker_eq_bot.mpr Subtype.val_injective
  rw [hz]

/-- Exact transfer formula for a sum of pieces expressed in the hyperplane
coordinates. The right maps are the inclusions of the actual right subspaces. -/
theorem finrank_iSup_graphPieces [FiniteDimensional K H] {I : Type*} [DecidableEq I]
    (k : ℕ) (L : I → Submodule K (⋀[K]^(k+1) H))
    (R : I → Submodule K (⋀[K]^k H)) (u : I → H) :
    let A := DFinsupp.lsum ℕ (fun i => (R i).subtype)
    let B := DFinsupp.lsum ℕ (fun i => (wedgeRight (K := K) k (u i)).domRestrict (R i))
    finrank K ↥(⨆ i, (GraphTransfer.graphSum (X := R i) (L i) (R i).subtype
      ((wedgeRight (K := K) k (u i)).domRestrict (R i))).map (join k)) =
      finrank K A.range + finrank K (GraphTransfer.leftPart (X := Π₀ i, R i) (⨆ i, L i) A B) := by
  dsimp only
  rw [← Submodule.map_iSup,
    ← (Submodule.equivMapOfInjective _ (join_injective k) _).finrank_eq,
    ← GraphTransfer.finrank_graphSum, GraphTransfer.graphSum_lsum]
  apply congrArg (fun P : Submodule K ((⋀[K]^(k+1) H) × (⋀[K]^k H)) => finrank K P)
  simp_rw [GraphTransfer.graphSum]
  rw [iSup_sup_eq, Submodule.map_iSup]

/-- Exact rank of a configuration of inside and moving outside tangents.
Each projected piece contributes its actual right subspace to the relation map. -/
theorem finrank_tangent_configuration [FiniteDimensional K H]
    {I J : Type*} [DecidableEq (I ⊕ J)] (k : ℕ)
    (U : I → Submodule K H) (W : J → Submodule K H) (u : J → H) :
    let L := Sum.elim (fun i => wedgePiece (U i) (k+1)) (fun j => wedgePiece (W j) (k+1))
    let R := Sum.elim (fun i => powerPiece (U i) (k+1)) (fun j => wedgePiece (W j) k)
    let m := Sum.elim (fun _ : I => (0 : H)) u
    let A := DFinsupp.lsum ℕ (fun i => (R i).subtype)
    let B := DFinsupp.lsum ℕ (fun i => (wedgeRight (K := K) (k+1) (m i)).domRestrict (R i))
    finrank K ↥(⨆ i : I ⊕ J, Sum.elim
      (fun i => wedgePiece ((U i).map (LinearMap.inl K H K)) (k+1))
      (fun j => wedgePiece (outside (W j) (u j)) (k+1)) i) =
      finrank K A.range + finrank K (GraphTransfer.leftPart (X := Π₀ i, R i) (⨆ i, L i) A B) := by
  intro L R m A B
  have h := finrank_iSup_graphPieces (K := K) (k+1) L R m
  refine Eq.trans ?_ h
  apply congrArg (fun P : Submodule K (⋀[K]^(k+1+1) (H × K)) => finrank K P)
  apply iSup_congr
  intro i
  cases i with
  | inl i =>
      exact (wedgePiece_inside (U i) (k+1)).trans (map_graphSum_join_zero _ _ _)
  | inr j =>
      exact wedgePiece_outside (W j) (u j) k

end

end exteriorPower.Hyperplane
