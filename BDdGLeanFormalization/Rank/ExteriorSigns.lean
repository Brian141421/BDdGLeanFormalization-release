module

public import BDdGLeanFormalization.Rank.GraphMatrix
public import BDdGLeanFormalization.Rank.CharacterBlocks

/-! # Diagonal actions in exterior coordinates and on the graph chart -/

open Module Set Set.powersetCard exteriorPower

namespace RankCertificate

@[expose] public section

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A diagonal linear map on the original space acts on an exterior monomial
by the product of its diagonal entries along that support. -/
theorem exterior_map_basis_diagonal [LinearOrder ι] (b : Basis ι K V)
    (f : V →ₗ[K] V) (a : ι → K) (ha : ∀ i, f (b i) = a i • b i) {k : ℕ}
    (s : powersetCard ι k) :
    exteriorPower.map k f (b.exteriorPower k s) =
      (∏ j : Fin k, a (ofFinEmbEquiv.symm s j)) • b.exteriorPower k s := by
  simp only [exteriorPower.basis_apply, exteriorPower.ιMulti_family, map_apply_ιMulti]
  change ιMulti K k (fun j => f (b (ofFinEmbEquiv.symm s j))) = _
  simp_rw [ha]
  exact (ιMulti K k).map_smul_univ _ _

/-- A sign computed from the parity of the bits of the selected basis vectors. -/
def exteriorWeight {β : Type*} [LinearOrder ι] {k : ℕ} (w : ι → β → Bool)
    (s : powersetCard ι k) (t : β) : Bool :=
  decide ((Finset.univ.filter (fun j : Fin k => w (ofFinEmbEquiv.symm s j) t)).card % 2 = 1)

theorem bitSign_basis [DecidableEq ι] {β : Type*} (w : ι → β → Bool) (t : β) (i : ι)
    [Fintype ι] :
    bitSign (K := K) w t (Pi.basisFun K ι i) =
      (if w i t then (-1 : K) else 1) • Pi.basisFun K ι i := by
  funext j
  by_cases h : j = i
  · subst j
    rfl
  · simp [bitSign, Pi.basisFun_apply, h]

/-- A single active ambient sign bit acts diagonally on exterior coordinates. -/
theorem exterior_bitSign_basis {β : Type*} [Fintype ι] [LinearOrder ι] {k : ℕ}
    (w : ι → β → Bool) (t : β) (s : powersetCard ι k) :
    exteriorPower.map k (bitSign (K := K) w t) ((Pi.basisFun K ι).exteriorPower k s) =
      (if exteriorWeight w s t then (-1 : K) else 1) • (Pi.basisFun K ι).exteriorPower k s := by
  rw [exterior_map_basis_diagonal _ _ _ (fun i => bitSign_basis w t i)]
  congr 1
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, one_pow, mul_one,
    neg_one_pow_eq_pow_mod_two]
  unfold exteriorWeight
  let n := (Finset.univ.filter (fun j : Fin k => w (ofFinEmbEquiv.symm s j) t)).card
  change (-1 : K) ^ (n % 2) = if decide (n % 2 = 1) then -1 else 1
  by_cases h : n % 2 = 1
  · simp [h]
  · have h₀ : n % 2 = 0 := by omega
    simp [h₀]

variable {k d : ℕ}

/-- Change the ambient signs and rescale the rows to return to the graph chart. -/
def signedGraph (A : Matrix (Fin k) (Fin d) K)
    (a : Fin k → K) (b : Fin d → K) : Matrix (Fin k) (Fin d) K :=
  Matrix.of fun i j => a i * b j * A i j

def diagonalCoordinates (u : ι → K) : (ι → K) →ₗ[K] (ι → K) where
  toFun x i := u i * x i
  map_add' _ _ := by funext i; apply mul_add
  map_smul' _ _ := by funext i; apply mul_left_comm

theorem graphFrame_signedGraph (A : Matrix (Fin k) (Fin d) K)
    (a : Fin k → K) (b : Fin d → K) (ha : ∀ i, a i * a i = 1) (i : Fin k) :
    graphFrame (signedGraph A a b) i =
      a i • diagonalCoordinates (Sum.elim a b) (graphFrame A i) := by
  funext j
  rcases j with j | j
  · change (if j = i then 1 else 0) = a i * (a j * (if j = i then 1 else 0))
    by_cases hj : j = i
    · subst j
      simp [ha]
    · simp [hj]
  · exact mul_assoc _ _ _

/-- The row-normalized chart frame spans the diagonal image of the original plane. -/
theorem span_graphFrame_signedGraph (A : Matrix (Fin k) (Fin d) K)
    (a : Fin k → K) (b : Fin d → K) (ha : ∀ i, a i * a i = 1) :
    Submodule.span K (range (graphFrame (signedGraph A a b))) =
      (Submodule.span K (range (graphFrame A))).map (diagonalCoordinates (Sum.elim a b)) := by
  rw [Submodule.map_span, ← Set.range_comp]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    rw [graphFrame_signedGraph A a b ha]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have he : diagonalCoordinates (Sum.elim a b) (graphFrame A i) =
        a i • graphFrame (signedGraph A a b) i := by
      rw [graphFrame_signedGraph A a b ha, smul_smul, ha, one_smul]
    change diagonalCoordinates (Sum.elim a b) (graphFrame A i) ∈ _
    rw [he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The coordinate action of one exterior sign generator on an arbitrary exterior vector. -/
theorem exterior_bitSign_coords {β : Type*} [Fintype ι] [LinearOrder ι] {q : ℕ}
    (w : ι → β → Bool) (t : β) (x : ⋀[K]^q (ι → K)) :
    let E := ((Pi.basisFun K ι).exteriorPower q).equivFun
    E (exteriorPower.map q (bitSign w t) x) = bitSign (exteriorWeight w) t (E x) := by
  let b := (Pi.basisFun K ι).exteriorPower q
  let E := b.equivFun
  have he (s : powersetCard ι q) :
      E (b s) = Pi.basisFun K (powersetCard ι q) s := by
    funext i
    rw [Basis.equivFun_apply, Basis.repr_self]
    rfl
  have h : E.toLinearMap.comp (exteriorPower.map q (bitSign w t)) =
      (bitSign (exteriorWeight w) t).comp E.toLinearMap := by
    apply b.ext
    intro s
    change E (exteriorPower.map q (bitSign w t) (b s)) =
      bitSign (exteriorWeight w) t (E (b s))
    rw [exterior_bitSign_basis w t s, map_smul, he, bitSign_basis]
  exact LinearMap.congr_fun h x

/-- The diagonal scalar at a row coordinate for a choice of sign bits. -/
def signScalar {β : Type*} (w : ι → β → Bool) (g : Finset β) (i : ι) :
    K := ∏ t ∈ g, if w i t then (-1 : K) else 1

theorem signScalar_sq {β : Type*} (w : ι → β → Bool) (g : Finset β) (i : ι) :
    signScalar (K := K) w g i * signScalar w g i = 1 := by
  unfold signScalar
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro t _
  cases w i t <;> simp

/-- The diagonal sign action is an involutive linear equivalence. -/
def signEquiv {β : Type*} (w : ι → β → Bool) (g : Finset β) : (ι → K) ≃ₗ[K] (ι → K) where
  toLinearMap := diagonalCoordinates (signScalar w g)
  invFun := signAction w g
  left_inv x := by
    funext i
    change signScalar w g i * (signScalar w g i * x i) = _
    rw [← mul_assoc, signScalar_sq, one_mul]
  right_inv x := by
    funext i
    change signScalar w g i * (signScalar w g i * x i) = _
    rw [← mul_assoc, signScalar_sq, one_mul]

theorem exterior_sign_coords {β : Type*} [DecidableEq β] [Fintype ι] [LinearOrder ι] {q : ℕ}
    (w : ι → β → Bool) (g : Finset β) (x : ⋀[K]^q (ι → K)) :
    let E := ((Pi.basisFun K ι).exteriorPower q).equivFun
    E (exteriorPower.map q (signEquiv w g).toLinearMap x) =
      signAction (exteriorWeight w) g (E x) := by
  dsimp only
  induction g using Finset.induction_on with
  | empty =>
    have h : (signEquiv (K := K) w ∅).toLinearMap = LinearMap.id := by
      apply LinearMap.ext
      intro x
      funext i
      change (∏ t ∈ (∅ : Finset β), if w i t then (-1 : K) else 1) * x i = x i
      rw [Finset.prod_empty, one_mul]
    rw [h, exteriorPower.map_id, LinearMap.id_apply]
    funext i
    change _ = (∏ t ∈ (∅ : Finset β), if exteriorWeight w i t then (-1 : K) else 1) * _
    rw [Finset.prod_empty, one_mul]
  | insert t g ht ih =>
    have h : (signEquiv (K := K) w (insert t g)).toLinearMap =
        (bitSign w t).comp (signEquiv w g).toLinearMap :=
      LinearMap.ext fun x => signAction_insert w g t ht x
    rw [h, exteriorPower.map_comp, LinearMap.comp_apply, exterior_bitSign_coords w t, ih]
    exact (signAction_insert (exteriorWeight w) g t ht _).symm

/-- The exterior tangent construction is equivariant in its homogeneous type. -/
theorem map_wedgePiece_equiv {W : Type*} [AddCommGroup W] [Module K W]
    (e : V ≃ₗ[K] W) (U : Submodule K V) (k : ℕ) :
    (wedgePiece U k).map (exteriorPower.map (k+1) e.toLinearMap) =
      wedgePiece (U.map e.toLinearMap) k := by
  apply Submodule.map_injective_of_injective (f := (⋀[K]^(k+1) W).subtype)
    Subtype.val_injective
  have h : ((⋀[K]^(k+1) W).subtype).comp (exteriorPower.map (k+1) e.toLinearMap) =
      (ExteriorAlgebra.map e.toLinearMap).toLinearMap.comp (⋀[K]^(k+1) V).subtype :=
    exteriorPower.subtype_comp_map_eq _
  rw [← Submodule.map_comp, h, Submodule.map_comp]
  simp only [wedgePiece, map_gradedPart (supportFiltration_le_degree _ _ _)]
  exact supportFiltration_map e U k 1

end

end RankCertificate
