module

public import BDdGLeanFormalization.ExteriorRankExtension
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Polynomial coordinates for exterior frame families
-/

open Module PolynomialRank Set Set.powersetCard

namespace exteriorPower

@[expose] public section

variable {K V ι m : Type*} [Field K] [AddCommGroup V] [Module K V]
  [Fintype ι]

/-- The vector family represented by ambient basis coordinates in independent columns. -/
noncomputable def frameAt (b : Basis ι K V) {s : ℕ} (x : Fin s × ι → K) : Fin s → V :=
  fun j => b.equivFun.symm (fun k => x (j, k))

theorem frameAt_surjective (b : Basis ι K V) (s : ℕ) :
    Function.Surjective (frameAt b (s := s)) := by
  intro f
  refine ⟨fun u => b.equivFun (f u.1) u.2, ?_⟩
  funext j
  exact b.equivFun.symm_apply_apply (f j)

/-- Exterior coordinates of frame wedges, followed by a constant linear map. -/
noncomputable def exteriorFrameMatrix [LinearOrder ι] {q : ℕ}
    (b : Basis ι K V) (L : (⋀[K]^q V) →ₗ[K] (m → K)) (s : ℕ) :
    Matrix m (powersetCard (Fin s) q) (MvPolynomial (Fin s × ι) K) :=
  Matrix.of fun a t => ∑ u : powersetCard ι q,
    MvPolynomial.C (L (b.exteriorPower q u) a) *
      (Matrix.of fun i j : Fin q =>
        MvPolynomial.X (ofFinEmbEquiv.symm t i, ofFinEmbEquiv.symm u j)).det

theorem exteriorFrameMatrix_col [LinearOrder ι] {q s : ℕ}
    (b : Basis ι K V) (L : (⋀[K]^q V) →ₗ[K] (m → K)) (x : Fin s × ι → K)
    (t : powersetCard (Fin s) q) :
    ((exteriorFrameMatrix b L s).map (MvPolynomial.eval x)).col t =
      L (ιMulti_family K q (frameAt b x) t) := by
  classical
  let E := b.exteriorPower q
  let z := ιMulti_family K q (frameAt b x) t
  have h := congrArg L (E.sum_repr z)
  funext a
  change MvPolynomial.eval x ((exteriorFrameMatrix b L s) a t) = L z a
  rw [← h, map_sum, Finset.sum_apply]
  simp only [exteriorFrameMatrix, Matrix.of_apply, map_sum, map_mul, MvPolynomial.eval_C,
    map_smul, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [mul_comm]
  congr 1
  change _ = E.repr z u
  rw [basis_repr_apply, show z = ιMulti K q (frameAt b x ∘ ofFinEmbEquiv.symm t) from rfl,
    ιMultiDual_apply_ιMulti, RingHom.map_det]
  congr 1
  ext i j
  change MvPolynomial.eval x (MvPolynomial.X (ofFinEmbEquiv.symm t i, ofFinEmbEquiv.symm u j)) =
    b.coord (ofFinEmbEquiv.symm u j) (frameAt b x (ofFinEmbEquiv.symm t i))
  rw [MvPolynomial.eval_X, Basis.coord_apply, ← Basis.equivFun_apply]
  simp only [frameAt, LinearEquiv.apply_symm_apply]

/-- The evaluated columns span exactly the included exterior power of the frame span,
followed by the specified linear map. -/
theorem colSpace_exteriorFrameMatrix [LinearOrder ι] {q s : ℕ}
    (b : Basis ι K V) (L : (⋀[K]^q V) →ₗ[K] (m → K)) (x : Fin s × ι → K) :
    colSpace (exteriorFrameMatrix b L s) x =
      (LinearMap.range (map q (Submodule.span K (Set.range (frameAt b x))).subtype)).map L := by
  unfold colSpace
  have h : ((exteriorFrameMatrix b L s).map (MvPolynomial.eval x)).col =
      L ∘ ιMulti_family K q (frameAt b x) := funext (exteriorFrameMatrix_col b L x)
  rw [h, Set.range_comp, ← Submodule.map_span, ← ιMulti_family_span]

variable {W κ : Type*} [AddCommGroup W] [Module K W] [Fintype κ]

/-- The projected frame in the coordinates of the projection target. -/
noncomputable def projectedFrameMatrix (b : Basis ι K V) (a : Basis κ K W)
    (π : V →ₗ[K] W) (s : ℕ) : Matrix κ (Fin s) (MvPolynomial (Fin s × ι) K) :=
  Matrix.of fun k j => ∑ i, MvPolynomial.C (a.coord k (π (b i))) * MvPolynomial.X (j, i)

theorem projectedFrameMatrix_col (b : Basis ι K V) (a : Basis κ K W)
    (π : V →ₗ[K] W) {s : ℕ} (x : Fin s × ι → K) :
    ((projectedFrameMatrix b a π s).map (MvPolynomial.eval x)).col =
      a.equivFun ∘ π ∘ frameAt b x := by
  funext j k
  change MvPolynomial.eval x ((projectedFrameMatrix b a π s) k j) = a.equivFun (π (frameAt b x j)) k
  simp only [projectedFrameMatrix, Matrix.of_apply, map_sum, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X, frameAt, Basis.equivFun_symm_apply, map_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Basis.equivFun_apply, Basis.coord_apply, mul_comm]

/-- Projected independence is generic if the projection is onto and there are enough
coordinates in its target. -/
theorem generic_independent_projection [Infinite K] (b : Basis ι K V) (a : Basis κ K W)
    (π : V →ₗ[K] W) (hπ : Function.Surjective π) {s : ℕ} (hs : s ≤ Fintype.card κ) :
    Generic (fun x => LinearIndependent K (π ∘ frameAt b (s := s) x)) := by
  have hrank (x : Fin s × ι → K) : LinearIndependent K (π ∘ frameAt b x) ↔
      s ≤ ((projectedFrameMatrix b a π s).map (MvPolynomial.eval x)).rank := by
    rw [Matrix.rank_eq_finrank_span_cols, projectedFrameMatrix_col,
      linearIndependent_iff_card_le_finrank_span, Fintype.card_fin]
    have hm : (Submodule.span K (Set.range (π ∘ frameAt b x))).map a.equivFun.toLinearMap =
        Submodule.span K (Set.range (a.equivFun ∘ π ∘ frameAt b x)) := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    rw [← hm, a.equivFun.finrank_map_eq, Set.finrank]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin s) (β := κ) (by simpa using hs)
  choose f hf using fun j : Fin s => hπ (a (e j))
  obtain ⟨x, rfl⟩ := frameAt_surjective b s f
  have hi : LinearIndependent K (π ∘ frameAt b x) := by
    convert a.linearIndependent.comp e e.injective using 1
    funext j
    exact hf j
  exact (generic_rank_ge (projectedFrameMatrix b a π s) ((hrank x).mp hi)).mono
    fun y hy => (hrank y).mpr hy

omit [Fintype ι] [Fintype κ] in
/-- Projected independence implies both the frame dimension and transversality. -/
theorem frame_span_transverse {s : ℕ} (π : V →ₗ[K] W) (v : Fin s → V)
    (h : LinearIndependent K (π ∘ v)) :
    let Z := Submodule.span K (Set.range v)
    finrank K Z = s ∧ Disjoint Z (LinearMap.ker π) := by
  let Z := Submodule.span K (Set.range v)
  let : FiniteDimensional K Z := FiniteDimensional.span_of_finite K (Set.finite_range v)
  let πZ := π.comp Z.subtype
  have hz : finrank K Z = s := by
    have he := linearIndependent_iff_card_eq_finrank_span.mp (h.of_comp π)
    simpa [Z, Set.finrank] using he.symm
  have hr : finrank K (LinearMap.range πZ) = s := by
    rw [show πZ = π.comp Z.subtype from rfl, LinearMap.range_comp, Submodule.range_subtype,
      show Z = Submodule.span K (Set.range v) from rfl, Submodule.map_span, ← Set.range_comp]
    have he := linearIndependent_iff_card_eq_finrank_span.mp h
    simpa [Set.finrank] using he.symm
  have hdim := LinearMap.finrank_range_add_finrank_ker πZ
  rw [hz, hr] at hdim
  have hk : LinearMap.ker πZ = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  exact ⟨hz, Submodule.disjoint_iff_comap_eq_bot.mpr (by rwa [← LinearMap.ker_comp])⟩

section QuotientFrames

variable {B H : Type*} [AddCommGroup B] [Module K B] [AddCommGroup H] [Module K H]
  [FiniteDimensional K B] [FiniteDimensional K H] [LinearOrder ι] {q : ℕ}

/-- Full-frame polynomial matrix for the projected exterior cofactors. -/
noncomputable def quotientCofactorMatrix (b : Basis ι K (B × H))
    (Q : Submodule K (⋀[K]^q (B × H)))
    (coord : ((⋀[K]^q (B × H)) ⧸ Q) ≃ₗ[K] (m → K)) :
    Matrix m (powersetCard (Fin (q + 1)) q) (MvPolynomial (Fin (q + 1) × ι) K) :=
  exteriorFrameMatrix b (coord.toLinearMap.comp Q.mkQ) (q + 1)

/-- For every transverse frame, the quotient matrix has the nominal cofactor dimension. -/
theorem quotientCofactorMatrix_finrank (b : Basis ι K (B × H))
    (Q : Submodule K (⋀[K]^q (B × H)))
    (hQ : InvariantSubmodule.Stable (pointwiseAction K B H q) Q) (hQt : Q ≠ ⊤)
    (coord : ((⋀[K]^q (B × H)) ⧸ Q) ≃ₗ[K] (m → K))
    (hq : q ≤ finrank K H) (x : Fin (q + 1) × ι → K)
    (hx : LinearIndependent K (LinearMap.snd K B H ∘ frameAt b x)) :
    finrank K (colSpace (quotientCofactorMatrix b Q coord) x) = q + 1 := by
  let Z := Submodule.span K (Set.range (frameAt b x))
  obtain ⟨hz, htrans⟩ := frame_span_transverse (LinearMap.snd K B H) (frameAt b x) hx
  obtain ⟨hC, _⟩ := exterior_quotient_detector hq Z htrans Q hQ hQt
  rw [quotientCofactorMatrix, colSpace_exteriorFrameMatrix, Submodule.map_comp, coord.finrank_map_eq]
  change finrank K ((map q Z.subtype).range.map Q.mkQ) = _
  rw [hC, show finrank K Z = q + 1 from hz, Nat.choose_succ_self_right]

omit [FiniteDimensional K B] [FiniteDimensional K H] in
private theorem independent_projected_frame_map {s : ℕ}
    (v : Fin s → B × H) (h : LinearIndependent K (LinearMap.snd K B H ∘ v))
    (g : (B × H) ≃ₗ[K] (B × H)) (hg : ∀ x : B, g (x, 0) = (x, 0)) :
    LinearIndependent K (LinearMap.snd K B H ∘ (g ∘ v)) := by
  obtain ⟨_, htrans⟩ := frame_span_transverse (LinearMap.snd K B H) v h
  have hi : LinearIndependent K v := h.of_comp (LinearMap.snd K B H)
  have hi' : LinearIndependent K (g ∘ v) := hi.map' g.toLinearMap g.ker
  refine ((LinearMap.snd K B H).linearIndependent_iff_of_disjoint ?_).2 hi'
  rw [Set.range_comp]
  change Disjoint (Submodule.span K (g.toLinearMap '' Set.range v)) _
  rw [← Submodule.map_span, disjoint_iff, eq_bot_iff]
  rintro _ ⟨⟨x, hx, rfl⟩, hp⟩
  have hh : g x = ((g x).1, 0) := Prod.ext rfl (LinearMap.mem_ker.mp hp)
  have hx0 : x = ((g x).1, 0) := g.injective (hh.trans (hg _).symm)
  have hker : x ∈ LinearMap.ker (LinearMap.snd K B H) := by rw [hx0]; rfl
  have hzero : x = 0 := by simpa using htrans.le_bot ⟨hx, hker⟩
  simp [hzero]

omit [FiniteDimensional K B] [FiniteDimensional K H] in
/-- The full transverse-frame image set is stable under the quotient stabilizer action. -/
theorem quotientCofactorMatrix_stable (b : Basis ι K (B × H))
    (Q : Submodule K (⋀[K]^q (B × H)))
    (hQ : InvariantSubmodule.Stable (pointwiseAction K B H q) Q)
    (coord : ((⋀[K]^q (B × H)) ⧸ Q) ≃ₗ[K] (m → K))
    (g : {g : (B × H) ≃ₗ[K] (B × H) // ∀ b : B, g (b, 0) = (b, 0)})
    (x : Fin (q + 1) × ι → K)
    (hx : LinearIndependent K (LinearMap.snd K B H ∘ frameAt b x)) :
    ∃ y : Fin (q + 1) × ι → K, LinearIndependent K (LinearMap.snd K B H ∘ frameAt b y) ∧
      (colSpace (quotientCofactorMatrix b Q coord) x).map
        (quotientCoordinateAction Q hQ coord g).symm.toLinearMap =
      colSpace (quotientCofactorMatrix b Q coord) y := by
  obtain ⟨y, hy⟩ := frameAt_surjective b (q + 1) (g.val.symm ∘ frameAt b x)
  have hfix (z : B) : g.val.symm (z, 0) = (z, 0) := by
    apply g.val.injective
    rw [LinearEquiv.apply_symm_apply, g.property]
  refine ⟨y, hy ▸ independent_projected_frame_map _ hx g.val.symm hfix, ?_⟩
  let L := coord.toLinearMap.comp Q.mkQ
  let ρ := quotientCoordinateAction Q hQ coord g
  have hframe : g.val ∘ frameAt b y = frameAt b x := by
    rw [hy]
    funext j
    exact g.val.apply_symm_apply _
  have hcomm (u : ⋀[K]^q (B × H)) : ρ (L u) = L (map q g.val.toLinearMap u) := by
    change quotientCoordinateAction Q hQ coord g (coord (Q.mkQ u)) = _
    rw [quotientCoordinateAction_apply]
    rfl
  apply (Submodule.map_symm_eq_iff ρ).mpr
  unfold quotientCofactorMatrix colSpace
  rw [Submodule.map_span, ← Set.range_comp]
  congr 2
  funext t
  rw [Function.comp_apply, exteriorFrameMatrix_col, exteriorFrameMatrix_col]
  change ρ (L (ιMulti_family K q (frameAt b y) t)) = L (ιMulti_family K q (frameAt b x) t)
  rw [hcomm]
  rw [map_apply_ιMulti_family]
  exact congrArg (fun v => L (ιMulti_family K q v t)) hframe

omit [FiniteDimensional K B] [LinearOrder ι] in
/-- The transverse full-frame admissible locus contains a principal nonvanishing locus. -/
theorem generic_transverse_cofactor_frames [Infinite K] (b : Basis ι K (B × H))
    (hq : q + 1 ≤ finrank K H) :
    Generic (fun x => LinearIndependent K (LinearMap.snd K B H ∘ frameAt b (s := q + 1) x)) :=
  generic_independent_projection b (finBasis K H) (LinearMap.snd K B H)
    (fun h => ⟨(0, h), rfl⟩) (by simpa using hq)

variable [Infinite K] [Fintype m] {I c : Type*} [Fintype I] [DecidableEq I] [Fintype c]

/-- The fixed-background criterion with the actual transverse-frame cofactor target.
Stability of the cofactor label follows from its full-frame parameterization. -/
theorem fixed_background_frame_extension
    (b : Basis ι K (B × H)) (Q : Submodule K (⋀[K]^q (B × H)))
    (hQ : InvariantSubmodule.Stable (pointwiseAction K B H q) Q) (hQt : Q ≠ ⊤)
    (coord : ((⋀[K]^q (B × H)) ⧸ Q) ≃ₗ[K] (m → K))
    (hq : q + 1 ≤ finrank K H)
    (F : Families K I (Fin (q + 1) × ι) m c) (j : I)
    (hmat : ∀ x, colSpace (F.matrix j) x = colSpace (quotientCofactorMatrix b Q coord) x)
    (hadm : ∀ x, x ∈ F.admissible j ↔
      LinearIndependent K (LinearMap.snd K B H ∘ frameAt b x))
    (hOther : ∀ i, i ≠ j → ∀ g x, x ∈ F.admissible i → ∃ y ∈ F.admissible i,
      (colSpace (F.matrix i) x).map (quotientCoordinateAction Q hQ coord g).symm.toLinearMap =
        colSpace (F.matrix i) y)
    (d : I → ℕ) (J : Set I) (hj : j ∈ J) (hJ : ∀ i, 0 < d i → i ∈ J)
    {P R t : ℕ} (hP : ∀ i ∈ J, F.dim i ≤ P) (hR : R ≤ finrank K Q + F.rank d)
    (ht : 0 < t) (hcut : R + (t - 1) * (q + 1) + P * q < finrank K (⋀[K]^q (B × H))) :
    R + t * (q + 1) ≤ finrank K Q + F.rank (d + Pi.single j t) := by
  have hρ : F.StableImages (quotientCoordinateAction Q hQ coord) := by
    intro g i x hx
    by_cases hi : i = j
    · subst i
      obtain ⟨y, hy, heq⟩ := quotientCofactorMatrix_stable b Q hQ coord g x ((hadm x).mp hx)
      exact ⟨y, (hadm y).mpr hy, by rwa [hmat x, hmat y]⟩
    · exact hOther i hi g x hx
  obtain ⟨y, hy⟩ := (generic_transverse_cofactor_frames b hq).exists
  let Z := Submodule.span K (Set.range (frameAt b y))
  obtain ⟨hz, htrans⟩ := frame_span_transverse (LinearMap.snd K B H) (frameAt b y) hy
  refine fixed_background_cofactor_extension F Q hQ hQt coord hρ (Nat.le_of_succ_le hq)
    j Z htrans hz y ((hadm y).mpr hy) ?_ d J hj hJ hP hR ht hcut
  rw [hmat y, quotientCofactorMatrix, colSpace_exteriorFrameMatrix, Submodule.map_comp]

end QuotientFrames

end

end exteriorPower
