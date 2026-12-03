module

public import BDdGLeanFormalization.GeneralDegree.ExteriorOrbitFamilies
public import BDdGLeanFormalization.ExteriorRankExtension
public import BDdGLeanFormalization.TangentCoordinates
public import BDdGLeanFormalization.Rank.ExteriorSigns
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Tactic

open Module exteriorPower PolynomialRank PolynomialRank.Families MvPolynomial Set

namespace BDD.GeneralDegree.CubicAlternative

open ExteriorOrbit

@[expose] public section

universe u

variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {ι m : Type*} [Fintype ι] [LinearOrder ι]
  {p : ℕ}

noncomputable def projectedOrbitMatrix (b : Basis ι K V)
    (L : (⋀[K]^p V) →ₗ[K] (m → K)) (Q : Submodule K (⋀[K]^p V)) :=
  Matrix.of fun i j => ∑ s : powersetCard ι p,
    C (L (b.exteriorPower p s) i) * polynomial b Q s j

theorem colSpace_projectedOrbitMatrix (b : Basis ι K V)
    (L : (⋀[K]^p V) →ₗ[K] (m → K)) (Q : Submodule K (⋀[K]^p V))
    (x : ι × ι → K) :
    colSpace (projectedOrbitMatrix b L Q) x =
      (Q.map (exteriorPower.map p (atMatrix b x))).map L := by
  let e := (b.exteriorPower p).equivFun
  let f := L.comp e.symm.toLinearMap
  have eq : ((projectedOrbitMatrix b L Q).map (eval x)).col =
      f ∘ ((polynomial b Q).map (eval x)).col := by
    funext j i
    change eval x (projectedOrbitMatrix b L Q i j) =
      L (e.symm (((polynomial b Q).map (eval x)).col j)) i
    rw [Basis.equivFun_symm_apply]
    simp [projectedOrbitMatrix, Matrix.col_apply, Finset.sum_apply, mul_comm]
  change Submodule.span K (range (((projectedOrbitMatrix b L Q).map (eval x)).col)) = _
  rw [eq, range_comp, ← Submodule.map_span]
  change (colSpace (polynomial b Q) x).map f = _
  rw [colSpace_polynomial, ← Submodule.map_comp]
  have h : f.comp e.toLinearMap = L := by ext v; simp [f]
  rw [h]

/-- Polynomial coordinates for an affine slice of the endomorphism space. -/
noncomputable def slicedOrbitMatrix {σ : Type*} (b : Basis ι K V)
    (L : (⋀[K]^p V) →ₗ[K] (m → K)) (Q : Submodule K (⋀[K]^p V))
    (a : ι × ι → MvPolynomial σ K) :=
  (projectedOrbitMatrix b L Q).map (bind₁ a)

theorem colSpace_slicedOrbitMatrix {σ : Type*} (b : Basis ι K V)
    (L : (⋀[K]^p V) →ₗ[K] (m → K)) (Q : Submodule K (⋀[K]^p V))
    (a : ι × ι → MvPolynomial σ K) (x : σ → K) :
    colSpace (slicedOrbitMatrix b L Q a) x =
      (Q.map (exteriorPower.map p (atMatrix b (fun ij => eval x (a ij))))).map L := by
  rw [← colSpace_projectedOrbitMatrix]
  unfold colSpace
  congr 3
  ext i j
  simp only [slicedOrbitMatrix, Matrix.map_apply]
  exact aeval_bind₁ x a _

/-- Matrix coordinates for the affine slice of endomorphisms of the form
`id + X ∘ P`. Choosing the projection onto the moving summand fixes the
background summand pointwise. -/
noncomputable def frozenParameters (b : Basis ι K V) (P : V →ₗ[K] V)
    (ij : ι × ι) : MvPolynomial (ι × ι) K :=
  C ((1 : Matrix ι ι K) ij.1 ij.2) +
    ∑ k, X (ij.1, k) * C (LinearMap.toMatrix b b P k ij.2)

omit [FiniteDimensional K V] in
theorem atMatrix_frozenParameters (b : Basis ι K V) (P : V →ₗ[K] V)
    (x : ι × ι → K) :
    atMatrix b (fun ij => eval x (frozenParameters b P ij)) =
      LinearMap.id + (atMatrix b x).comp P := by
  apply (LinearMap.toMatrix b b).injective
  simp only [atMatrix, LinearMap.toMatrix_toLin, map_add, LinearMap.toMatrix_id,
    LinearMap.toMatrix_comp b b b]
  ext i j
  simp [frozenParameters, Matrix.mul_apply]

omit [FiniteDimensional K V] in
theorem generic_frozenDet (b : Basis ι K V) (P : V →ₗ[K] V) :
    Generic (fun x : ι × ι → K =>
      (Matrix.of fun i j => eval x (frozenParameters b P (i,j))).det ≠ 0) := by
  classical
  let A : Matrix ι ι (MvPolynomial (ι × ι) K) :=
    Matrix.of fun i j => frozenParameters b P (i,j)
  have he (x : ι × ι → K) : eval x A.det =
      (Matrix.of fun i j => eval x (frozenParameters b P (i,j))).det := by
    rw [RingHom.map_det]
    rfl
  refine ⟨A.det, ?_, fun x hx => by rwa [he] at hx⟩
  have h0 := he (fun _ => 0)
  rw [show (Matrix.of fun i j => eval (fun _ => (0 : K))
      (frozenParameters b P (i,j))) = 1 by ext i j; simp [frozenParameters],
    Matrix.det_one] at h0
  exact fun h => by rw [h, map_zero] at h0; exact zero_ne_one h0

section Pointwise

variable {B H : Type u} [AddCommGroup B] [Module K B] [AddCommGroup H] [Module K H]

/-- Projection onto the moving summand, viewed as an endomorphism. -/
def movingProjection : (B × H) →ₗ[K] (B × H) :=
  (LinearMap.inr K B H).comp (LinearMap.snd K B H)

theorem frozenParameters_fixes (b : Basis ι K (B × H)) (x : ι × ι → K) (z : B) :
    atMatrix b (fun ij => eval x (frozenParameters b movingProjection ij)) (z, 0) = (z, 0) := by
  rw [atMatrix_frozenParameters]
  change (z, 0) + atMatrix b x (0, 0) = (z, 0)
  rw [show (0, 0) = (0 : B × H) from rfl, map_zero, add_zero]

theorem exists_frozenParameters (b : Basis ι K (B × H)) (g : (B × H) →ₗ[K] (B × H))
    (hg : ∀ z : B, g (z, 0) = (z, 0)) :
    ∃ x : ι × ι → K,
      atMatrix b (fun ij => eval x (frozenParameters b movingProjection ij)) = g := by
  let f := g - LinearMap.id
  refine ⟨fun ij => LinearMap.toMatrix b b f ij.1 ij.2, ?_⟩
  rw [atMatrix_frozenParameters, atMatrix_coordinates]
  apply LinearMap.ext
  rintro ⟨z,w⟩
  have he : g (z,w) = (z,0) + g (0,w) := by
    rw [← hg z, ← map_add]
    simp
  change (z,w) + (g (0,w) - (0,w)) = g (z,w)
  rw [he]
  have hw : (z,w) = (z,0) + (0,w) := by simp
  conv_lhs => rw [hw]
  abel

variable [FiniteDimensional K B] [FiniteDimensional K H] {I : Type*}

local notation "Exterior" => ⋀[K]^p (B × H)

/-- The polynomial orbit family in the quotient by a stable frozen
background. Only the labelled templates are moved. -/
noncomputable def frozenFamilies (b : Basis ι K (B × H)) (Q : Submodule K Exterior)
    (hQ : InvariantSubmodule.Stable (pointwiseAction K B H p) Q)
    (coord : (Exterior ⧸ Q) ≃ₗ[K] (m → K)) (T : I → Submodule K Exterior) :
    Families K I (ι × ι) m (Fin (Fintype.card (powersetCard ι p))) where
  matrix i := slicedOrbitMatrix b (coord.toLinearMap.comp Q.mkQ) (T i)
    (frozenParameters b movingProjection)
  admissible _ := {x | (Matrix.of fun i j =>
    eval x (frozenParameters b movingProjection (i,j))).det ≠ 0}
  generic_admissible _ := generic_frozenDet b movingProjection
  dim i := finrank K ((T i).map Q.mkQ)
  finrank_piece i x hx := by
    let a := fun ij => eval x (frozenParameters b movingProjection ij)
    let g : {g : (B × H) ≃ₗ[K] (B × H) // ∀ z : B, g (z,0) = (z,0)} :=
      ⟨atEquiv b a hx, frozenParameters_fixes b x⟩
    rw [colSpace_slicedOrbitMatrix, Submodule.map_comp, coord.finrank_map_eq,
      ← Submodule.map_comp]
    have hc : Q.mkQ.comp (exteriorPower.map p (atMatrix b a)) =
        (quotientPointwiseEquiv Q hQ g).toLinearMap.comp Q.mkQ := rfl
    rw [hc, Submodule.map_comp, (quotientPointwiseEquiv Q hQ g).finrank_map_eq]

theorem frozenFamilies_stable (b : Basis ι K (B × H)) (Q : Submodule K Exterior)
    (hQ : InvariantSubmodule.Stable (pointwiseAction K B H p) Q)
    (coord : (Exterior ⧸ Q) ≃ₗ[K] (m → K)) (T : I → Submodule K Exterior) :
    (frozenFamilies b Q hQ coord T).StableImages (quotientCoordinateAction Q hQ coord) := by
  intro g i x hx
  let a := fun ij => eval x (frozenParameters b movingProjection ij)
  let v := atEquiv b a hx
  let u := v.trans g.val.symm
  have hu (z : B) : u (z,0) = (z,0) := by
    change g.val.symm (atMatrix b a (z,0)) = (z,0)
    rw [frozenParameters_fixes b x]
    exact g.val.symm_apply_eq.mpr (g.property z).symm
  obtain ⟨y, hy⟩ := exists_frozenParameters b u.toLinearMap hu
  have hd : (Matrix.of fun i j => eval y (frozenParameters b movingProjection (i,j))).det ≠ 0 := by
    have hm := congrArg (LinearMap.toMatrix b b) hy
    rw [atMatrix, LinearMap.toMatrix_toLin] at hm
    rw [hm]
    exact det_coordinates_ne_zero b u
  refine ⟨y, hd, ?_⟩
  let L := coord.toLinearMap.comp Q.mkQ
  change (colSpace (slicedOrbitMatrix b L (T i) _) x).map
    (quotientCoordinateAction Q hQ coord g).symm.toLinearMap =
      colSpace (slicedOrbitMatrix b L (T i) _) y
  have hc : (quotientCoordinateAction Q hQ coord g).symm.toLinearMap.comp L =
      L.comp (exteriorPower.map p g.val.symm.toLinearMap) := by
    apply LinearMap.ext
    intro w
    apply (quotientCoordinateAction Q hQ coord g).injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, L]
    rw [quotientCoordinateAction_apply]
    change coord (Q.mkQ w) = coord (Q.mkQ
      (exteriorPower.map p g.val.toLinearMap (exteriorPower.map p g.val.symm.toLinearMap w)))
    rw [← LinearMap.comp_apply (exteriorPower.map p g.val.toLinearMap), ← exteriorPower.map_comp,
      LinearEquiv.comp_symm, exteriorPower.map_id, LinearMap.id_apply]
  rw [colSpace_slicedOrbitMatrix, colSpace_slicedOrbitMatrix, hy,
    ← Submodule.map_comp, hc, ← Submodule.map_comp, LinearMap.comp_assoc,
    ← exteriorPower.map_comp, Submodule.map_comp]
  rfl

private theorem frozen_spanAt (b : Basis ι K (B × H)) (Q : Submodule K Exterior)
    (hQ : InvariantSubmodule.Stable (pointwiseAction K B H p) Q)
    (coord : (Exterior ⧸ Q) ≃ₗ[K] (m → K)) (T : I → Submodule K Exterior)
    {S : Type*} (l : S → I) (x : S × (ι × ι) → K)
    (g : S → (B × H) ≃ₗ[K] (B × H))
    (hg : ∀ s, atMatrix b (fun ij => eval (fun k => x (s,k))
      (frozenParameters b movingProjection ij)) = (g s).toLinearMap) :
    (frozenFamilies b Q hQ coord T).spanAt l x =
      ((orbitSum (T ∘ l) g).map Q.mkQ).map coord.toLinearMap := by
  rw [Families.spanAt, orbitSum, ← Submodule.map_comp, Submodule.map_iSup]
  refine iSup_congr fun s => ?_
  change colSpace (slicedOrbitMatrix b (coord.toLinearMap.comp Q.mkQ) (T (l s))
    (frozenParameters b movingProjection)) (fun k => x (s,k)) = _
  rw [colSpace_slicedOrbitMatrix, hg s]
  rfl

variable [Fintype I] [Fintype m] [Infinite K]

/-- The generic rank in the quotient computes the attainable rank with the
background included. All placements fix the first summand pointwise. -/
theorem frozen_rank_iff (b : Basis ι K (B × H)) (Q : Submodule K Exterior)
    (hQ : InvariantSubmodule.Stable (pointwiseAction K B H p) Q)
    (coord : (Exterior ⧸ Q) ≃ₗ[K] (m → K)) (T : I → Submodule K Exterior)
    (d : I → ℕ) (R : ℕ) :
    R ≤ finrank K Q + (frozenFamilies b Q hQ coord T).rank d ↔
      ∃ g : Slot d → (B × H) ≃ₗ[K] (B × H), (∀ s z, g s (z,0) = (z,0)) ∧
        R ≤ finrank K ↥(Q ⊔ orbitSum (T ∘ Sigma.fst) g) := by
  classical
  let F := frozenFamilies b Q hQ coord T
  let l : Slot d → I := Sigma.fst
  have rankEq (x : Slot d × (ι × ι) → K) (g : Slot d → (B × H) ≃ₗ[K] (B × H))
      (hg : ∀ s, atMatrix b (fun ij => eval (fun k => x (s,k))
        (frozenParameters b movingProjection ij)) = (g s).toLinearMap) :
      finrank K ↥(Q ⊔ orbitSum (T ∘ l) g) = finrank K Q + finrank K (F.spanAt l x) := by
    rw [frozen_spanAt b Q hQ coord T l x g hg, coord.finrank_map_eq,
      ← InvariantSubmodule.finrank_comap_mkQ, Submodule.comap_map_mkQ]
  constructor
  · intro h
    obtain ⟨x, hx, hr⟩ := ((F.generic_configAdmissible l).and (F.generic_configRank l)).exists
    let g (s : Slot d) := atEquiv b (fun ij => eval (fun k => x (s,k))
      (frozenParameters b movingProjection ij)) (hx s)
    refine ⟨g, fun s => frozenParameters_fixes b (fun k => x (s,k)), ?_⟩
    rw [rankEq x g (fun _ => rfl), hr]
    exact h
  · rintro ⟨g, hg, hr⟩
    choose y hy using fun s => exists_frozenParameters b (g s).toLinearMap (hg s)
    let x : Slot d × (ι × ι) → K := fun k => y k.1 k.2
    rw [rankEq x g hy] at hr
    exact hr.trans (Nat.add_le_add_left (F.finrank_spanAt_le l x) _)

/-- Extend an actual witness with transverse cofactor slots while fixing
the common summand and keeping the invariant background. -/
theorem frozen_cofactor_extension [DecidableEq I]
    (Q : Submodule K Exterior)
    (hQ : InvariantSubmodule.Stable (pointwiseAction K B H p) Q) (hQt : Q ≠ ⊤)
    (T : I → Submodule K Exterior) (d : I → ℕ) (j : I)
    (hp : p ≤ finrank K H) (Z : Submodule K (B × H))
    (hZ : Disjoint Z (LinearMap.ker (LinearMap.snd K B H))) (hZd : finrank K Z = p + 1)
    (hT : T j = LinearMap.range (exteriorPower.map p Z.subtype))
    {P R t : ℕ} (hP : ∀ i, i = j ∨ 0 < d i → finrank K ((T i).map Q.mkQ) ≤ P)
    (g : Slot d → (B × H) ≃ₗ[K] (B × H)) (hg : ∀ s z, g s (z,0) = (z,0))
    (hr : R ≤ finrank K ↥(Q ⊔ orbitSum (T ∘ Sigma.fst) g)) (ht : 0 < t)
    (hcut : R + (t - 1) * (p + 1) + P * p < finrank K Exterior) :
    ∃ g' : Slot (d + Pi.single j t) → (B × H) ≃ₗ[K] (B × H),
      (∀ s z, g' s (z,0) = (z,0)) ∧
        R + t * (p + 1) ≤ finrank K ↥(Q ⊔ orbitSum (T ∘ Sigma.fst) g') := by
  classical
  let b := finBasis K (B × H)
  let coord := (finBasis K (Exterior ⧸ Q)).equivFun
  let F := frozenFamilies b Q hQ coord T
  have ha : (fun _ => 0) ∈ F.admissible j := by
    change (Matrix.of fun i j => eval (fun _ => (0 : K))
      (frozenParameters b movingProjection (i,j))).det ≠ 0
    rw [show (Matrix.of fun i j => eval (fun _ => (0 : K))
      (frozenParameters b movingProjection (i,j))) = 1 by ext i j; simp [frozenParameters],
      Matrix.det_one]
    exact one_ne_zero
  have hi : colSpace (F.matrix j) (fun _ => 0) =
      ((LinearMap.range (exteriorPower.map p Z.subtype)).map Q.mkQ).map coord.toLinearMap := by
    change colSpace (slicedOrbitMatrix b (coord.toLinearMap.comp Q.mkQ) (T j)
      (frozenParameters b movingProjection)) (fun _ => 0) = _
    rw [colSpace_slicedOrbitMatrix, atMatrix_frozenParameters]
    have hz : atMatrix b (fun _ => 0) = 0 := by
      exact map_zero (Matrix.toLin b b)
    rw [hz, LinearMap.zero_comp, add_zero, exteriorPower.map_id, Submodule.map_id,
      Submodule.map_comp, hT]
  have hR := (frozen_rank_iff b Q hQ coord T d R).mpr ⟨g, hg, hr⟩
  apply (frozen_rank_iff b Q hQ coord T _ _).mp
  exact fixed_background_cofactor_extension F Q hQ hQt coord
    (frozenFamilies_stable b Q hQ coord T) hp j Z hZ hZd _ ha hi d
    {i | i = j ∨ 0 < d i} (Or.inl rfl) (fun _ => Or.inr) hP hR ht hcut

omit [FiniteDimensional K B] [Infinite K] in
/-- Tangents to frames contained in the frozen summand form a stable,
proper background whenever the moving summand supports the exterior
degree. This applies to a whole family of correlated tangent slots. -/
theorem frozen_tangent_background {S : Type*} {k : ℕ} (hk : 0 < k)
    (hd : k + 1 ≤ finrank K H) (f : S → Fin (k+1) → B) :
    let Q := ⨆ i, wedgePiece (Submodule.span K (range fun j => (f i j, (0 : H)))) k
    InvariantSubmodule.Stable (pointwiseAction K B H (k+1)) Q ∧ Q ≠ ⊤ := by
  let W (i : S) := wedgePiece (Submodule.span K (range fun j => (f i j, (0 : H)))) k
  change InvariantSubmodule.Stable (pointwiseAction K B H (k+1)) (⨆ i, W i) ∧ _
  constructor
  · intro g
    apply Submodule.map_le_iff_le_comap.mp
    change (⨆ i, W i).map (exteriorPower.map (k+1) g.val.toLinearMap) ≤ _
    rw [Submodule.map_iSup]
    apply iSup_le
    intro i
    unfold W
    rw [RankCertificate.map_wedgePiece_equiv, Submodule.map_span, ← Set.range_comp]
    have he : g.val.toLinearMap ∘ (fun j => (f i j, (0 : H))) =
        (fun j => (f i j, (0 : H))) := funext (fun j => g.property (f i j))
    rw [he]
    exact le_iSup W i
  · have hle : (⨆ i, W i) ≤ stabilizerKernel K B H (k+1) := by
      apply iSup_le
      intro i
      unfold W
      rw [wedgePiece_eq_span_replacements, Submodule.span_le]
      rintro _ ⟨⟨j,v⟩, rfl⟩
      change exteriorPower.map (k+1) (LinearMap.snd K B H)
        (ιMulti K (k+1) (Function.update (fun a => (f i a, (0 : H))) j v)) = 0
      rw [map_apply_ιMulti]
      let : Nontrivial (Fin (k+1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
      obtain ⟨a, ha⟩ := exists_ne j
      exact (ιMulti K (k+1)).map_coord_zero a (by simp [Function.update_of_ne ha])
    intro h
    change (⨆ i, W i) = ⊤ at h
    exact stabilizerKernel_ne_top hd (top_le_iff.mp (h ▸ hle))

end Pointwise

end
end BDD.GeneralDegree.CubicAlternative
