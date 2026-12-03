module

public import BDdGLeanFormalization.Stationarity
public import BDdGLeanFormalization.QuotientDetector

/-!
# Exterior fixed-background rank extension
-/

open Module PolynomialRank

namespace exteriorPower

public section

variable {K B H m : Type*} [Field K] [AddCommGroup B] [Module K B]
  [AddCommGroup H] [Module K H] {q : ℕ}

/-- The exterior quotient action transported to the coordinates used by polynomial matrices. -/
noncomputable def quotientCoordinateAction (Q : Submodule K (⋀[K]^q (B × H)))
    (hQ : InvariantSubmodule.Stable (pointwiseAction K B H q) Q)
    (coord : ((⋀[K]^q (B × H)) ⧸ Q) ≃ₗ[K] (m → K))
    (g : {g : (B × H) ≃ₗ[K] (B × H) // ∀ b : B, g (b, 0) = (b, 0)}) :
    (m → K) ≃ₗ[K] (m → K) :=
  coord.symm.trans ((quotientPointwiseEquiv Q hQ g).trans coord)

theorem quotientCoordinateAction_apply (Q : Submodule K (⋀[K]^q (B × H)))
    (hQ : InvariantSubmodule.Stable (pointwiseAction K B H q) Q)
    (coord : ((⋀[K]^q (B × H)) ⧸ Q) ≃ₗ[K] (m → K))
    (g : {g : (B × H) ≃ₗ[K] (B × H) // ∀ b : B, g (b, 0) = (b, 0)})
    (x : (⋀[K]^q (B × H)) ⧸ Q) :
    quotientCoordinateAction Q hQ coord g (coord x) =
      coord (InvariantSubmodule.quotientAction (pointwiseAction K B H q) Q hQ g x) := by
  simp only [quotientCoordinateAction, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rfl

variable [FiniteDimensional K B] [FiniteDimensional K H]
variable {I σ c : Type*} (F : Families K I σ m c)

/-- A single admissible transverse cofactor in the target family gives the detector hypothesis
for the exterior quotient, and fixes the target dimension. -/
theorem cofactor_detects (Q : Submodule K (⋀[K]^q (B × H)))
    (hQ : InvariantSubmodule.Stable (pointwiseAction K B H q) Q) (hQt : Q ≠ ⊤)
    (coord : ((⋀[K]^q (B × H)) ⧸ Q) ≃ₗ[K] (m → K))
    (hq : q ≤ finrank K H) (j : I) (Z : Submodule K (B × H))
    (hZ : Disjoint Z (LinearMap.ker (LinearMap.snd K B H))) (hZd : finrank K Z = q + 1)
    (y : σ → K) (hy : y ∈ F.admissible j)
    (himage : colSpace (F.matrix j) y =
      ((LinearMap.range (map q Z.subtype)).map Q.mkQ).map coord.toLinearMap) :
    F.dim j = q + 1 ∧ F.Detects (quotientCoordinateAction Q hQ coord) j
      (finrank K ((⋀[K]^q (B × H)) ⧸ Q)) := by
  obtain ⟨hCdim, hC⟩ := exterior_quotient_detector hq Z hZ Q hQ hQt
  have hj := F.finrank_piece j y hy
  rw [himage, coord.finrank_map_eq, hCdim, hZd, Nat.choose_succ_self_right] at hj
  refine ⟨hj.symm, fun A hA hsmall => ⟨y, hy, ?_⟩⟩
  let A' := A.comap coord.toLinearMap
  have hmap : A'.map coord.toLinearMap = A :=
    Submodule.map_comap_eq_of_surjective coord.surjective A
  have hdim : finrank K A = finrank K A' := hmap ▸ coord.finrank_map_eq A'
  have hproper : A' ≠ ⊤ := by
    intro he
    rw [hdim, he, finrank_top] at hsmall
    exact (lt_irrefl _) hsmall
  have hstable : InvariantSubmodule.Stable
      (InvariantSubmodule.quotientAction (pointwiseAction K B H q) Q hQ) A' := by
    intro g x hx
    have hg : (quotientCoordinateAction Q hQ coord g) (coord x) ∈ A := hA g hx
    rw [quotientCoordinateAction_apply] at hg
    exact hg
  have hd := Submodule.disjoint_map coord.injective (hC A' hstable hproper).symm
  rwa [hmap, ← himage] at hd

variable [Infinite K] [Fintype I] [DecidableEq I] [Fintype m] [Fintype c]

/-- Fixed-background cofactor extension for polynomial data in coordinates on the quotient.
The target witness is a transverse cofactor and all family images use the same quotient action. -/
theorem fixed_background_cofactor_extension (Q : Submodule K (⋀[K]^q (B × H)))
    (hQ : InvariantSubmodule.Stable (pointwiseAction K B H q) Q) (hQt : Q ≠ ⊤)
    (coord : ((⋀[K]^q (B × H)) ⧸ Q) ≃ₗ[K] (m → K))
    (hρ : F.StableImages (quotientCoordinateAction Q hQ coord))
    (hq : q ≤ finrank K H) (j : I) (Z : Submodule K (B × H))
    (hZ : Disjoint Z (LinearMap.ker (LinearMap.snd K B H))) (hZd : finrank K Z = q + 1)
    (y : σ → K) (hy : y ∈ F.admissible j)
    (himage : colSpace (F.matrix j) y =
      ((LinearMap.range (map q Z.subtype)).map Q.mkQ).map coord.toLinearMap)
    (d : I → ℕ) (J : Set I) (hj : j ∈ J) (hJ : ∀ i, 0 < d i → i ∈ J)
    {P R t : ℕ} (hP : ∀ i ∈ J, F.dim i ≤ P) (hR : R ≤ finrank K Q + F.rank d)
    (ht : 0 < t) (hcut : R + (t - 1) * (q + 1) + P * q < finrank K (⋀[K]^q (B × H))) :
    R + t * (q + 1) ≤ finrank K Q + F.rank (d + Pi.single j t) := by
  obtain ⟨hdim, hD⟩ := cofactor_detects F Q hQ hQt coord hq j Z hZ hZd y hy himage
  rw [← hdim]
  apply F.certified_extension_with_background _ hρ j hD d J hj (by rw [hdim]; omega) hJ hP hR ht
  rw [hdim, Nat.add_sub_cancel, Nat.add_comm (finrank K Q), Q.finrank_quotient_add_finrank]
  exact hcut

end

end exteriorPower
