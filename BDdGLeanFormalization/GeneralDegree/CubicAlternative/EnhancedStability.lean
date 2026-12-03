module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.CubicExtension
public import BDdGLeanFormalization.GeneralDegree.Multiway.TiltExact
import Mathlib.Tactic

open exteriorPower Module Set

namespace BDD.GeneralDegree.CubicAlternative

open Multiway

@[expose] public section

universe u
variable {K H V W : Type u} [Field K] [AddCommGroup H] [Module K H]
  [FiniteDimensional K H] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- A split coordinate system with the motions in the fixed summand. -/
def motionSupportEquiv (K H : Type*) [Field K] [AddCommGroup H] [Module K H]
    (s m : ℕ) :
    (H × (Fin (s+m) → K)) ≃ₗ[K] ((H × (Fin s → K)) × (Fin m → K)) :=
  let E := (LinearEquiv.funCongrLeft K K (@finSumFinEquiv s m)).trans
    (LinearEquiv.sumArrowLequivProdArrow (Fin s) (Fin m) K K)
  ((LinearEquiv.refl K H).prodCongr E).trans
    (LinearEquiv.prodAssoc K H (Fin s → K) (Fin m → K)).symm

/-- The actual enhanced subspace is stable when all support vectors and all
motion directions lie in the fixed summand. -/
theorem enhancement_stable_of_support {s k c n : ℕ} {S : RankedTuple K H s k c}
    (P : PairFamily S) (v : Fin s → Fin n → K)
    (e : (H × (Fin n → K)) ≃ₗ[K] V × W)
    (hH : ∀ x : H, (e (x,0)).2 = 0) (hv : ∀ i, (e (0,v i)).2 = 0) :
    InvariantSubmodule.Stable (pointwiseAction K V W (k+2))
      ((P.enhancement v).map (exteriorPower.map (k+2) e.toLinearMap)) := by
  apply (stable_pointwiseAction_iff _).mpr
  intro g hg
  have hfix (x : V × W) (hx : x.2 = 0) : g x = x := by
    obtain ⟨x,y⟩ := x
    obtain rfl : y = 0 := hx
    exact hg x
  have hcomp : g.toLinearMap.comp
      (e.toLinearMap.comp (LinearMap.inl K H (Fin n → K))) =
      e.toLinearMap.comp (LinearMap.inl K H (Fin n → K)) :=
    LinearMap.ext fun x => hfix (e (x,0)) (hH x)
  apply (Submodule.map_le_iff_le_comap).mp
  rw [PairFamily.enhancement,Submodule.map_sup,Submodule.map_sup]
  apply sup_le
  · apply le_sup_of_le_left
    rw [Submodule.map_iSup,Submodule.map_iSup]
    simp only [RankCertificate.map_wedgePiece_equiv,RankedTuple.withComplement_planes,
      ← Submodule.map_comp,hcomp]
    exact le_rfl
  · apply le_sup_of_le_right
    simp only [Submodule.map_span]
    apply Submodule.span_mono
    rintro _ ⟨_,⟨_,⟨a,rfl⟩,rfl⟩,rfl⟩
    refine ⟨_,⟨a,rfl⟩,?_⟩
    dsimp only [PairFamily.transfer]
    simp only [map_sub,wedgeRight_natural]
    have hvec :
        (map (k+1) g.toLinearMap) ((map (k+1) e.toLinearMap)
          ((map (k+1) (LinearMap.inl K H (Fin n → K))) (P.vector a))) =
        (map (k+1) e.toLinearMap) ((map (k+1) (LinearMap.inl K H (Fin n → K))) (P.vector a)) := by
      simp only [← LinearMap.comp_apply, ← exteriorPower.map_comp, hcomp]
    change _ - _ =
      Hyperplane.wedgeRight (k+1) (g (e (0,v (P.i a)))) _ -
      Hyperplane.wedgeRight (k+1) (g (e (0,v (P.j a)))) _
    rw [hfix _ (hv (P.i a)),hfix _ (hv (P.j a)),hvec]
    rfl

theorem forward_enhancement_stable {s m : ℕ} (hs : 1 ≤ s) :
    InvariantSubmodule.Stable (pointwiseAction K ((Ax s → K) × (Fin s → K)) (Fin m → K) 3)
      (((PairFamily.forward (K := K) hs).enhancement
        (forwardDirections (show s ≤ s+m by omega))).map
          (exteriorPower.map 3 (motionSupportEquiv K (Ax s → K) s m).toLinearMap)) := by
  apply enhancement_stable_of_support
  · intro x
    rfl
  · intro i
    funext j
    change forwardDirections (show s ≤ s+m by omega) i (Fin.natAdd s j) = 0
    apply Pi.single_eq_of_ne
    intro h
    have he := congrArg Fin.val h
    simp at he
    omega

end
end BDD.GeneralDegree.CubicAlternative
