module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.RetainedSquares
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.RetainedPeel
import Mathlib.Tactic

open Module Set exteriorPower exteriorPower.Hyperplane ExteriorSquare

namespace BDD.GeneralDegree.CubicAlternative

open ExteriorOrbit UnitTransfer Multiway SmallBlocks

@[expose] public section

universe u
variable {K H B V : Type u} [Field K] [AddCommGroup H] [Module K H]
  [AddCommGroup B] [Module K B] [AddCommGroup V] [Module K V]

/-- Wedge-closed cubic background on an ordered placed seed. -/
noncomputable def retainedCubic {I : Type*}
    (X : I → Submodule K B) (f : B →ₗ[K] H) : Submodule K (⋀[K]^3 H) :=
  ⨆ i, wedgePiece ((X i).map f) 2

/-- Append a transverse axis outside the placed seed. -/
def retainInl (f : B →ₗ[K] H) : B →ₗ[K] (H×K) :=
  (LinearMap.inl K H K).comp f

theorem retainedCubic_map {I : Type*} (X : I → Submodule K B) (f : B →ₗ[K] H)
    (d : H ≃ₗ[K] V) :
    (retainedCubic X f).map (exteriorPower.map 3 d.toLinearMap) =
      retainedCubic X (d.toLinearMap.comp f) := by
  rw [retainedCubic,Submodule.map_iSup]
  apply iSup_congr
  intro i
  rw [RankCertificate.map_wedgePiece_equiv,Submodule.map_comp]

/-- The degree-three and degree-two pieces are the actual two traces of
the extended whole seed. -/
theorem retained_inside_product {I : Type*} (X : I → Submodule K B) (f : B →ₗ[K] H) :
    ((retainedCubic X f).prod (retainedSquare X f)).map (join 2) =
      retainedCubic X (retainInl f) := by
  rw [retainedCubic,retainedSquare,← iSup_prod_eq,Submodule.map_iSup]
  apply iSup_congr
  intro i
  rw [← ordinary_inside_template, ← Submodule.map_comp]
  rfl

/-- Rank with a whole placed group is independent of the ambient placement,
provided that the ordered seed embedding itself is preserved. -/
theorem retainedCubic_transport {I : Type*} [FiniteDimensional K V]
    (X : I → Submodule K B) (f : B →ₗ[K] H) (g : B →ₗ[K] V)
    (d : H ≃ₗ[K] V) (hf : Function.Injective f) (hg : Function.Injective g)
    {a c b r : ℕ} (h : CubicMixedRank (retainedCubic X f) a c b r) :
    CubicMixedRank (retainedCubic X g) a c b r := by
  obtain ⟨e,he⟩ := extend_embeddings d f g hf hg
  simpa only [retainedCubic_map,he] using h.map_equiv e

variable [Infinite K] [FiniteDimensional K H]

/-- Retained tangent groups use the already verified packed exterior-square
prefix on the actual ordered graph group. -/
theorem retained_tangent_peel {s m a c b x l : ℕ} (hm : 5 ≤ m)
    (hd : finrank K H = m+6) (hs : 2*s+2 ≤ m)
    (hr : 3*(a+x+s)+c ≤ (m+6).choose 2)
    (f : ((Ax s → K)×K) →ₗ[K] H) (hf : Function.Injective f)
    (hl : l+x ≤ (m+6).choose 3)
    (h : CubicMixedRank (retainedCubic (multiGraph K s).planes f) a c b l) :
    CubicMixedRank (retainedCubic (multiGraph K s).planes (retainInl f)) a c (b+x)
      (l+x+(3*(a+x+s)+c)) := by
  rw [← retained_inside_product]
  exact retained_cubic_peel (by omega) _ _ (by simpa only [hd] using hl) h
    (retained_tangent_squares hm hd hs hr f hf)

/-- The same shared-slot peel for the actual radial group; the right rank
is obtained from its pair lines, rather than its full cubic wedge spaces. -/
theorem retained_radial_peel {s n a c b x l : ℕ} (hn : 5 ≤ n)
    (hd : finrank K H = n)
    (hr : 3*(a+x)+c+s ≤ n.choose 2)
    (f : (Ax s → K) →ₗ[K] H) (hf : Function.Injective f)
    (hl : l+x ≤ n.choose 3)
    (h : CubicMixedRank (retainedCubic (forwardPlanes K) f) a c b l) :
    CubicMixedRank (retainedCubic (forwardPlanes K) (retainInl f)) a c (b+x)
      (l+x+(3*(a+x)+c+s)) := by
  rw [← retained_inside_product]
  exact retained_cubic_peel (by omega) _ _ (by simpa only [hd] using hl) h
    (retained_radial_squares (by omega) (by simpa only [hd] using hr) f hf)

end
end BDD.GeneralDegree.CubicAlternative
