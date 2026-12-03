module

public import BDdGLeanFormalization.GeneralDegree.ExteriorOrbitFamilies
public import BDdGLeanFormalization.Stationarity
import Mathlib.Tactic

/-! Extend an existing actual orbit witness without applying a fresh rectangle. -/

open Module exteriorPower PolynomialRank PolynomialRank.Families Set

namespace BDD.GeneralDegree.CubicAlternative

open ExteriorOrbit

@[expose] public section

variable {K H I ι : Type*} [Field K] [Infinite K] [AddCommGroup H] [Module K H]
    [FiniteDimensional K H] [Fintype I] [DecidableEq I] [Fintype ι] [LinearOrder ι]

omit [Infinite K] [Fintype I] [DecidableEq I] in
private theorem orbit_spanAt {p : ℕ} (b : Basis ι K H)
    (Q : I → Submodule K (⋀[K]^p H)) (d : I → ℕ)
    (g : Slot d → H ≃ₗ[K] H) :
    let x : Slot d × ι × ι → K := fun ij => LinearMap.toMatrix b b (g ij.1).toLinearMap ij.2.1 ij.2.2
    (families b Q).spanAt Sigma.fst x =
      (orbitSum (Q ∘ Sigma.fst) g).map (b.exteriorPower p).equivFun.toLinearMap := by
  dsimp only
  rw [Families.spanAt,orbitSum,Submodule.map_iSup]
  refine iSup_congr fun s => ?_
  rw [show (families b Q).matrix s.1 = polynomial b (Q s.1) from rfl,
    colSpace_polynomial]
  let E := (b.exteriorPower p).equivFun
  change ((Q s.1).map (exteriorPower.map p (atMatrix b
    (fun ij => LinearMap.toMatrix b b (g s).toLinearMap ij.1 ij.2)))).map E.toLinearMap =
      ((Q s.1).map (exteriorPower.map p (g s).toLinearMap)).map E.toLinearMap
  rw [atMatrix_coordinates]

/-- If a prescribed rank has already been realized, the stationarity
cutoff extends it by the full dimensions of the new copies of a label.
The cuts use dimensions of the actual orbit families. -/
theorem orbit_prefix_extension {p R t P : ℕ} (b : Basis ι K H)
    (Q : I → Submodule K (⋀[K]^p H)) (d : I → ℕ) (j : I)
    (hp : p ≤ finrank K H) (hdim : 0 < finrank K (Q j)) (ht : 0 < t)
    (hP : ∀ i, i = j ∨ 0 < d i → finrank K (Q i) ≤ P)
    (g : Slot d → H ≃ₗ[K] H) (hg : R ≤ finrank K (orbitSum (Q ∘ Sigma.fst) g))
    (hcut : R+(t-1)*finrank K (Q j)+P*(finrank K (Q j)-1) < (finrank K H).choose p) :
    ∃ g' : Slot (d + Pi.single j t) → H ≃ₗ[K] H,
      R+t*finrank K (Q j) ≤ finrank K (orbitSum (Q ∘ Sigma.fst) g') := by
  let F := families b Q
  let w : Slot d × ι × ι → K := fun ij => LinearMap.toMatrix b b (g ij.1).toLinearMap ij.2.1 ij.2.2
  have h := F.finrank_spanAt_le (Sigma.fst : Slot d → I) w
  change finrank K (F.spanAt (Sigma.fst : Slot d → I) w) ≤ F.rank d at h
  rw [show F.spanAt (Sigma.fst : Slot d → I) w = _ from orbit_spanAt b Q d g,
    (b.exteriorPower p).equivFun.finrank_map_eq] at h
  let J : Set I := {i | i = j ∨ 0 < d i}
  have hr : R+t*finrank K (Q j) ≤ F.rank (d+Pi.single j t) :=
    F.certified_extension (action b p) (stable b Q) j (detects b hp Q j) d J
      (Or.inl rfl) hdim (fun i hi => Or.inr hi) hP (hg.trans h) ht hcut
  let d' := d+Pi.single j t
  let l : Slot d' → I := Sigma.fst
  obtain ⟨x,hx,hxrank⟩ := ((F.generic_configAdmissible l).and (F.generic_configRank l)).exists
  let g' : Slot d' → H ≃ₗ[K] H := fun s => atEquiv b (fun ij => x (s,ij)) (hx s)
  refine ⟨g',?_⟩
  have he : F.spanAt l x = (orbitSum (Q ∘ l) g').map (b.exteriorPower p).equivFun.toLinearMap := by
    rw [Families.spanAt,orbitSum,Submodule.map_iSup]
    refine iSup_congr fun s => ?_
    rw [show F.matrix (l s) = polynomial b (Q (l s)) from rfl,colSpace_polynomial]
    rfl
  rw [he,(b.exteriorPower p).equivFun.finrank_map_eq] at hxrank
  exact hr.trans_eq hxrank.symm

end
end BDD.GeneralDegree.CubicAlternative
