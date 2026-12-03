module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.QuarticMarkedPrefix
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.FourTangentReplay
import Mathlib.Tactic

open Module exteriorPower ExteriorSquare

namespace BDD.GeneralDegree.CubicAlternative

open Multiway SmallBlocks UnitTransfer FixedRectangular

@[expose] public section

universe u

set_option maxHeartbeats 850000 in
/-- Height-four canonical FOUR split and one shared orbit map to its
quartic annihilator tuple with two common coordinates. -/
theorem complementaryFourQuartic_model {K H : Type u} [Field K] [CharZero K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H] {b : ℕ}
    (hn : finrank K H = (2+b)+5) :
    ∃ (M : SplitModel K H _ _
      (correlatedTemplateAt K ((2+b)+2) 4 .tangent true .four)
      (correlatedTemplateAt K ((2+b)+2) 3 .cone true .four)
      (2*(((2+b)+1)*4+1)-4) true)
      (W : Fin 2 → Submodule K H),
      (∀ i, finrank K (W i) = (2+b)+1) ∧ M.right = (⨆ i, wedgePiece (W i) (2+b)) ∧
      OrbitRelated
        (⨆ i, wedgePiece ((((forwardTuple K (s := 2) (by decide)).common 2).withComplement (b+1)).planes i) 3)
        (⨆ i, wedgePiece (W i).dualAnnihilator 3) := by
  let S := four K
  let U := Coordinates K (Ax 2 → K) (2+(b+1))
  let E := S.extended 2 (b+1)
  have hdim : finrank K U = (2+b)+5 := by
    have d := E.ambient
    change finrank K U = _ at d
    omega
  let N := S.dualTangent_split 2 b
  let f : Dual K U ≃ₗ[K] H :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Subspace.dual_finrank_eq,hdim,hn])
  let B := N.place f
  have hp : S.dualTangentTemplate (q := (2+b)+2) (h := 4) (by omega) (by decide) =
      correlatedTemplateAt K ((2+b)+2) 4 .tangent true .four := by
    simp [correlatedTemplateAt,fixedTemplateAt,Configuration.template,S,
      show 3 ≤ 2+b+2 by omega]
  have hc : S.dualConeTemplate (q := (2+b)+2) (h := 3) (by omega) (by decide) =
      correlatedTemplateAt K ((2+b)+2) 3 .cone true .four := by
    simp [correlatedTemplateAt,fixedTemplateAt,Configuration.template,S,
      show 4 ≤ 2+b+2 by omega]
  let M : SplitModel K H _ _ (correlatedTemplateAt K ((2+b)+2) 4 .tangent true .four)
      (correlatedTemplateAt K ((2+b)+2) 3 .cone true .four) (2*(((2+b)+1)*4+1)-4) true :=
    ⟨B.left,B.right,hp ▸ B.parentOrbit,B.right_dim,fun yes => hc ▸ B.childOrbit yes⟩
  let W (i : Fin 2) := ((E.planes i).dualAnnihilator).map f.toLinearMap
  have wd (i : Fin 2) : finrank K (W i) = (2+b)+1 := by
    have d := Subspace.finrank_add_finrank_dualAnnihilator_eq (E.planes i)
    change _ + _ = finrank K U at d
    rw [hdim,E.plane_dim i] at d
    change 4 + finrank K (E.planes i).dualAnnihilator = (2+b)+5 at d
    have he : finrank K (E.planes i).dualAnnihilator = (2+b)+1 := by omega
    exact (f.finrank_map_eq _).trans he
  have wright : M.right = (⨆ i, wedgePiece (W i) (2+b)) := by
    change (⨆ i : Fin 2, wedgePiece (E.planes i).dualAnnihilator (2+b)).map _ = _
    rw [Submodule.map_iSup]
    exact iSup_congr fun i => RankCertificate.map_wedgePiece_equiv _ _ _
  refine ⟨M,W,wd,wright,?_⟩
  let V := Coordinates K (Ax 2 → K) 2
  let P := ((forwardTuple K (s := 2) (by decide)).common 2).planes
  let g := complementIncl (K := K) (H := Ax 2 → K) 2 (b+1)
  let e : (V × (Fin (b+1) → K)) ≃ₗ[K] U :=
    LinearEquiv.ofFinrankEq _ _ (by
      have hv : finrank K V = 6 := by
        change finrank K (((Ax 2 → K) × K) × K) = 6
        rw [Module.finrank_prod,Module.finrank_prod,finrank_coord,finrank_self]
      rw [Module.finrank_prod,hv,finrank_coord,hdim]
      omega)
  have p (i : Fin 2) : (P i).map g = E.planes i := by
    rw [Configuration.extended_planes_map S 2 (b+1)]
    congr 1
    change exteriorPower.Hyperplane.outside (exteriorPower.Hyperplane.outside (forwardPlanes K i) 0) 0 =
      exteriorPower.Hyperplane.outside (exteriorPower.Hyperplane.outside (Four.planes K i) 0) 0
    rw [fourPlanes_forward]
  let pairing := (Module.evalEquiv K U).trans f.symm.dualMap
  have hpairs (i : Fin 2) : (E.planes i).map pairing.toLinearMap = (W i).dualAnnihilator := by
    rw [SmallBlocks.annihilator_map_between, Subspace.dualAnnihilator_dualAnnihilator_eq]
    exact Submodule.map_comp _ _ _
  have final : OrbitRelated (⨆ i, wedgePiece ((P i).map g) 3)
      (⨆ i, wedgePiece (W i).dualAnnihilator 3) := by
    refine ⟨pairing,?_⟩
    rw [Submodule.map_iSup]
    exact iSup_congr fun i => (RankCertificate.map_wedgePiece_equiv _ _ _).trans
      (congrArg (fun Q => wedgePiece Q 3) (by rw [p,hpairs]))
  have placements := embedded_wedge_orbits e (LinearMap.inl K V _) g LinearMap.inl_injective
    (complementIncl_injective 2 (b+1)) P 3
  have same (i : Fin 2) :
      (((forwardTuple K (s := 2) (by decide)).common 2).withComplement (b+1)).planes i =
        (P i).map (LinearMap.inl K V (Fin (b+1) → K)) :=
    ((forwardTuple K (s := 2) (by decide)).common 2).withComplement_planes (b+1) i
  simp_rw [same]
  exact placements.trans final

end
end BDD.GeneralDegree.CubicAlternative
