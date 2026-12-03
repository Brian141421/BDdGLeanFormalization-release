module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.SquareAmbient
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.SquareAllocation
public import BDdGLeanFormalization.GeneralDegree.Multiway.DualPlacement
public import BDdGLeanFormalization.GeneralDegree.Multiway.Templates
import Mathlib.Tactic

open Module exteriorPower exteriorPower.Hyperplane ExteriorSquare

namespace BDD.GeneralDegree.CubicAlternative

open FixedRectangular SmallBlocks UnitTransfer Multiway

@[expose] public section

universe u
variable {K H : Type u} [Field K] [AddCommGroup H] [Module K H] [FiniteDimensional K H]

/-- The whole ordered annihilator tuple of a placed multiway square seed is
one translate of the reverse cone template. -/
theorem packed_multi_cone_orbit {k s : ℕ} (hs : 3 ≤ s) (hfit : 2*s+1 ≤ k+2+2)
    (hH : finrank K H = k+2+2) (f : ((Ax s → K) × K) →ₗ[K] H) (hf : Function.Injective f) :
    OrbitRelated (H := Dual K H) (V := Coord K (k+2+2)) (p := k+2)
      (⨆ i : Fin s, wedgePiece (((outside (forwardPlanes K i) 0).map f).dualAnnihilator) (k+1))
      (reverseTemplateAt K (k+2) 2 .cone s) := by
  let a := k+2-(s*2-3+2)
  let P := forwardTuple K (show 1 ≤ s by omega)
  let R := reverseTuple K (show 2 ≤ s by omega)
  let V := Coordinates K (Ax s → K) 1 × (Fin a → K)
  let X := Coordinates K (Ax s → K) a × (Fin 1 → K)
  have hV : finrank K V = k+2+2 := by
    have hx := ((P.common 1).withComplement a).ambient
    change finrank K V = _ at hx
    rw [hx]
    dsimp [a]
    omega
  have hX : finrank K X = k+2+2 := by
    have hx := ((R.common a).withComplement 1).ambient
    change finrank K X = _ at hx
    rw [hx]
    dsimp [a]
    omega
  let e : H ≃ₗ[K] V := LinearEquiv.ofFinrankEq _ _ (hH.trans hV.symm)
  let g : ((Ax s → K) × K) →ₗ[K] V := LinearMap.inl K (Coordinates K (Ax s → K) 1) (Fin a → K)
  let PP : X ≃ₗ[K] Dual K V := productPairing (dualCoordinates K s).symm 1 a
  let Q : Submodule K (⋀[K]^(k+2) X) :=
    ⨆ i, wedgePiece (((R.common a).withComplement 1).planes i) (k+1)
  have hp (i : Fin s) :
      (((R.common a).withComplement 1).planes i).map PP.toLinearMap =
        ((outside (forwardPlanes K i) 0).map g).dualAnnihilator := by
    have hr := productPairing_planes P R (dualCoordinates K s).symm
      (forward_reverse_pairing (K := K) (by omega : 2 ≤ s)) 1 a i
    have he : ((P.common 1).withComplement a).planes i =
        (outside (forwardPlanes K i) 0).map g := by
      rw [RankedTuple.withComplement_planes]
      change (outside (P.planes i) 0).map g = _
      rfl
    rw [he] at hr
    exact hr
  have hO : OrbitRelated (H := X) (V := Dual K V) Q
      (⨆ i : Fin s, wedgePiece (((outside (forwardPlanes K i) 0).map g).dualAnnihilator) (k+1)) := by
    refine ⟨PP,?_⟩
    dsimp only [Q]
    rw [Submodule.map_iSup]
    exact iSup_congr fun i =>
      (RankCertificate.map_wedgePiece_equiv _ _ _).trans (congrArg (fun L => wedgePiece L (k+1)) (hp i))
  have hD : s*2-3+2 ≤ k+2 := by omega
  have hnorm : reverseTemplateAt K (k+2) 2 .cone s = SmallBlocks.placePiece Q hX := by
    have hh : 2 ≤ 2+1 := by decide
    simp only [reverseTemplateAt,dite_eq_left hs,dite_eq_left hD,dite_eq_left hh]
    change (R.coneTemplate (q := k+2) (h := 2) hD hh) = _
    rw [R.cone_normal_form hD (by decide) (show a = _ from rfl)
      (by decide : 1 = 2+1-2) (by dsimp [a]; omega : k+1 = s*2-3+a+1) rfl hX]
    rfl
  rw [hnorm]
  have hg : Function.Injective g := fun _ _ h => congrArg Prod.fst h
  exact (embedded_dual_wedge_orbits (U := ((Ax s → K) × K)) e f g hf hg
    (fun i : Fin s => outside (forwardPlanes K i) 0) (k+1)).trans
      (hO.symm.trans (placePiece_related _ hX))

/-- Each grouped kind returns its own labelled replay orbit. -/
theorem packed_kind_cone_orbit [CharZero K] {k : ℕ} (hH : finrank K H = k+2+2)
    (hroom : 11 ≤ k+2+2) (b : LocalBlock) (hb : b.groupedSquareSupported = true)
    (hv : b.valid = true)
    (hfit : finrank K ((groupedKind b hb).seed K) ≤ k+2+2)
    (e : (groupedKind b hb).seed K →ₗ[K] H) (he : Function.Injective e) :
    OrbitRelated (H := Dual K H) (V := Coord K (k+2+2)) (p := k+2)
      (⨆ j : Fin (groupedKind b hb).count,
        wedgePiece (((squareKindPlanes K (groupedKind b hb) j).map e).dualAnnihilator) (k+1))
      (correlatedTemplateAt K (k+2) 2 .cone true b) := by
  cases b with
  | unit | reverseMulti => contradiction
  | four =>
    exact packed_cone_orbit (four K) (by omega) (by decide) hH e he
  | five =>
    have h := packed_cone_orbit (ofThree (SmallBlocks.Five.configuration K))
      (by omega) (by decide) hH e he
    have hp (j : Fin 3) : ((ofThree (SmallBlocks.Five.configuration K)).common 0).planes j =
        fivePlane K j := fiveConfiguration_planes K j
    simp only [hp] at h
    simp only [correlatedTemplateAt,fixedTemplateAt,groupedKind,squareKindPlanes,SquareKind.graph,fiveGraph]
    split
    · rename_i hf
      exact (by omega : False).elim
    · exact h
  | two =>
    have h := packed_cone_orbit (ofThree (SmallBlocks.Two.configuration K))
      (by omega) (by decide) hH e he
    have hp (j : Fin 4) : ((ofThree (SmallBlocks.Two.configuration K)).common 0).planes j =
        twoPlane K j := twoConfiguration_planes K j
    simp only [hp] at h
    exact h
  | multi s =>
    have hs : 3 ≤ s := of_decide_eq_true hv
    change finrank K (((Ax s → K) × K)) ≤ _ at hfit
    rw [Module.finrank_prod,Module.finrank_pi,Module.finrank_self] at hfit
    change Fintype.card (Fin (s*2)) + 1 ≤ _ at hfit
    rw [Fintype.card_fin] at hfit
    exact packed_multi_cone_orbit hs (by omega) hH e he

end
end BDD.GeneralDegree.CubicAlternative
