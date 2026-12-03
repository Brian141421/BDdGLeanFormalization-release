module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.FrozenFamily
public import BDdGLeanFormalization.GeneralDegree.Multiway.DualPlacement
import Mathlib.Tactic

open Module exteriorPower ExteriorSquare

namespace BDD.GeneralDegree.CubicAlternative

open Multiway SmallBlocks UnitTransfer FixedRectangular

@[expose] public section

universe u

/-- At height three the ordered annihilator tuple of a reverse multiway
tangent split is a forward common-line group in the cubic exterior power. -/
theorem reverseTangent_complement_model {K : Type u} [Field K] {s a : ℕ} (hs : 3 ≤ s)
    (vol : (⋀[K]^(finrank K (Coordinates K (Ax s → K) a × (Fin 1 → K)))
      (Coordinates K (Ax s → K) a × (Fin 1 → K))) ≃ₗ[K] K)
    (hd : ((s*2-3)+a+1)+3 = finrank K (Coordinates K (Ax s → K) a × (Fin 1 → K))) :
    let M := (reverseTuple K (s := s) (by omega)).tangentSplit a 1 3 (by decide) rfl
    let e := productPairing (dualCoordinates K s).symm a 1
    M.right.map (complementDuality vol hd).toLinearMap =
      (cubicGroup (H := Fin a → K) (((forwardTuple K (s := s) (by omega)).common 1).planes)).map
        (exteriorPower.map 3 e.toLinearMap) := by
  dsimp only
  let R := reverseTuple K (s := s) (by omega)
  let F := forwardTuple K (s := s) (by omega)
  let V := (R.common a).withComplement 1
  let W := (F.common 1).withComplement a
  change (⨆ i, wedgePiece (V.planes i) ((s*2-3)+a)).map
    (complementDuality vol hd).toLinearMap =
      (⨆ i, wedgePiece (((F.common 1).planes i).map
        (LinearMap.inl K _ (Fin a → K))) 2).map _
  rw [Submodule.map_iSup,Submodule.map_iSup]
  apply iSup_congr
  intro i
  have hP := productPairing_planes R F (dualCoordinates K s).symm
    (reverse_forward_pairing (K := K) (s := s) (by omega)) a 1 i
  have hW := (F.common 1).withComplement_planes a i
  rw [← hW,RankCertificate.map_wedgePiece_equiv,
    map_tangent_complementDuality vol hd _ (V.plane_dim i)]
  exact congrArg (fun U => wedgePiece U 2) hP.symm

/-- Pre-dual orbit placement works between different ambient presentations. -/
theorem annihilator_map_between {K H V : Type u} [Field K] [AddCommGroup H] [Module K H]
    [AddCommGroup V] [Module K V] (U : Submodule K H) (g : H ≃ₗ[K] V) :
    (U.map g.toLinearMap).dualAnnihilator = U.dualAnnihilator.map g.symm.dualMap.toLinearMap := by
  ext φ
  constructor
  · intro hφ
    refine ⟨g.dualMap φ, ?_, ?_⟩
    · apply (Submodule.mem_dualAnnihilator (g.dualMap φ)).mpr
      intro x hx
      exact ((Submodule.mem_dualAnnihilator φ).mp hφ) (g x) (Submodule.mem_map_of_mem hx)
    · apply LinearMap.ext
      intro x
      change φ (g (g.symm x)) = φ x
      rw [g.apply_symm_apply]
  · rintro ⟨ψ,hψ,rfl⟩
    apply (Submodule.mem_dualAnnihilator _).mpr
    rintro _ ⟨x,hx,rfl⟩
    simpa using ((Submodule.mem_dualAnnihilator ψ).mp hψ) x hx

/-- The placed ordered reverse tangent tuple has the canonical cubic
common-line orbit on the dual of the split ambient space. -/
theorem placed_reverseTangent_annihilator {K H : Type u} [Field K]
    [AddCommGroup H] [Module K H] {s a : ℕ} (hs : 3 ≤ s)
    (e : (Coordinates K (Ax s → K) a × (Fin 1 → K)) ≃ₗ[K] H) :
    let V := ((reverseTuple K (s := s) (by omega)).common a).withComplement 1
    OrbitRelated
      (cubicGroup (H := Fin a → K) (((forwardTuple K (s := s) (by omega)).common 1).planes))
      (⨆ i, wedgePiece ((V.planes i).map e.toLinearMap).dualAnnihilator 2) := by
  let R := reverseTuple K (s := s) (by omega)
  let F := forwardTuple K (s := s) (by omega)
  let V := (R.common a).withComplement 1
  let W := (F.common 1).withComplement a
  let f := productPairing (dualCoordinates K s).symm a 1
  refine ⟨f.trans e.symm.dualMap,?_⟩
  change (⨆ i, wedgePiece (((F.common 1).planes i).map (LinearMap.inl K _ (Fin a → K))) 2).map
      (exteriorPower.map 3 (f.trans e.symm.dualMap).toLinearMap) =
    ⨆ i, wedgePiece ((V.planes i).map e.toLinearMap).dualAnnihilator 2
  rw [Submodule.map_iSup]
  apply iSup_congr
  intro i
  have hp := productPairing_planes R F (dualCoordinates K s).symm
    (reverse_forward_pairing (K := K) (s := s) (by omega)) a 1 i
  rw [← (F.common 1).withComplement_planes a i,RankCertificate.map_wedgePiece_equiv]
  change wedgePiece ((W.planes i).map (e.symm.dualMap.toLinearMap.comp f.toLinearMap)) 2 = _
  rw [Submodule.map_comp,hp,annihilator_map_between]

/-- Realize a dual height-three split in the single ambient space used
by all slots, recording its ordered right tuple and complementary orbit. -/
theorem reverseTangent_replay_model {K H : Type u} [Field K] [CharZero K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H] {s a : ℕ} (hs : 3 ≤ s)
    (hn : finrank K H = s*2+a+1) :
    let k := (s*2-3)+a
    ∃ (M : SplitModel K H _ _
      (correlatedTemplateAt K (k+2) 3 .tangent true (.multi s))
      (correlatedTemplateAt K (k+2) 2 .cone true (.multi s))
      (s*((k+1)*3+1)-loss s) true)
      (W : Fin s → Submodule K H),
      (∀ i, finrank K (W i) = k+1) ∧ M.right = (⨆ i, wedgePiece (W i) k) ∧
      OrbitRelated
        (cubicGroup (H := Fin a → K) (((forwardTuple K (s := s) (by omega)).common 1).planes))
        (⨆ i, wedgePiece (W i).dualAnnihilator 2) := by
  dsimp only
  let R := reverseTuple K (s := s) (by omega)
  let V := (R.common a).withComplement 1
  let M := R.tangentSplit a 1 3 (by decide) rfl
  let k := s*2-3+a
  have hp : R.tangentTemplate (q := k+2) (h := 3) (by dsimp [k]; omega) (by decide) =
      correlatedTemplateAt K (k+2) 3 .tangent true (.multi s) := by
    simp only [correlatedTemplateAt, reverseTemplateAt, ite_true, dite_eq_left hs]
    rw [dite_eq_left (show s*2-3+1 ≤ k+2 by dsimp [k]; omega)]
    rfl
  have hc : R.coneTemplate (q := k+2) (h := 2) (by dsimp [k]; omega) (by decide) =
      correlatedTemplateAt K (k+2) 2 .cone true (.multi s) := by
    simp only [correlatedTemplateAt, reverseTemplateAt, ite_true, dite_eq_left hs]
    rw [dite_eq_left (show s*2-3+2 ≤ k+2 by dsimp [k]; omega)]
    rfl
  let N : SplitModel K (Coordinates K (Ax s → K) a × (Fin 1 → K)) _ _
      (correlatedTemplateAt K (k+2) 3 .tangent true (.multi s))
      (correlatedTemplateAt K (k+2) 2 .cone true (.multi s))
      (s*((k+1)*3+1)-loss s) true :=
    ⟨M.left,M.right,hp ▸ M.parentOrbit,M.right_dim,fun h => hc ▸ M.childOrbit h⟩
  let e : (Coordinates K (Ax s → K) a × (Fin 1 → K)) ≃ₗ[K] H :=
    LinearEquiv.ofFinrankEq _ _ (by rw [V.ambient,hn]; omega)
  refine ⟨N.place e,fun i => (V.planes i).map e.toLinearMap,?_,?_,?_⟩
  · intro i
    rw [e.finrank_map_eq]
    exact V.plane_dim i
  · change (⨆ i, wedgePiece (V.planes i) k).map (exteriorPower.map (k+1) e.toLinearMap) = _
    simp only [Submodule.map_iSup,RankCertificate.map_wedgePiece_equiv]
    rfl
  · exact placed_reverseTangent_annihilator hs e

end
end BDD.GeneralDegree.CubicAlternative
