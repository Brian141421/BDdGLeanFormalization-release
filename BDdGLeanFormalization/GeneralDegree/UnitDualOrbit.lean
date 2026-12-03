module

public import BDdGLeanFormalization.ExteriorDuality
public import BDdGLeanFormalization.GeneralDegree.ExteriorOrbitFamilies
public import BDdGLeanFormalization.GeneralDegree.UnitSeed
import Mathlib.Tactic

/-! # Pre-dual exterior orbit transport -/

open Module exteriorPower

namespace BDD.GeneralDegree.UnitTransfer

@[expose] public section

variable {K H : Type*} [Field K] [AddCommGroup H] [Module K H]

/-- Moving a plane before annihilation acts on its annihilator by the
contragredient representation. -/
theorem annihilator_map_equiv (U : Submodule K H) (g : H ≃ₗ[K] H) :
    (U.map g.toLinearMap).dualAnnihilator = U.dualAnnihilator.map g.symm.dualMap.toLinearMap := by
  ext φ
  constructor
  · intro hφ
    refine ⟨g.dualMap φ, ?_, g.dualMap.symm_apply_apply φ⟩
    apply (Submodule.mem_dualAnnihilator (g.dualMap φ)).mpr
    intro x hx
    exact ((Submodule.mem_dualAnnihilator φ).mp hφ) (g x) (Submodule.mem_map_of_mem hx)
  · rintro ⟨ψ, hψ, rfl⟩
    apply (Submodule.mem_dualAnnihilator _).mpr
    rintro _ ⟨x, hx, rfl⟩
    simpa using ((Submodule.mem_dualAnnihilator ψ).mp hψ) x hx

/-- Every dual change of basis is the contragredient of a change of basis
on the original ambient space. Only the latter is needed as a polynomial
parameter. -/
theorem contragredient_surjective [FiniteDimensional K H] :
    Function.Surjective (fun g : H ≃ₗ[K] H => g.symm.dualMap) := by
  intro g
  let D := Module.evalEquiv K H
  let v := (D.trans g.dualMap).trans D.symm
  refine ⟨v.symm, ?_⟩
  apply LinearEquiv.ext
  intro φ
  apply LinearMap.ext
  intro x
  change φ (D.symm (g.dualMap (D x))) = g φ x
  rw [Module.apply_evalEquiv_symm_apply]
  rfl

variable [FiniteDimensional K H]

/-- The complement-dual orbit of each tangent tuple is exactly the orbit of
its annihilator tuple, with one automorphism covering the entire tuple. -/
theorem tangent_tuple_dual_orbit {I : Type*} {k l : ℕ}
    (vol : (⋀[K]^(finrank K H) H) ≃ₗ[K] K) (hd : (k+1)+(l+1) = finrank K H)
    (W : I → Submodule K H) (hW : ∀ i, finrank K (W i) = k+1)
    (g : Module.Dual K H ≃ₗ[K] Module.Dual K H) :
    ∃ f : H ≃ₗ[K] H,
      ((⨆ i, wedgePiece ((W i).map f.toLinearMap) k)).map
        (complementDuality vol hd).toLinearMap =
      (⨆ i, wedgePiece (((W i).dualAnnihilator).map g.toLinearMap) l) := by
  obtain ⟨f,hf⟩ := contragredient_surjective g
  change f.symm.dualMap = g at hf
  refine ⟨f, ?_⟩
  rw [Submodule.map_iSup]
  apply iSup_congr
  intro i
  rw [map_tangent_complementDuality vol hd _ ((f.finrank_map_eq _).trans (hW i)),
    annihilator_map_equiv, hf]

def splitCoordinates (K : Type*) [Field K] :
    (Fin 8 → K) ≃ₗ[K] ((Fin 4 → K) × (Fin 4 → K)) :=
  (LinearEquiv.funCongrLeft K K (@finSumFinEquiv 4 4)).trans
    (LinearEquiv.sumArrowLequivProdArrow (Fin 4) (Fin 4) K K)

def rotateCoordinates (K : Type*) [Field K] :
    ((Fin 4 → K) × (Fin 4 → K)) ≃ₗ[K] ((Fin 4 → K) × (Fin 4 → K)) where
  toFun x := (-x.2,x.1)
  invFun x := (x.2,-x.1)
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by ext i <;> simp [add_comm]
  map_smul' c x := by ext i <;> simp

/-- The symplectic identification of the local eight-dimensional space with
its dual. With this identification, the three ordered seed planes are
their own annihilators. -/
noncomputable def seedDualEquiv (K : Type*) [Field K] :
    (Fin 8 → K) ≃ₗ[K] Module.Dual K (Fin 8 → K) :=
  (((splitCoordinates K).trans (rotateCoordinates K)).trans (splitCoordinates K).symm).trans
    (Pi.basisFun K (Fin 8)).dualBasis.equivFun.symm

private theorem seedDualEquiv_at (K : Type*) [Field K] (x : Fin 8 → K)
    (j : Fin 4 ⊕ Fin 4) :
    seedDualEquiv K x (Pi.basisFun K (Fin 8) (finSumFinEquiv j)) =
      match j with
      | .inl i => -x (Fin.natAdd 4 i)
      | .inr i => x (Fin.castAdd 4 i) := by
  let b := Pi.basisFun K (Fin 8)
  let y := rotateCoordinates K (splitCoordinates K x)
  have he := (Basis.dualBasis_equivFun b (seedDualEquiv K x) (finSumFinEquiv j)).symm
  rw [show seedDualEquiv K x = b.dualBasis.equivFun.symm ((splitCoordinates K).symm y) from rfl,
    LinearEquiv.apply_symm_apply] at he
  change (b.dualBasis.equivFun.symm ((splitCoordinates K).symm y)) (b (finSumFinEquiv j)) = _
  rw [he]
  change (LinearEquiv.sumArrowLequivProdArrow (Fin 4) (Fin 4) K K).symm y
    (finSumFinEquiv.symm (finSumFinEquiv j)) = _
  rw [Equiv.symm_apply_apply]
  cases j
  · rw [LinearEquiv.sumArrowLequivProdArrow_symm_apply_inl]
    rfl
  · rw [LinearEquiv.sumArrowLequivProdArrow_symm_apply_inr]
    rfl

private theorem seedDualEquiv_E (K : Type*) [Field K] (x : Fin 8 → K) (i : Fin 4) :
    seedDualEquiv K x (seedE K i) = -x (Fin.natAdd 4 i) := by
  have he := seedDualEquiv_at K x (Sum.inl i)
  rwa [Pi.basisFun_apply, finSumFinEquiv_apply_left] at he

private theorem seedDualEquiv_F (K : Type*) [Field K] (x : Fin 8 → K) (i : Fin 4) :
    seedDualEquiv K x (seedF K i) = x (Fin.castAdd 4 i) := by
  have he := seedDualEquiv_at K x (Sum.inr i)
  rwa [Pi.basisFun_apply, finSumFinEquiv_apply_right] at he

theorem seedPlane_dual (K : Type*) [Field K] (p : Fin 3) :
    (seedPlane K p).map (seedDualEquiv K).toLinearMap = (seedPlane K p).dualAnnihilator := by
  have h0 (i j : Fin 4) : seedDualEquiv K (seedFrame K p i) (seedFrame K p j) = 0 := by
    fin_cases p
    · change seedDualEquiv K (seedE K i) (seedE K j) = 0
      rw [seedDualEquiv_E]
      fin_cases i <;> fin_cases j <;> norm_num [seedE, Pi.single_apply, Fin.ext_iff, Fin.natAdd, Fin.castLE]
    · change seedDualEquiv K (seedF K i) (seedF K j) = 0
      rw [seedDualEquiv_F]
      fin_cases i <;> fin_cases j <;> norm_num [seedF, Pi.single_apply, Fin.ext_iff, Fin.natAdd, Fin.castAdd]
    · change seedDualEquiv K (seedE K i + seedF K i) (seedE K j + seedF K j) = 0
      rw [map_add, seedDualEquiv_E, seedDualEquiv_F, Pi.add_apply, Pi.add_apply]
      fin_cases i <;> fin_cases j <;>
        norm_num [seedE, seedF, Pi.single_apply, Fin.ext_iff, Fin.natAdd, Fin.castLE, Fin.castAdd]
  apply Submodule.eq_of_le_of_finrank_le
  · rw [Submodule.map_le_iff_le_comap]
    conv_lhs => rw [seedPlane]
    rw [Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    apply (Submodule.mem_dualAnnihilator _).mpr
    have hk : seedPlane K p ≤ LinearMap.ker (seedDualEquiv K (seedFrame K p i)) := by
      rw [seedPlane, Submodule.span_le]
      rintro _ ⟨j,rfl⟩
      exact h0 i j
    exact fun w hw => hk hw
  · rw [LinearEquiv.finrank_map_eq, seedPlane_finrank]
    have hd := Subspace.finrank_add_finrank_dualAnnihilator_eq (seedPlane K p)
    rw [seedPlane_finrank, Module.finrank_pi, Fintype.card_fin] at hd
    omega

end

end BDD.GeneralDegree.UnitTransfer
