module

public import BDdGLeanFormalization.GeneralDegree.UnitOrbitTransport
public import BDdGLeanFormalization.GeneralDegree.UnitDualOrbit

/-! # Duality of the ordered extended unit planes -/

open Module exteriorPower.Hyperplane
namespace BDD.GeneralDegree.UnitTransfer

@[expose] public section

universe u
variable {K H V : Type u} [Field K] [AddCommGroup H] [Module K H]
  [AddCommGroup V] [Module K V]

theorem mem_commonLine (W : Submodule K H) (x : H × K) :
    x ∈ outside W 0 ↔ x.1 ∈ W := by
  rw [outside, Submodule.mem_sup]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, z, hz, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
    simpa using hy
  · intro hx
    refine ⟨(x.1,0), ⟨x.1,hx,rfl⟩, (0,x.2), ?_, ?_⟩
    · exact Submodule.mem_span_singleton.mpr ⟨x.2, by simp⟩
    · simp

theorem mem_complement (W : Submodule K H) (x : H × K) :
    x ∈ W.map (LinearMap.inl K H K) ↔ x.1 ∈ W ∧ x.2 = 0 := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨hy,rfl⟩
  · rintro ⟨hx,hz⟩
    exact ⟨x.1,hx,Prod.ext rfl hz.symm⟩

/-- Adjoin the pairing of the new scalar coordinates to the existing pairing. -/
def dualExtend (e : V ≃ₗ[K] Dual K H) : (V × K) ≃ₗ[K] Dual K (H × K) :=
  (e.prodCongr (LinearMap.ringLmapEquivSelf K K K).symm).trans
    (dualProdDualEquivDual K H K)

@[simp] theorem dualExtend_apply (e : V ≃ₗ[K] Dual K H) (x : V × K) (y : H × K) :
    dualExtend e x y = e x.1 y.1 + x.2 * y.2 := by
  simp [dualExtend, mul_comm]

theorem dualExtend_common (e : V ≃ₗ[K] Dual K H) (W : Submodule K H) (U : Submodule K V)
    (hu : U.map e.toLinearMap = W.dualAnnihilator) :
    (U.map (LinearMap.inl K V K)).map (dualExtend e).toLinearMap =
      (outside W 0).dualAnnihilator := by
  ext φ
  obtain ⟨x,rfl⟩ := (dualExtend e).surjective φ
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, mem_complement,
    Submodule.mem_dualAnnihilator]
  simp only [mem_commonLine, dualExtend_apply]
  have hmem : x.1 ∈ U ↔ ∀ w ∈ W, e x.1 w = 0 := by
    rw [← Submodule.mem_dualAnnihilator, ← hu, Submodule.mem_map_equiv, e.symm_apply_apply]
  constructor
  · rintro ⟨hx,hz⟩ y hy
    simp [hz,hmem.mp hx _ hy]
  · intro h
    refine ⟨hmem.mpr (fun w hw => ?_), ?_⟩
    · simpa using h (w,0) hw
    · simpa using h (0,1) W.zero_mem

theorem dualExtend_complement (e : V ≃ₗ[K] Dual K H) (W : Submodule K H) (U : Submodule K V)
    (hu : U.map e.toLinearMap = W.dualAnnihilator) :
    (outside U 0).map (dualExtend e).toLinearMap =
      (W.map (LinearMap.inl K H K)).dualAnnihilator := by
  ext φ
  obtain ⟨x,rfl⟩ := (dualExtend e).surjective φ
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, mem_commonLine,
    Submodule.mem_dualAnnihilator]
  simp only [mem_complement, dualExtend_apply]
  have hmem : x.1 ∈ U ↔ ∀ w ∈ W, e x.1 w = 0 := by
    rw [← Submodule.mem_dualAnnihilator, ← hu, Submodule.mem_map_equiv, e.symm_apply_apply]
  constructor
  · rintro hx y ⟨hy,hz⟩
    simp [hz,hmem.mp hx _ hy]
  · intro h
    exact hmem.mpr fun w hw => by simpa using h (w,0) ⟨hw,rfl⟩

variable (K) [CharZero K]

noncomputable def dualCommon :
    (l : ℕ) → Coordinates K (Fin 8 → K) (0+l) ≃ₗ[K] Dual K (Coordinates K (Fin 8 → K) l)
  | 0 => seedDualEquiv K
  | l+1 => by
    change (Coordinates K (Fin 8 → K) (0+l) × K) ≃ₗ[K]
      Dual K (Coordinates K (Fin 8 → K) l × K)
    exact dualExtend (dualCommon l)

private theorem dualCommon_planes (l : ℕ) (i : Fin 3) :
    ((extendedConfiguration K 0 l).planes i).map (dualCommon K l).toLinearMap =
      ((extendedConfiguration.common K l).planes i).dualAnnihilator := by
  induction l with
  | zero => exact seedPlane_dual K i
  | succ l ih =>
    exact dualExtend_common (dualCommon K l) _ _ ih

/-- The explicit extended pairing exchanges common and complementary coordinates. -/
noncomputable def extendedDual (l : ℕ) :
    (j : ℕ) → Coordinates K (Fin 8 → K) (j+l) ≃ₗ[K]
      Dual K (Coordinates K (Fin 8 → K) (l+j))
  | 0 => dualCommon K l
  | j+1 => by
    change Coordinates K (Fin 8 → K) (j+1+l) ≃ₗ[K] Dual K (Coordinates K (Fin 8 → K) (l+j) × K)
    exact (orderCommonLine (K := K) j l).symm.trans (dualExtend (extendedDual l j))

/-- A single pairing identifies all three ordered annihilator planes. -/
theorem extendedDual_planes (l j : ℕ) (i : Fin 3) :
    ((extendedConfiguration K j l).planes i).map (extendedDual K l j).toLinearMap =
      ((extendedConfiguration K l j).planes i).dualAnnihilator := by
  induction j with
  | zero =>
    simpa only [extendedDual, extendedConfiguration] using dualCommon_planes K l i
  | succ j ih =>
    let e := orderCommonLine (K := K) j l
    change ((extendedConfiguration K (j+1) l).planes i).map
      ((dualExtend (extendedDual K l j)).toLinearMap.comp e.symm.toLinearMap) =
      (((extendedConfiguration K l j).planes i).map (LinearMap.inl K _ K)).dualAnnihilator
    have hr : ((extendedConfiguration K (j+1) l).planes i).map e.symm.toLinearMap =
        (extendedConfiguration K j l).addCommonLine.planes i := by
      rw [← orderCommonLine_planes (K := K) j l i]
      exact (Submodule.map_symm_eq_iff e).mpr rfl
    rw [Submodule.map_comp, hr]
    exact dualExtend_complement (extendedDual K l j) _ _ ih

end
end BDD.GeneralDegree.UnitTransfer
