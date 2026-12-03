module

public import BDdGLeanFormalization.GeneralDegree.Multiway.CommonPlacement
public import BDdGLeanFormalization.ExteriorDuality
import Mathlib.Tactic

open Module exteriorPower exteriorPower.Hyperplane

namespace BDD.GeneralDegree.Multiway

open UnitTransfer

@[expose] public section

universe u

variable {K V H : Type u} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup H] [Module K H]

private theorem homogeneous_swap (v : V) {q : ℕ} {x : ExteriorAlgebra K V}
    (hx : x ∈ ⋀[K]^q V) :
    ExteriorAlgebra.ι K v * x = ((-1 : ℤˣ)^q) • (x * ExteriorAlgebra.ι K v) := by
  rw [← ExteriorAlgebra.ιMulti_span_fixedDegree] at hx
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨f,rfl⟩ := hy; exact ExteriorAlgebra.ι_mul_ιMulti_anticomm K v f
  | zero => simp
  | add y z hy hz h₁ h₂ => simp only [mul_add,add_mul,h₁,h₂,smul_add]
  | smul a y hy hh => rw [mul_smul_comm,smul_mul_assoc,hh,smul_comm]

/-- Multiplication by a marked vector supplies one extra distinguished factor. -/
theorem append_support_factor {U N : Submodule K V} (hUN : U ≤ N) {v : V} (hv : v ∈ N)
    {a e : ℕ} {x : ExteriorAlgebra K V} (hx : x ∈ supportFiltration U a e) :
    x * ExteriorAlgebra.ι K v ∈ supportFiltration N (a+1) e := by
  have hm : ExteriorAlgebra.ι K v * x ∈ supportFiltration N (a+1) e := by
    have hg : x ∈ supportFiltration N a e :=
      mul_le_mul' (pow_le_pow_left' (Submodule.map_mono hUN) a) le_rfl hx
    rw [supportFiltration,embeddedPower,pow_succ',mul_assoc]
    exact Submodule.mul_mem_mul (Submodule.mem_map_of_mem hv) hg
  rw [homogeneous_swap v (supportFiltration_le_degree U a e hx)] at hm
  let z : ℤˣ := (-1)^ (a+e)
  have he := Submodule.smul_of_tower_mem (supportFiltration N (a+1) e) z⁻¹ hm
  rwa [smul_smul,inv_mul_cancel,one_smul] at he

/-- The subspace consisting of all successively inserted common coordinates. -/
noncomputable def commonFactor (K : Type u) (H : Type u) [Field K] [AddCommGroup H] [Module K H] :
    (f : ℕ) → Submodule K (Coordinates K H f)
  | 0 => ⊥
  | f+1 => outside (commonFactor K H f) 0

theorem commonFactor_finrank [FiniteDimensional K H] (f : ℕ) :
    finrank K (commonFactor K H f) = f := by
  induction f with
  | zero => exact finrank_bot K H
  | succ f ih =>
    change finrank K (outside (commonFactor K H f) 0) = _
    rw [finrank_outside, ih]

variable [FiniteDimensional K H] {s k c : ℕ} {S : RankedTuple K H s k c}

/-- Every enhancement term still contains all inserted common factors.
This holds for arbitrary base transfer directions in the retained complement. -/
theorem PairFamily.enhancement_common_support (P : PairFamily S) {n : ℕ}
    (v : Fin s → Fin n → K) (f : ℕ) :
    (P.common f).enhancement v ≤
      degreeFiltration ((commonFactor K H f).map (LinearMap.inl K _ _)) (k+f+2) f := by
  induction f with
  | zero =>
    rw [degreeFiltration,ite_eq_left (Nat.zero_le _),Nat.sub_zero]
    rw [supportFiltration,embeddedPower,pow_zero,one_mul]
    exact fun x _ => x.property
  | succ f ih =>
    let Mf := Coordinates K H f
    let B := Fin n → K
    let N := (commonFactor K H (f+1)).map (LinearMap.inl K (Mf×K) B)
    let e := insertCommonFactor (K := K) (H := Mf) (V := B)
    let g := e.toLinearMap.comp (LinearMap.inl K (Mf×B) K)
    let U := (commonFactor K H f).map (LinearMap.inl K Mf B)
    let z : (Mf×K)×B := ((0,1),0)
    have hUN : U.map g ≤ N := by
      change ((commonFactor K H f).map (LinearMap.inl K Mf B)).map g ≤ _
      rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
      change ((x,0),0) ∈ N
      have hi : (x,0) ∈ (commonFactor K H f).map (LinearMap.inl K Mf K) :=
        Submodule.mem_map_of_mem hx
      exact Submodule.mem_map_of_mem ((show (commonFactor K H f).map (LinearMap.inl K Mf K) ≤
        outside (commonFactor K H f) 0 from le_sup_left) hi)
    have hz : z ∈ N := by
      apply Submodule.mem_map_of_mem (f := LinearMap.inl K (Mf×K) B)
      change (0,1) ∈ outside (commonFactor K H f) 0
      exact ((show (K ∙ ((0,1) : Mf × K)) ≤ outside (commonFactor K H f) 0 from le_sup_right)
        (Submodule.subset_span (by simp)))
    rw [show (P.common (f+1)).enhancement v = (P.common f).addCommon.enhancement v from rfl,
      ← (P.common f).enhanced_common_placement v]
    rintro _ ⟨_,⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩,rfl⟩
    have hx' : x = 0 := hx
    subst x
    have hy' := ih hy
    rw [degreeFiltration,ite_eq_left (by omega),show k+f+2-f = k+2 by omega] at hy'
    change (y : ExteriorAlgebra K (Mf×B)) ∈ supportFiltration U f (k+2) at hy'
    have hm : ExteriorAlgebra.map g (y : ExteriorAlgebra K (Mf×B)) ∈
        supportFiltration (U.map g) f (k+2) := by
      have hh := Submodule.mem_map_of_mem
        (f := (ExteriorAlgebra.map g).toLinearMap) hy'
      rw [supportFiltration,Submodule.map_mul,embeddedPower_map] at hh
      have hmaple : (⋀[K]^(k+2) (Mf×B)).map (ExteriorAlgebra.map g).toLinearMap ≤
          ⋀[K]^(k+2) ((Mf×K)×B) := by
        rintro _ ⟨x,hx,rfl⟩
        simpa only [coe_map,AlgHom.toLinearMap_apply] using (exteriorPower.map (k+2) g ⟨x,hx⟩).property
      have hle : (embeddedPower (U.map g) f *
          (⋀[K]^(k+2) (Mf×B)).map (ExteriorAlgebra.map g).toLinearMap) ≤
          supportFiltration (U.map g) f (k+2) := mul_le_mul' le_rfl hmaple
      exact hle hh
    rw [degreeFiltration,ite_eq_left (by omega), show k+(f+1)+2-(f+1) = k+2 by omega]
    change (exteriorPower.map (k+f+3) e.toLinearMap (join (k+f+2) (0,y)) :
      ExteriorAlgebra K ((Mf×K)×B)) ∈ supportFiltration N (f+1) (k+2)
    have he := append_support_factor hUN hz hm
    have hei : e.toLinearMap (0,1) = z := rfl
    simpa only [g,coe_map,coe_join,includeAlgebra,map_add,map_zero,ZeroMemClass.coe_zero,zero_add,
      map_mul,ExteriorAlgebra.map_apply_ι,← AlgHom.comp_apply,ExteriorAlgebra.map_comp_map,hei]
      using he

/-- Dualizing an enhancement with common factors places the result in
the exterior power of their annihilator. -/
theorem PairFamily.enhancement_dual_le_annihilator (P : PairFamily S) {n d : ℕ}
    (v : Fin s → Fin n → K) (f : ℕ)
    (vol : (⋀[K]^(finrank K (Coordinates K H f × (Fin n → K)))
      (Coordinates K H f × (Fin n → K))) ≃ₗ[K] K)
    (hd : k+f+2+d = finrank K (Coordinates K H f × (Fin n → K))) :
    ((P.common f).enhancement v).map (complementDuality vol hd).toLinearMap ≤
      powerPiece (((commonFactor K H f).map (LinearMap.inl K _ _)).dualAnnihilator) d := by
  let A := (commonFactor K H f).map (LinearMap.inl K (Coordinates K H f) (Fin n → K))
  have hA : finrank K A = f :=
    (Submodule.equivMapOfInjective _ LinearMap.inl_injective _).finrank_eq.symm.trans
      (commonFactor_finrank f)
  have he := Submodule.map_mono (f := (complementDuality vol hd).toLinearMap)
    (P.enhancement_common_support v f)
  change _ ≤ (degreeFiltration A (k+f+2) f).map _ at he
  rw [map_degreeFiltration_complementDuality, hA, Nat.add_sub_cancel, degreeFiltration_self] at he
  exact he

end
end BDD.GeneralDegree.Multiway
