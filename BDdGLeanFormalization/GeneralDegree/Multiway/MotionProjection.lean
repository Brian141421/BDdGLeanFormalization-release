module

public import BDdGLeanFormalization.GeneralDegree.Multiway.Tilted
import Mathlib.Tactic

/-! Detecting transfer pivots by projection to a single motion axis. -/

open Module exteriorPower exteriorPower.Hyperplane

namespace BDD.GeneralDegree.Multiway

@[expose] public section

universe u
variable {K H V : Type u} [Field K] [AddCommGroup H] [Module K H]
  [AddCommGroup V] [Module K V] [FiniteDimensional K H]

/-- Recover the coefficient of a selected complement functional in the
one-axis hyperplane decomposition. -/
noncomputable def motionProjection (k : ℕ) (f : V →ₗ[K] K) :
    (⋀[K]^(k+1) (H × V)) →ₗ[K] ⋀[K]^k H :=
  (LinearMap.snd K _ _).comp ((decomposition (K := K) (H := H) k).symm.toLinearMap.comp
    (exteriorPower.map (k+1) ((LinearMap.id : H →ₗ[K] H).prodMap f)))

theorem motionProjection_wedge (k : ℕ) (f : V →ₗ[K] K) (v : V) (x : ⋀[K]^k H) :
    motionProjection k f (wedgeRight k (0,v)
      (exteriorPower.map k (LinearMap.inl K H V) x)) = f v • x := by
  have he : exteriorPower.map (k+1) ((LinearMap.id : H →ₗ[K] H).prodMap f)
      (wedgeRight k (0,v) (exteriorPower.map k (LinearMap.inl K H V) x)) =
        join k (0, f v • x) := by
    apply Subtype.ext
    rw [coe_map,coe_wedgeRight,coe_map,map_mul,← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
      ExteriorAlgebra.map_apply_ι,coe_join]
    have hc : ((LinearMap.id : H →ₗ[K] H).prodMap f).comp (LinearMap.inl K H V) =
        LinearMap.inl K H K := by ext <;> simp
    rw [hc]
    simp only [includeAlgebra, LinearMap.prodMap_apply, map_zero, ZeroMemClass.coe_zero, zero_add]
    change (ExteriorAlgebra.map (LinearMap.inl K H K)) x.val * ExteriorAlgebra.ι K (0, f v) =
      (ExteriorAlgebra.map (LinearMap.inl K H K)) (f v • x.val) * ExteriorAlgebra.ι K (0, 1)
    rw [show ((0,f v) : H × K) = f v • (0,1) by simp, map_smul,
      map_smul, mul_smul_comm, smul_mul_assoc]
  change ((decomposition (K := K) (H := H) k).symm
    (exteriorPower.map (k+1) ((LinearMap.id : H →ₗ[K] H).prodMap f)
      (wedgeRight k (0,v) (exteriorPower.map k (LinearMap.inl K H V) x)))).2 = _
  rw [he]
  exact congrArg Prod.snd ((decomposition (K := K) (H := H) k).symm_apply_apply _)

theorem wedgePiece_map_le {U W : Type u}
    [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]
    (f : U →ₗ[K] W) (P : Submodule K U) (k : ℕ) :
    (wedgePiece P k).map (exteriorPower.map (k+1) f) ≤ wedgePiece (P.map f) k := by
  rintro _ ⟨x,hx,rfl⟩
  change (x : ExteriorAlgebra K U) ∈ supportFiltration P k 1 at hx
  rw [wedgePiece, gradedPart, Submodule.mem_comap]
  change ((exteriorPower.map (k+1) f) x : ExteriorAlgebra K W) ∈ _
  rw [coe_map]
  have hm := Submodule.mem_map_of_mem (f := (ExteriorAlgebra.map f).toLinearMap) hx
  apply (show (supportFiltration P k 1).map (ExteriorAlgebra.map f).toLinearMap ≤
      supportFiltration (P.map f) k 1 from ?_) hm
  rw [supportFiltration,supportFiltration,Submodule.map_mul,embeddedPower_map]
  rw [Submodule.map_pow,pow_one,ExteriorAlgebra.ι_range_map_map]
  gcongr
  rintro _ ⟨w,_,rfl⟩
  rw [← coe_degreeOne]
  exact (degreeOne (K := K) w).prop

/-- Ordinary cones project to radial vectors under each complement
functional. -/
theorem motionProjection_cone (k : ℕ) (f : V →ₗ[K] K) (W : Submodule K H) :
    (wedgePiece (W.map (LinearMap.inl K H V)) k).map (motionProjection k f) ≤ powerPiece W k := by
  unfold motionProjection
  simp only [Submodule.map_comp]
  have he : ((LinearMap.id : H →ₗ[K] H).prodMap f).comp (LinearMap.inl K H V) =
      LinearMap.inl K H K := by ext <;> simp
  apply le_trans (Submodule.map_mono (Submodule.map_mono (wedgePiece_map_le _ _ _)))
  have he' : (W.map (LinearMap.inl K H V)).map ((LinearMap.id : H →ₗ[K] H).prodMap f) =
      W.map (LinearMap.inl K H K) := by rw [← Submodule.map_comp,he]
  rw [he',ordinary_inside_template]
  have hj (x : (⋀[K]^(k+1) H) × (⋀[K]^k H)) :
      (decomposition (K := K) (H := H) k).symm (join k x) = x :=
    (decomposition (K := K) (H := H) k).symm_apply_apply x
  intro z hz
  obtain ⟨w,hw,rfl⟩ := Submodule.mem_map.mp hz
  obtain ⟨v,hv,rfl⟩ := Submodule.mem_map.mp hw
  obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hv
  change ((decomposition (K := K) (H := H) k).symm (join k x)).2 ∈ powerPiece W k
  rw [hj]
  exact hx.2


/-- Any complement functional separating a pair detects the pair's
coefficient modulo the radial space. Distinct pairs can use different
functionals, so the same argument works for independent and collinear motions. -/
theorem transfer_independent_mod_cones {A I : Type*} [Fintype A]
    (k : ℕ) (W : I → Submodule K H) (v : I → V) (i j : A → I)
    (x : A → ⋀[K]^k H)
    (hx : LinearIndependent K (fun a => (⨆ l, powerPiece (W l) k).mkQ (x a)))
    (hsep : ∀ a, ∃ f : V →ₗ[K] K, f (v (i a)) ≠ f (v (j a))) :
    let C := ⨆ l, wedgePiece ((W l).map (LinearMap.inl K H V)) k
    let y := fun a => wedgeRight k (0,v (i a))
        (exteriorPower.map k (LinearMap.inl K H V) (x a)) -
      wedgeRight k (0,v (j a)) (exteriorPower.map k (LinearMap.inl K H V) (x a))
    LinearIndependent K (fun a => C.mkQ (y a)) := by
  dsimp only
  rw [linearIndependent_iff']
  intro T b he a ha
  obtain ⟨f,hf⟩ := hsep a
  let D := ⨆ l, powerPiece (W l) k
  let C := ⨆ l, wedgePiece ((W l).map (LinearMap.inl K H V)) k
  let F := D.mkQ.comp (motionProjection k f)
  have hz : C ≤ F.ker := by
    apply iSup_le
    intro l z hz
    apply LinearMap.mem_ker.mpr
    change D.mkQ (motionProjection k f z) = 0
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact le_iSup (fun l => powerPiece (W l) k) l
      (motionProjection_cone k f (W l) (Submodule.mem_map_of_mem hz))
  let g := C.liftQ F hz
  have hg (t : A) :
      g (C.mkQ (wedgeRight k (0,v (i t)) (exteriorPower.map k (LinearMap.inl K H V) (x t)) -
        wedgeRight k (0,v (j t)) (exteriorPower.map k (LinearMap.inl K H V) (x t)))) =
      (f (v (i t))-f (v (j t))) • D.mkQ (x t) := by
    change F _ = _
    simp only [F,LinearMap.comp_apply,map_sub,motionProjection_wedge,map_smul,sub_smul]
  have he' := congrArg g he
  simp only [map_zero,map_sum,map_smul] at he'
  change (∑ t ∈ T, b t • g (C.mkQ (wedgeRight k (0,v (i t))
      (exteriorPower.map k (LinearMap.inl K H V) (x t)) -
      wedgeRight k (0,v (j t)) (exteriorPower.map k (LinearMap.inl K H V) (x t))))) = 0 at he' 
  simp only [hg, smul_smul] at he'
  have hzero := (linearIndependent_iff'.mp hx) T
    (fun t => b t * (f (v (i t))-f (v (j t)))) he' a ha
  exact (mul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr hf)

end
end BDD.GeneralDegree.Multiway
