module

public import BDdGLeanFormalization.GeneralDegree.UnitCommonLine
open Module exteriorPower exteriorPower.Hyperplane

namespace BDD.GeneralDegree.UnitTransfer

@[expose] public section
universe u
variable {K H V : Type u} [Field K] [AddCommGroup H] [Module K H]
  [AddCommGroup V] [Module K V]

private theorem map_alg_apply_comp {U : Type u} [AddCommGroup U] [Module K U]
    (f : H →ₗ[K] V) (g : V →ₗ[K] U) (x : ExteriorAlgebra K H) :
    ExteriorAlgebra.map g (ExteriorAlgebra.map f x) = ExteriorAlgebra.map (g.comp f) x := by
  exact DFunLike.congr_fun (ExteriorAlgebra.map_comp_map f g) x

theorem join_mapProd (e : H ≃ₗ[K] V) (k : ℕ) (x : ⋀[K]^(k+1) H) (y : ⋀[K]^k H) :
    exteriorPower.map (k+1) (e.prodCongr (LinearEquiv.refl K K)).toLinearMap (join k (x,y)) =
      join k (exteriorPower.map (k+1) e.toLinearMap x, exteriorPower.map k e.toLinearMap y) := by
  apply Subtype.ext
  simp only [coe_map, coe_join, includeAlgebra, map_add, map_mul, ExteriorAlgebra.map_apply_ι,
    map_alg_apply_comp]
  have hi : ((e.prodCongr (LinearEquiv.refl K K)).toLinearMap).comp (LinearMap.inl K H K) =
      (LinearMap.inl K V K).comp e.toLinearMap := rfl
  rw [hi]
  change _ + _ * ExteriorAlgebra.ι K (e 0, (1 : K)) = _
  rw [map_zero]

theorem exchange_join_common_complement (k : ℕ) (x : ⋀[K]^(k+1) H) :
    exteriorPower.map (k+2) exchangeLines.toLinearMap (join (k+1) (0, join k (x,0))) =
      join (k+1) (join (k+1) (0,x),0) := by
  apply Subtype.ext
  simp only [coe_map, coe_join, includeAlgebra, Submodule.coe_zero, map_zero, zero_add, zero_mul,
    add_zero, map_mul, ExteriorAlgebra.map_apply_ι, map_alg_apply_comp]
  rfl


theorem outside_mapProd (e : H ≃ₗ[K] V) (W : Submodule K H) :
    (outside W 0).map (e.prodCongr (LinearEquiv.refl K K)).toLinearMap =
      outside (W.map e.toLinearMap) 0 := by
  simp only [outside, Submodule.map_sup, Submodule.map_span, Set.image_singleton,
    ← Submodule.map_comp]
  have hi : ((e.prodCongr (LinearEquiv.refl K K)).toLinearMap).comp (LinearMap.inl K H K) =
      (LinearMap.inl K V K).comp e.toLinearMap := rfl
  rw [hi]
  change _ ⊔ K ∙ (e 0, (1 : K)) = _
  rw [map_zero]

theorem exchange_common_complement (W : Submodule K H) :
    (outside (W.map (LinearMap.inl K H K)) 0).map exchangeLines.toLinearMap =
      (outside W 0).map (LinearMap.inl K (H × K) K) := by
  simp only [outside, Submodule.map_sup, Submodule.map_span, Set.image_singleton,
    ← Submodule.map_comp]
  rfl

/-- Exterior subspaces in possibly different ambient spaces identified by one
ambient linear equivalence. -/
def OrbitRelated {p : ℕ} (A : Submodule K (⋀[K]^p H)) (B : Submodule K (⋀[K]^p V)) : Prop :=
  ∃ e : H ≃ₗ[K] V, A.map (exteriorPower.map p e.toLinearMap) = B

theorem exterior_submodule_map_trans {U : Type u} [AddCommGroup U] [Module K U]
    {p : ℕ} (A : Submodule K (⋀[K]^p H)) (e : H ≃ₗ[K] V) (f : V ≃ₗ[K] U) :
    (A.map (exteriorPower.map p e.toLinearMap)).map (exteriorPower.map p f.toLinearMap) =
      A.map (exteriorPower.map p (e.trans f).toLinearMap) := by
  rw [← Submodule.map_comp, ← exteriorPower.map_comp]
  rfl

theorem OrbitRelated.trans {U : Type u} [AddCommGroup U] [Module K U]
    {p : ℕ} {A : Submodule K (⋀[K]^p H)} {B : Submodule K (⋀[K]^p V)}
    {C : Submodule K (⋀[K]^p U)} (ab : OrbitRelated A B) (bc : OrbitRelated B C) :
    OrbitRelated A C := by
  obtain ⟨e,he⟩ := ab
  obtain ⟨f,hf⟩ := bc
  exact ⟨e.trans f, by rw [← exterior_submodule_map_trans, he, hf]⟩

theorem OrbitRelated.symm {p : ℕ} {A : Submodule K (⋀[K]^p H)}
    {B : Submodule K (⋀[K]^p V)} (ab : OrbitRelated A B) : OrbitRelated B A := by
  obtain ⟨e, rfl⟩ := ab
  refine ⟨e.symm, ?_⟩
  rw [exterior_submodule_map_trans, e.self_trans_symm, LinearEquiv.refl_toLinearMap,
    exteriorPower.map_id, Submodule.map_id]

theorem OrbitRelated.finrank_eq {p : ℕ} {A : Submodule K (⋀[K]^p H)}
    {B : Submodule K (⋀[K]^p V)} (ab : OrbitRelated A B) : finrank K A = finrank K B := by
  obtain ⟨e,rfl⟩ := ab
  exact (Submodule.equivMapOfInjective _ (map_injective_field e.injective) _).finrank_eq

/-- Exterior powers of an equivalence between two ambient spaces. -/
noncomputable def extEquiv (p : ℕ) (e : H ≃ₗ[K] V) : (⋀[K]^p H) ≃ₗ[K] (⋀[K]^p V) :=
  LinearEquiv.ofLinearMap (exteriorPower.map p e.toLinearMap)
    (exteriorPower.map p e.symm.toLinearMap)
    (by rw [← exteriorPower.map_comp, e.comp_symm, exteriorPower.map_id])
    (by rw [← exteriorPower.map_comp, e.symm_comp, exteriorPower.map_id])

/-- Naturality on an arbitrary product subspace, including tilted blocks. -/
theorem join_map_subspace (e : H ≃ₗ[K] V) (k : ℕ)
    (S : Submodule K ((⋀[K]^(k+1) H) × (⋀[K]^k H))) :
    (S.map (join k)).map (exteriorPower.map (k+1) (e.prodCongr (LinearEquiv.refl K K)).toLinearMap) =
    (S.map ((extEquiv (k+1) e).prodCongr (extEquiv k e)).toLinearMap).map (join k) := by
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  apply LinearMap.ext
  intro x
  exact join_mapProd e k x.1 x.2

variable [CharZero K]

/-- Move the common coordinate immediately past the complement coordinates. -/
def orderCommonLine (l : ℕ) :
    (j : ℕ) → (Coordinates K (Fin 8 → K) (l+j) × K) ≃ₗ[K]
      Coordinates K (Fin 8 → K) (l+1+j)
  | 0 => LinearEquiv.refl K _
  | j+1 => exchangeLines.trans ((orderCommonLine l j).prodCongr (LinearEquiv.refl K K))

theorem orderCommonLine_planes (l j : ℕ) (i : Fin 3) :
    (((extendedConfiguration K l j).addCommonLine).planes i).map
      (orderCommonLine (K := K) l j).toLinearMap =
      (extendedConfiguration K (l+1) j).planes i := by
  induction j with
  | zero =>
      change ((extendedConfiguration.common K (l+1)).planes i).map LinearMap.id = _
      exact Submodule.map_id _
  | succ j ih =>
      change (outside (((extendedConfiguration K l j).planes i).map (LinearMap.inl K _ K)) 0).map
        (orderCommonLine (K := K) l (j+1)).toLinearMap =
        ((extendedConfiguration K (l+1) j).planes i).map (LinearMap.inl K _ K)
      let e := orderCommonLine (K := K) l j
      change (outside (((extendedConfiguration K l j).planes i).map (LinearMap.inl K _ K)) 0).map
        (((e.prodCongr (LinearEquiv.refl K K)).toLinearMap).comp exchangeLines.toLinearMap) =
        ((extendedConfiguration K (l+1) j).planes i).map (LinearMap.inl K _ K)
      rw [Submodule.map_comp, exchange_common_complement, ← Submodule.map_comp]
      change (outside ((extendedConfiguration K l j).planes i) 0).map
        ((LinearMap.inl K _ K).comp (orderCommonLine (K := K) l j).toLinearMap) = _
      rw [Submodule.map_comp]
      exact congrArg (fun W => W.map (LinearMap.inl K _ K)) ih

theorem orderCommonLine_relation (l j : ℕ) (i : Fin 3) :
    exteriorPower.map (l+5) (orderCommonLine (K := K) l j).toLinearMap
      (((extendedConfiguration K l j).addCommonLine).relation i) =
      (extendedConfiguration K (l+1) j).relation i := by
  induction j with
  | zero =>
      change exteriorPower.map (l+5) LinearMap.id ((extendedConfiguration.common K (l+1)).relation i) = _
      rw [exteriorPower.map_id, LinearMap.id_apply]
      rfl
  | succ j ih =>
      change exteriorPower.map (l+5) (orderCommonLine (K := K) l (j+1)).toLinearMap
        (join (l+4) (0, join (l+3) ((extendedConfiguration K l j).relation i,0))) =
        join (l+4) ((extendedConfiguration K (l+1) j).relation i,0)
      let e := orderCommonLine (K := K) l j
      change exteriorPower.map (l+5)
        (((e.prodCongr (LinearEquiv.refl K K)).toLinearMap).comp exchangeLines.toLinearMap)
        (join (l+4) (0, join (l+3) ((extendedConfiguration K l j).relation i,0))) = _
      rw [exteriorPower.map_comp, LinearMap.comp_apply,
        exchange_join_common_complement, join_mapProd, map_zero]
      exact congrArg (fun x => join (l+4) (x,0)) ih

end

end BDD.GeneralDegree.UnitTransfer
