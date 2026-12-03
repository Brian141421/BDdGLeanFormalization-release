module

public import BDdGLeanFormalization.GeneralDegree.SmallBlocks.DualTangentSoundness
import Mathlib.Tactic

/-! # The actual tilted quartic root groups and their complement duals -/

open Module exteriorPower exteriorPower.Hyperplane ExteriorSquare
namespace BDD.GeneralDegree.SmallBlocks

open UnitTransfer

@[expose] public section

universe w
variable {K H V : Type w} [Field K] [AddCommGroup H] [Module K H]
  [AddCommGroup V] [Module K V]

theorem leftTrace_map_between {A B C D : Type w}
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup C] [Module K C] [AddCommGroup D] [Module K D]
    (S : Submodule K (A×B)) (e : A ≃ₗ[K] C) (f : B ≃ₗ[K] D) :
    PureCone.leftTrace (S.map (e.prodCongr f).toLinearMap) =
      (PureCone.leftTrace S).map e.toLinearMap := by
  ext x
  simp only [PureCone.leftTrace, Submodule.mem_comap, Submodule.mem_map_equiv,
    LinearMap.inl_apply, LinearEquiv.prodCongr_symm, LinearEquiv.prodCongr_apply, map_zero]

theorem rightTrace_map_between {A B C D : Type w}
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup C] [Module K C] [AddCommGroup D] [Module K D]
    (S : Submodule K (A×B)) (e : A ≃ₗ[K] C) (f : B ≃ₗ[K] D) :
    PureCone.rightTrace (S.map (e.prodCongr f).toLinearMap) =
      (PureCone.rightTrace S).map f.toLinearMap := by
  unfold PureCone.rightTrace
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  rfl

structure QuarticRootBlock (K H : Type w) [Field K] [AddCommGroup H] [Module K H] (m : ℕ) where
  piece : Submodule K ((⋀[K]^4 H) × (⋀[K]^3 H))
  basePlanes : Fin m → Submodule K H
  base_dim : ∀ i, finrank K (basePlanes i) = 3
  rootPlanes : Fin m → Submodule K (H × K)
  root_dim : ∀ i, finrank K (rootPlanes i) = 4
  right_eq : PureCone.rightTrace piece = ⨆ i, wedgePiece (basePlanes i) 2
  joined : piece.map (join 3) = ⨆ i, wedgePiece (rootPlanes i) 3

noncomputable def Configuration.rootBlock [FiniteDimensional K H] {m c l : ℕ}
    (S : Configuration K H m c l) (e : (H×K) ≃ₗ[K] V) :
    QuarticRootBlock K V (m+1) where
  piece := S.tilted.map ((extEquiv 4 e).prodCongr (extEquiv 3 e)).toLinearMap
  basePlanes i := (S.addComplement.planes i).map e.toLinearMap
  base_dim i := (e.finrank_map_eq _).trans (S.addComplement.plane_dim i)
  rootPlanes i := (S.rootPlanes i).map (e.prodCongr (LinearEquiv.refl K K)).toLinearMap
  root_dim i := ((e.prodCongr (LinearEquiv.refl K K)).finrank_map_eq _).trans (S.rootPlanes_dim i)
  right_eq := by
    rw [rightTrace_map_between, S.tilted_right, Submodule.map_iSup]
    exact iSup_congr fun i => RankCertificate.map_wedgePiece_equiv e _ 2
  joined := by
    rw [← join_map_subspace, S.tilted_map, Submodule.map_iSup]
    exact iSup_congr fun i => RankCertificate.map_wedgePiece_equiv _ _ 3

theorem Configuration.rootBlock_left [FiniteDimensional K H] {m c l : ℕ}
    (S : Configuration K H m c l) (e : (H×K) ≃ₗ[K] V) :
    PureCone.leftTrace (S.rootBlock e).piece = moved S.enhanced e := by
  change PureCone.leftTrace (S.tilted.map ((extEquiv 4 e).prodCongr (extEquiv 3 e)).toLinearMap) = _
  rw [leftTrace_map_between, S.tilted_left]
  rfl

private theorem root_raw_model [FiniteDimensional K H] {m c l d : ℕ}
    {U : Type w} [AddCommGroup U] [Module K U]
    (S : Configuration K H m c l) (e : (H×K) ≃ₗ[K] Coord K (d+3))
    (W : Fin (m+1) → Submodule K U) (f : U →ₗ[K] H) (hf : Function.Injective f)
    (hW : ∀ i, S.planes i = (W i).map f)
    (g : U →ₗ[K] Coord K (d+3)) (hg : Function.Injective g)
    (hn : finrank K (H×K) = 4+(d-1))
    (vol : (⋀[K]^(finrank K (Coord K (d+3))) (Coord K (d+3))) ≃ₗ[K] K)
    (hv : 3+(d-1+1) = finrank K (Coord K (d+3))) :
    ∃ B : QuarticRootBlock K (Coord K (d+3)) (m+1),
      OrbitRelated (PureCone.leftTrace B.piece) (placePiece S.enhanced hn) ∧
      OrbitRelated ((PureCone.rightTrace B.piece).map (complementDuality vol hv).toLinearMap)
        (placePiece (n := d+3) (⨆ i, wedgePiece ((W i).map g).dualAnnihilator (d-1))
          ((Subspace.dual_finrank_eq (K := K) (V := Coord K (d+3))).trans (finrank_coord K _))) := by
  let B := S.rootBlock e
  refine ⟨B, ?_, ?_⟩
  · rw [S.rootBlock_left e]
    exact (OrbitRelated.symm ⟨e,rfl⟩).trans (placePiece_related _ hn)
  · rw [B.right_eq, Submodule.map_iSup]
    simp_rw [fun i => map_tangent_complementDuality vol hv (B.basePlanes i) (B.base_dim i)]
    let f' := e.toLinearMap.comp ((LinearMap.inl K H K).comp f)
    have hb : ∀ i, B.basePlanes i = (W i).map f' := by
      intro i
      change ((S.planes i).map (LinearMap.inl K H K)).map e.toLinearMap = _
      rw [hW, Submodule.map_comp, Submodule.map_comp]
    simp_rw [hb]
    exact (embedded_dual_wedge_orbits (LinearEquiv.refl K _) f' g
      (e.injective.comp (LinearMap.inl_injective.comp hf)) hg W (d-1)).trans
        (placePiece_related _ _)

theorem quartic_root_model (K : Type*) [Field K] {d : ℕ} (hd : 8 ≤ d)
    (vol : (⋀[K]^(finrank K (Coord K (d+3))) (Coord K (d+3))) ≃ₗ[K] K)
    (hv : 3+(d-1+1) = finrank K (Coord K (d+3))) (j : Kind) :
    ∃ B : QuarticRootBlock K (Coord K (d+3)) j.planes,
      OrbitRelated (PureCone.leftTrace B.piece) (enhancedTemplate K (d-1) (by omega) j) ∧
      OrbitRelated ((PureCone.rightTrace B.piece).map (complementDuality vol hv).toLinearMap)
        (dualTangentTemplate K d j) := by
  cases j
  · let S := Five.extended K (d-1-4)
    have hn : finrank K (Coordinates K (Fin 7 → K) (d-1-4) × K) = 4+(d-1) := by
      rw [Module.finrank_prod, Module.finrank_self, S.ambient]
      omega
    let e := LinearEquiv.ofFinrankEq _ (Coord K (d+3)) (hn.trans ((show 4+(d-1) = d+3 by omega).trans (finrank_coord K _).symm))
    exact root_raw_model S e (fivePlane K) (seedIncl _) (seedIncl_injective _)
      (fun i => (extend_planes_map (Five.configuration K) _ i).trans
        (congrArg (fun U => U.map (seedIncl (d-1-4))) (fiveConfiguration_planes K i)))
      (includeCoordinates K 7 _) (includeCoordinates_injective K (by omega)) hn vol hv
  · let S := Two.extended K (d-1-6)
    have hn : finrank K (Coordinates K (Fin 9 → K) (d-1-6) × K) = 4+(d-1) := by
      rw [Module.finrank_prod, Module.finrank_self, S.ambient]
      omega
    let e := LinearEquiv.ofFinrankEq _ (Coord K (d+3)) (hn.trans ((show 4+(d-1) = d+3 by omega).trans (finrank_coord K _).symm))
    exact root_raw_model S e (twoPlane K) (seedIncl _) (seedIncl_injective _)
      (fun i => (extend_planes_map (Two.configuration K) _ i).trans
        (congrArg (fun U => U.map (seedIncl (d-1-6))) (twoConfiguration_planes K i)))
      (includeCoordinates K 9 _) (includeCoordinates_injective K (by omega)) hn vol hv

end
end BDD.GeneralDegree.SmallBlocks
