module

public import BDdGLeanFormalization.GeneralDegree.FixedRectangular.LocalGeometry
public import BDdGLeanFormalization.GeneralDegree.FixedRectangular.Rectangular
public import BDdGLeanFormalization.GeneralDegree.SmallBlocks.SharedSlots
public import BDdGLeanFormalization.GeneralDegree.UnitExtendedDual
public import BDdGLeanFormalization.GeneralDegree.SmallBlocks.QuarticRootModel
import Mathlib.Tactic

/-! Transport of whole fixed orbit slots and ordered plane tuples. -/

open Module exteriorPower exteriorPower.Hyperplane
open BDD.GeneralDegree.ExteriorOrbit

namespace BDD.GeneralDegree.FixedRectangular

open UnitTransfer SmallBlocks

@[expose] public section

universe u
variable {K H V : Type u} [Field K] [AddCommGroup H] [Module K H]
  [AddCommGroup V] [Module K V]

/-- The extra common coordinate is inserted before the final complementary factors. -/
def insertCommon (a : ℕ) : (b : ℕ) →
    (Coordinates K H (a+b) × K) ≃ₗ[K] Coordinates K H (a+1+b)
  | 0 => LinearEquiv.refl K _
  | b+1 => exchangeLines.trans ((insertCommon a b).prodCongr (LinearEquiv.refl K K))

/-- Unlike transport of relation vectors, the plane field is independent of the
    degree index; use this when reducing `Configuration.extended` at b=0. -/
theorem cast_config_planes {k k' s c l : ℕ} (e : k = k')
    (S : Configuration K H k s c l) (i : Fin (s+1)) :
    (e ▸ S : Configuration K H k' s c l).planes i = S.planes i := by
  cases e
  rfl

/-- The naturality identity needed to compare tilted configurations via their
    actual ordered plane tuples, also for the nonzero motion. -/
theorem outside_mapProd_motion (e : H ≃ₗ[K] V) (W : Submodule K H) (u : H) :
    (outside W u).map (e.prodCongr (LinearEquiv.refl K K)).toLinearMap =
      outside (W.map e.toLinearMap) (e u) := by
  simp only [outside, Submodule.map_sup, Submodule.map_span, Set.image_singleton,
    ← Submodule.map_comp]
  rfl

section PlaneTransport

variable [FiniteDimensional K H] [FiniteDimensional K V]

/-- A common coordinate can be inserted before the complements by one
ambient permutation of the entire tuple. -/
theorem Configuration.insertCommon_planes {k s c l : ℕ} (S : Configuration K H (k+1) s c l)
    (a b : ℕ) (i : Fin (s+1)) :
    (outside ((S.extended a b).planes i) 0).map
        (insertCommon (K := K) (H := H) a b).toLinearMap =
      (S.extended (a+1) b).planes i := by
  induction b with
  | zero =>
    simp only [insertCommon, LinearEquiv.refl_toLinearMap,
      Configuration.extended, cast_config_planes]
    exact Submodule.map_id _
  | succ b ih =>
    let e := insertCommon (K := K) (H := H) a b
    change (outside (((S.extended a b).planes i).map (LinearMap.inl K _ K)) 0).map
      (((e.prodCongr (LinearEquiv.refl K K)).toLinearMap).comp exchangeLines.toLinearMap) =
      ((S.extended (a+1) b).planes i).map (LinearMap.inl K _ K)
    rw [Submodule.map_comp, exchange_common_complement, ← Submodule.map_comp]
    change (outside ((S.extended a b).planes i) 0).map ((LinearMap.inl K _ K).comp e.toLinearMap) = _
    rw [Submodule.map_comp]
    exact congrArg (fun W => W.map (LinearMap.inl K _ K)) ih

/-- The enhanced piece is intrinsic to the ordered planes, once the last
plane is distinguished for the motion. -/
theorem Configuration.enhanced_map_of_planes {k s c l c' l' : ℕ}
    (S : Configuration K H (k+1) s c l) (S' : Configuration K V (k+1) s c' l')
    (e : H ≃ₗ[K] V) (he : ∀ i, (S.planes i).map e.toLinearMap = S'.planes i) :
    S.enhanced.map (exteriorPower.map (k+3) (e.prodCongr (LinearEquiv.refl K K)).toLinearMap) =
      S'.enhanced := by
  let e₁ := e.prodCongr (LinearEquiv.refl K K)
  let e₂ := e₁.prodCongr (LinearEquiv.refl K K)
  have hb (i : Fin (s+1)) :
      (S.addComplement.planes i).map e₁.toLinearMap = S'.addComplement.planes i := by
    change ((S.planes i).map (LinearMap.inl K H K)).map e₁.toLinearMap =
      (S'.planes i).map (LinearMap.inl K V K)
    rw [← Submodule.map_comp]
    change (S.planes i).map ((LinearMap.inl K V K).comp e.toLinearMap) = _
    rw [Submodule.map_comp, he]
  have hmotion (i : Fin (s+1)) : e₁ (Configuration.tilt (H := H) i) =
      Configuration.tilt (H := V) i := by
    by_cases h : i = Fin.last s <;> simp [Configuration.tilt, h, e₁]
  have ht (i : Fin (s+1)) : (S.rootPlanes i).map e₂.toLinearMap = S'.rootPlanes i := by
    change (outside (S.addComplement.planes i) (Configuration.tilt i)).map e₂.toLinearMap =
      outside (S'.addComplement.planes i) (Configuration.tilt i)
    rw [outside_mapProd_motion, hb, hmotion]
  have hm : S.tilted.map ((extEquiv (k+3) e₁).prodCongr (extEquiv (k+2) e₁)).toLinearMap =
      S'.tilted := by
    apply Submodule.map_injective_of_injective (join_injective (k+2))
    rw [← join_map_subspace, S.tilted_map, S'.tilted_map, Submodule.map_iSup]
    exact iSup_congr fun i => (RankCertificate.map_wedgePiece_equiv e₂ _ _).trans
      (congrArg (fun W => wedgePiece W (k+2)) (ht i))
  have hl := congrArg PureCone.leftTrace hm
  rw [leftTrace_map_between, S.tilted_left, S'.tilted_left] at hl
  exact hl

/-- This is the canonical common-factor reorder on enhanced pieces. -/
theorem Configuration.insertCommon_enhanced {k s c l : ℕ}
    (S : Configuration K H (k+1) s c l) (a b : ℕ) :
    ((S.extended a b).addCommonLine.enhanced).map
      (exteriorPower.map (k+a+4)
        ((insertCommon (K := K) (H := H) a b).prodCongr (LinearEquiv.refl K K)).toLinearMap) =
      (S.extended (a+1) b).enhanced :=
  Configuration.enhanced_map_of_planes _ _ _ (S.insertCommon_planes a b)

/-- Include the common extension into itself with additional zero
complementary coordinates. -/
def complementIncl (a : ℕ) : (b : ℕ) → Coordinates K H a →ₗ[K] Coordinates K H (a+b)
  | 0 => LinearMap.id
  | b+1 => (LinearMap.inl K _ K).comp (complementIncl a b)

omit [FiniteDimensional K H] in
theorem complementIncl_injective (a b : ℕ) :
    Function.Injective (complementIncl (K := K) (H := H) a b) := by
  induction b with
  | zero => exact fun _ _ h => h
  | succ _ ih => exact LinearMap.inl_injective.comp ih

/-- A complementary extension uses the same embedding on every plane. -/
theorem Configuration.extended_planes_map {k s c l : ℕ} (S : Configuration K H (k+1) s c l)
    (a b : ℕ) (i : Fin (s+1)) :
    (S.extended a b).planes i = ((S.common a).planes i).map (complementIncl a b) := by
  induction b with
  | zero =>
    simp only [Configuration.extended, cast_config_planes, complementIncl]
    exact (Submodule.map_id _).symm
  | succ b ih =>
    change ((S.extended a b).planes i).map (LinearMap.inl K _ K) =
      ((S.common a).planes i).map ((LinearMap.inl K _ K).comp (complementIncl a b))
    rw [ih, Submodule.map_comp]

/-- A common dual line arises by taking annihilators after a primal
complement is appended. The result retains the tuple order. -/
theorem Configuration.dual_append_common {k s c l : ℕ} (S : Configuration K H (k+1) s c l)
    (i : Fin (s+1)) :
    (outside (S.planes i).dualAnnihilator 0).map
        (dualExtend (LinearEquiv.refl K (Module.Dual K H))).toLinearMap =
      (S.addComplement.planes i).dualAnnihilator :=
  dualExtend_complement _ _ _ (Submodule.map_id _)

end PlaneTransport

/-- Extend a child witness to a larger parent slot family using only inclusion.
    We do not need to compute its complement, its cardinality, or a decomposition
    of the marked sum over the omitted indices. -/
theorem mixedWitness_extend_slots {J G : Type*} [FiniteDimensional K H]
    {p a b target : ℕ} {P : J → Submodule K (⋀[K]^(p+1) H)}
    {Q : G → Submodule K (⋀[K]^(p+1) H)}
    (f : J ↪ G) (he : ∀ j, OrbitRelated (Q (f j)) (P j))
    (w : MixedOrbitWitness p a b target P) : MixedOrbitWitness p a b target Q := by
  classical
  obtain ⟨T,C,g,hT,hC,hw⟩ := w
  choose e he using he
  let g0 (j : J) := (e j).trans (g j)
  let g' (z : G) : H ≃ₗ[K] H :=
    if hz : ∃ j, f j = z then g0 (Classical.choose hz) else LinearEquiv.refl K H
  have hg (j : J) : g' (f j) = g0 j := by
    have hj : ∃ j' : J, f j' = f j := ⟨j,rfl⟩
    rw [show g' (f j) = (if hz : ∃ j', f j' = f j then
      g0 (Classical.choose hz) else LinearEquiv.refl K H) from rfl, dite_eq_left hj]
    rw [f.injective (Classical.choose_spec hj)]
  have hs : orbitSum P g ≤ orbitSum Q g' := by
    unfold orbitSum
    apply iSup_le
    intro j
    apply le_trans ?_ (le_iSup (fun z => (Q z).map (exteriorPower.map (p+1) (g' z).toLinearMap)) (f j))
    rw [hg]
    dsimp only [g0]
    rw [← exterior_submodule_map_trans (Q (f j)) (e j) (g j), he j]
  refine ⟨T,C,g',hT,hC,hw.trans (Submodule.finrank_mono (sup_le_sup le_rfl hs))⟩

/-- In particular, reindexing does not need equality of dependent marked sums. -/
theorem mixedWitness_reindex_equiv {J G : Type*} [FiniteDimensional K H]
    {p a b target : ℕ} {P : J → Submodule K (⋀[K]^(p+1) H)}
    {Q : G → Submodule K (⋀[K]^(p+1) H)}
    (f : J ≃ G) (he : ∀ j, OrbitRelated (Q (f j)) (P j))
    (w : MixedOrbitWitness p a b target P) : MixedOrbitWitness p a b target Q :=
  mixedWitness_extend_slots f.toEmbedding he w

end
end BDD.GeneralDegree.FixedRectangular
