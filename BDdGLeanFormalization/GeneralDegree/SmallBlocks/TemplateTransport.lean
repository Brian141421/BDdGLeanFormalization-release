module

public import BDdGLeanFormalization.GeneralDegree.SmallBlocks.SharedSlots
public import BDdGLeanFormalization.GeneralDegree.SmallBlocks.ConeDeformation

/-! # Comparing whole ordered seed tuples under ambient embeddings -/

open Module exteriorPower BDD.GeneralDegree.ExteriorOrbit

namespace BDD.GeneralDegree.SmallBlocks

@[expose] public section

universe w
variable {K U H V : Type w} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup H] [Module K H] [AddCommGroup V] [Module K V]

theorem extend_embeddings [FiniteDimensional K V] (d : H ≃ₗ[K] V)
    (f : U →ₗ[K] H) (g : U →ₗ[K] V) (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ e : H ≃ₗ[K] V, e.toLinearMap.comp f = g := by
  obtain ⟨e, he⟩ := extend_two_embeddings (d.toLinearMap.comp f) g (d.injective.comp hf) hg
  exact ⟨d.trans e, (LinearMap.comp_assoc _ _ _).trans he⟩

def seedIncl : (j : ℕ) → U →ₗ[K] UnitTransfer.Coordinates K U j
  | 0 => LinearMap.id
  | j+1 => (LinearMap.inl K (UnitTransfer.Coordinates K U j) K).comp (seedIncl j)

theorem seedIncl_injective (j : ℕ) : Function.Injective (seedIncl (K := K) (U := U) j) := by
  induction j with
  | zero => exact fun _ _ h => h
  | succ _ ih => exact LinearMap.inl_injective.comp ih

theorem extend_planes_map [FiniteDimensional K U] {s c l : ℕ}
    (S : Configuration K U s c l) (j : ℕ) (i : Fin (s+1)) :
    (extend K U S j).planes i = (S.planes i).map (seedIncl j) := by
  induction j with
  | zero => exact (Submodule.map_id _).symm
  | succ j ih =>
    change ((extend K U S j).planes i).map (LinearMap.inl K _ K) =
      (S.planes i).map ((LinearMap.inl K _ K).comp (seedIncl j))
    rw [ih, Submodule.map_comp]

theorem embedded_wedge_orbits [FiniteDimensional K V] {I : Type*}
    (d : H ≃ₗ[K] V) (f : U →ₗ[K] H) (g : U →ₗ[K] V)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (W : I → Submodule K U) (p : ℕ) :
    UnitTransfer.OrbitRelated (⨆ i, wedgePiece ((W i).map f) p)
      (⨆ i, wedgePiece ((W i).map g) p) := by
  obtain ⟨e, he⟩ := extend_embeddings d f g hf hg
  refine ⟨e, ?_⟩
  rw [Submodule.map_iSup]
  apply iSup_congr
  intro i
  rw [RankCertificate.map_wedgePiece_equiv, ← Submodule.map_comp, he]

/-- Moving a plane before annihilation acts on its annihilator by the
contragredient representation. -/
theorem annihilator_map_between (U : Submodule K H) (g : H ≃ₗ[K] V) :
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

theorem embedded_dual_wedge_orbits [FiniteDimensional K V] {I : Type*}
    (d : H ≃ₗ[K] V) (f : U →ₗ[K] H) (g : U →ₗ[K] V)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (W : I → Submodule K U) (p : ℕ) :
    UnitTransfer.OrbitRelated (⨆ i, wedgePiece ((W i).map f).dualAnnihilator p)
      (⨆ i, wedgePiece ((W i).map g).dualAnnihilator p) := by
  obtain ⟨e, he⟩ := extend_embeddings d f g hf hg
  refine ⟨e.symm.dualMap, ?_⟩
  rw [Submodule.map_iSup]
  apply iSup_congr
  intro i
  rw [RankCertificate.map_wedgePiece_equiv, ← annihilator_map_between (g := e),
    ← Submodule.map_comp, he]

theorem small_witness_of_achieves {s : MixedState} {u v : ℕ}
    {ps : List (BlockMultiplicity × Projection)}
    (hb : s.blocks = blocks u v) (hp : s.projections = some ps) (w : SmallAchieves K s) :
    MixedOrbitWitness (s.degree-1) s.tangents s.cones (min (capacity s.degree s.height) (nominal s ps))
      (fun j : Fin u ⊕ Fin v => templateAt K s.degree s.height s.tag s.dual (slotKind j)) := by
  obtain ⟨u',v',ps',hb',hp',_,_,hw⟩ := w
  obtain ⟨rfl,rfl⟩ := blocks_injective (hb'.symm.trans hb)
  obtain rfl := Option.some.inj (hp'.symm.trans hp)
  exact hw

end
end BDD.GeneralDegree.SmallBlocks
