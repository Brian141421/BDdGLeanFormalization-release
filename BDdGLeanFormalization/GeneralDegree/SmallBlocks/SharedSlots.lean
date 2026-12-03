module

public import BDdGLeanFormalization.GeneralDegree.SmallBlocks.Witness
public import BDdGLeanFormalization.GeneralDegree.UnitRootGeometry
public import BDdGLeanFormalization.GeneralDegree.UnitInternalSoundness
public import BDdGLeanFormalization.GeneralDegree.DegreeFive.AffineWedge
import Mathlib.Tactic

/-! # Pointwise embedding comparison and shared trace and quotient rank witnesses -/

open Module exteriorPower exteriorPower.Hyperplane
open BDD.GeneralDegree.ExteriorOrbit

namespace BDD.GeneralDegree.SmallBlocks
open UnitTransfer

@[expose] public section

universe w
variable {K H V : Type w} [Field K]
  [AddCommGroup H] [Module K H]
  [AddCommGroup V] [Module K V]

/-- The extension is required to match the embeddings pointwise, not just
map their ranges onto one another. -/
theorem extend_two_embeddings [FiniteDimensional K H] {U : Type w} [AddCommGroup U] [Module K U]
    (f g : U →ₗ[K] H) (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ e : H ≃ₗ[K] H, e.toLinearMap.comp f = g := by
  let ef : U ≃ₗ[K] f.range := LinearEquiv.ofBijective f.rangeRestrict
    ⟨fun x y h => hf (congrArg Subtype.val h), f.surjective_rangeRestrict⟩
  let eg : U ≃ₗ[K] g.range := LinearEquiv.ofBijective g.rangeRestrict
    ⟨fun x y h => hg (congrArg Subtype.val h), g.surjective_rangeRestrict⟩
  obtain ⟨e,he⟩ := Submodule.exists_linearEquiv_restrict_eq (ef.symm.trans eg)
  refine ⟨e,?_⟩
  ext x
  have hx := he (ef x)
  change (((ef.symm.trans eg) (ef x) : g.range) : H) = e (f x) at hx
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] at hx
  exact hx.symm

/-- Change the orbit representative separately in each slot. This does not
move the ordinary planes, and does not require the representatives for
different labels to be related by the same equivalence. -/
theorem MixedOrbitWitness.retemplate {G : Type*} {p a b target : ℕ}
    {Q P : G → Submodule K (⋀[K]^(p+1) H)}
    (w : MixedOrbitWitness p a b target Q)
    (he : ∀ i, OrbitRelated (P i) (Q i)) : MixedOrbitWitness p a b target P := by
  obtain ⟨T,C,g,hT,hC,hr⟩ := w
  choose e he using he
  refine ⟨T,C,fun i => (e i).trans (g i),hT,hC,?_⟩
  have heq : orbitSum P (fun i => (e i).trans (g i)) = orbitSum Q g := by
    unfold orbitSum
    apply iSup_congr
    intro i
    rw [← exterior_submodule_map_trans (P i) (e i) (g i), he i]
  rwa [heq]

/-- Common transport for the ambient space, independent comparison for each
marked representative. Note the direction of the orbit comparisons. -/
theorem MixedOrbitWitness.transport_retemplate {G : Type*} {p a b target : ℕ}
    {Q : G → Submodule K (⋀[K]^(p+1) H)}
    {P : G → Submodule K (⋀[K]^(p+1) V)}
    (w : MixedOrbitWitness p a b target Q) (d : H ≃ₗ[K] V)
    (he : ∀ i, OrbitRelated (P i) (Q i)) : MixedOrbitWitness p a b target P := by
  apply (w.transport d).retemplate
  intro i
  exact (he i).trans ⟨d,rfl⟩

/-- Reindex the ordinary families without changing the marked slot type.
This is the heterogeneous version of UnitTransfer.witness_of_families. -/
theorem mixedWitness_of_families {I J G : Type*} [Fintype I] [Fintype J]
    {p a b target : ℕ} {Q : G → Submodule K (⋀[K]^(p+1) H)}
    (T : I → Submodule K H) (C : J → Submodule K H) (g : G → H ≃ₗ[K] H)
    (hi : Fintype.card I = a) (hj : Fintype.card J = b)
    (hT : ∀ i, finrank K (T i) = p+1) (hC : ∀ j, finrank K (C j) = p)
    (hr : target ≤ finrank K ↥(((⨆ i, wedgePiece (T i) p) ⊔
      (⨆ j, wedgePiece (C j) p)) ⊔ orbitSum Q g)) :
    MixedOrbitWitness p a b target Q := by
  let e := (finCongr hi.symm).trans (Fintype.equivFin I).symm
  let f := (finCongr hj.symm).trans (Fintype.equivFin J).symm
  refine ⟨T ∘ e,C ∘ f,g,fun i => hT _,fun j => hC _,?_⟩
  change target ≤ finrank K ↥(((⨆ i, wedgePiece (T (e i)) p) ⊔
    (⨆ j, wedgePiece (C (f j)) p)) ⊔ orbitSum Q g)
  rwa [e.surjective.iSup_comp (fun i => wedgePiece (T i) p),
    f.surjective.iSup_comp (fun j => wedgePiece (C j) p)]

/-- Empty group indices can be replaced by any family of zero templates.
The ordinary witness is unchanged. -/
theorem mixedWitness_add_zero_slots {G J : Type*} [IsEmpty J]
    {p a b target : ℕ} {Q : J → Submodule K (⋀[K]^(p+1) H)}
    (w : MixedOrbitWitness p a b target Q) :
    MixedOrbitWitness p a b target (fun _ : G => (⊥ : Submodule K (⋀[K]^(p+1) H))) := by
  obtain ⟨T,C,g,hT,hC,hr⟩ := w
  have he : orbitSum Q g = ⊥ := iSup_of_empty _
  rw [he,sup_bot_eq] at hr
  refine ⟨T,C,fun _ => LinearEquiv.refl K H,hT,hC,?_⟩
  have hz : orbitSum (fun _ : G => (⊥ : Submodule K (⋀[K]^(p+1) H)))
      (fun _ => LinearEquiv.refl K H) = ⊥ := by
    apply iSup_eq_bot.mpr
    intro i
    exact Submodule.map_bot _
  rwa [hz, sup_bot_eq]

/-- A single shared-parameter theorem for the actual product subspaces in
all three internal rules AND the graph-sum root rule. -/
noncomputable def movedProductSum {I : Type*} (p q : ℕ)
    (P : I → Submodule K ((⋀[K]^p H) × (⋀[K]^q H)))
    (g : I → H ≃ₗ[K] H) : Submodule K ((⋀[K]^p H) × (⋀[K]^q H)) :=
  ⨆ i, (P i).map ((extEquiv p (g i)).prodCongr (extEquiv q (g i))).toLinearMap

theorem glue_actual_slots [Infinite K] [FiniteDimensional K H] {I : Type*} [Fintype I] {p q l r pl pr : ℕ}
    (P : I → Submodule K ((⋀[K]^p H) × (⋀[K]^q H)))
    (hl : ∃ g, min l pl ≤ finrank K ↥(orbitSum (fun i => PureCone.leftTrace (P i)) g))
    (hr : ∃ g, min r pr ≤ finrank K ↥(orbitSum (fun i => PureCone.rightTrace (P i)) g))
    (hc : Compatible ((pl : ℤ)+pr-l-r) ((pl : ℤ)-l) ((pr : ℤ)-r)) :
    ∃ g, min (l+r) (pl+pr) ≤ finrank K ↥(movedProductSum p q P g) := by
  apply ExteriorOrbit.exists_signed_parent_rank (Module.finBasis K H)
    (fun i => PureCone.leftTrace (P i)) (fun i => PureCone.rightTrace (P i))
    (movedProductSum p q P) _ _ hl hr hc
  · intro g
    apply iSup_le
    intro i
    change (PureCone.leftTrace (P i)).map (extEquiv p (g i)).toLinearMap ≤ _
    rw [← leftTrace_prodMap (P i) (extEquiv p (g i)) (extEquiv q (g i))]
    exact Submodule.comap_mono (le_iSup (fun j => (P j).map
      ((extEquiv p (g j)).prodCongr (extEquiv q (g j))).toLinearMap) i)
  · intro g
    apply iSup_le
    intro i
    change (PureCone.rightTrace (P i)).map (extEquiv q (g i)).toLinearMap ≤ _
    rw [← rightTrace_prodMap (P i) (extEquiv p (g i)) (extEquiv q (g i))]
    exact Submodule.map_mono (le_iSup (fun j => (P j).map
      ((extEquiv p (g j)).prodCongr (extEquiv q (g j))).toLinearMap) i)

/-- Reconstruction in the actual parent exterior space. The same g is
used for both trace and quotient. -/
theorem joined_movedProductSum {I : Type*} {p : ℕ}
    (P : I → Submodule K ((⋀[K]^(p+1) H) × (⋀[K]^p H)))
    (g : I → H ≃ₗ[K] H) :
    (movedProductSum (p+1) p P g).map (join (H := H) p) =
      orbitSum (fun i => (P i).map (join (H := H) p))
        (fun i => (g i).prodCongr (LinearEquiv.refl K K)) := by
  exact moved_join_iSup P g

end
end BDD.GeneralDegree.SmallBlocks
