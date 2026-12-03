module

public import BDdGLeanFormalization.PureConeSplit
public import BDdGLeanFormalization.ExteriorFrames

/-! # Frame realization for a paired right-system block -/

open Module Set exteriorPower

namespace PureCone

@[expose] public section

/-- Two `(a+1)`-planes meeting in an `a`-plane can be represented by
a shared frame and one independent direction each. One more independent
direction completes the frame required by the paired outside-cone gadget. -/
theorem paired_right_frame_lift {K H : Type*} [Field K] [AddCommGroup H] [Module K H]
    [FiniteDimensional K H] {a : ℕ} {S T : Submodule K H}
    (hS : finrank K S = a+1) (hT : finrank K T = a+1)
    (hI : finrank K (S ⊓ T : Submodule K H) = a) (hH : a+2 < finrank K H) :
    ∃ (v : Fin a → H) (x y u : H),
      LinearIndependent K (Fin.snoc (Fin.snoc (Fin.snoc v x) y) u) ∧
      Submodule.span K (Set.range (Fin.snoc v x)) = S ∧
      Submodule.span K (Set.range (Fin.snoc v y)) = T := by
  let I := S ⊓ T
  change finrank K I = a at hI
  let b := finBasisOfFinrankEq K I hI
  let v : Fin a → H := fun i => b i
  have hv : LinearIndependent K v := b.linearIndependent.map' I.subtype (by simp)
  have hvI : Submodule.span K (Set.range v) = I :=
    (I.span_range_subtype_eq_top_iff (fun i => (b i).property)).mp b.span_eq
  have hxlt : I < S := Submodule.lt_of_le_of_finrank_lt_finrank inf_le_left (by omega)
  have hylt : I < T := Submodule.lt_of_le_of_finrank_lt_finrank inf_le_right (by omega)
  obtain ⟨x,hxS,hxI⟩ := (Set.not_subset.mp (fun h => hxlt.not_ge h))
  obtain ⟨y,hyT,hyI⟩ := (Set.not_subset.mp (fun h => hylt.not_ge h))
  have hxs : x ∉ Submodule.span K (Set.range v) := by rwa [hvI]
  have hys : y ∉ Submodule.span K (Set.range v) := by rwa [hvI]
  have hbasis (A : Submodule K H) (hA : finrank K A = a+1) (hIA : I ≤ A) (z : H)
      (hzA : z ∈ A) (hz : z ∉ Submodule.span K (Set.range v)) :
      Submodule.span K (Set.range (Fin.snoc v z)) = A := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Fin.range_snoc, Submodule.span_le]
      exact Set.insert_subset hzA (fun w hw => hIA (hvI ▸ Submodule.subset_span hw))
    · rw [finrank_span_eq_card (hv.finSnoc hz), Fintype.card_fin, hA]
  have hspanS := hbasis S hS inf_le_left x hxS hxs
  have hspanT := hbasis T hT inf_le_right y hyT hys
  have hxy : y ∉ Submodule.span K (Set.range (Fin.snoc v x)) := by
    rw [hspanS]
    exact fun hyS => hyI ⟨hyS,hyT⟩
  obtain ⟨u,hu⟩ := exists_linearIndependent_snoc_of_lt_finrank ((hv.finSnoc hxs).finSnoc hxy) hH
  exact ⟨v,x,y,u,hu,hspanS,hspanT⟩

/-- A proper span in an exterior power omits a decomposable coordinate vector. -/
theorem exists_decomposable_outside {K H I : Type*} [Field K] [AddCommGroup H]
    [Module K H] [LinearOrder I] (b : Basis I K H) (q : ℕ)
    {S : Submodule K (⋀[K]^q H)} (hS : S ≠ ⊤) :
    ∃ t : Set.powersetCard I q, ιMulti K q (b ∘ Set.powersetCard.ofFinEmbEquiv.symm t) ∉ S := by
  by_contra! h
  apply hS
  apply top_le_iff.mp
  rw [← (b.exteriorPower q).span_eq, Submodule.span_le]
  rintro _ ⟨t,rfl⟩
  simpa [Basis.exteriorPower, exteriorPower.basis_apply, exteriorPower.ιMulti_family] using h t

/-- An independent new Plücker direction is available on a principal open
of the full frame parameters whenever the fixed span is proper. -/
theorem generic_decomposable_outside {K H I : Type*} [Field K] [AddCommGroup H]
    [Module K H] [Fintype I] [LinearOrder I] (b : Basis I K H) (q : ℕ)
    {S : Submodule K (⋀[K]^q H)} (hS : S ≠ ⊤) :
    PolynomialRank.Generic (fun x : Fin q × I → K => ιMulti K q (frameAt b x) ∉ S) := by
  obtain ⟨s,hs⟩ := exists_decomposable_outside b q hS
  obtain ⟨ℓ,hℓ,hker⟩ := Submodule.exists_le_ker_of_notMem hs
  let t : Set.powersetCard (Fin q) q := Set.powersetCard.ofFinEmbEquiv ((OrderIso.refl _).toOrderEmbedding)
  let L : (⋀[K]^q H) →ₗ[K] (Unit → K) := LinearMap.pi fun _ => ℓ
  let p := exteriorFrameMatrix b L q () t
  have he (x : Fin q × I → K) :
      MvPolynomial.eval x p = ℓ (ιMulti K q (frameAt b x)) := by
    have h := congrFun (exteriorFrameMatrix_col b L x t) ()
    simpa [p, L, t, ιMulti_family, Matrix.col, Set.powersetCard.ofFinEmbEquiv.symm_apply_apply] using h
  obtain ⟨x₀,hx₀⟩ := frameAt_surjective b q (b ∘ Set.powersetCard.ofFinEmbEquiv.symm s)
  refine ⟨p, fun hz => hℓ ?_, fun x hx hmem => hx ?_⟩
  · rw [← hx₀, ← he, hz, map_zero]
  · rw [he]
    exact hker hmem

end

end PureCone
