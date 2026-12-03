module

public import BDdGLeanFormalization.GeneralDegree.FixedRectangular.GroupedLayers
public import BDdGLeanFormalization.GeneralDegree.UnitSlots
public import BDdGLeanFormalization.GeneralDegree.SquareTerminal
import Mathlib.Tactic

/-! # Filling the fixed grouped exterior square and returning to the whole-block orbits -/

open Module exteriorPower ExteriorSquare
namespace BDD.GeneralDegree.FixedRectangular

open SmallBlocks

@[expose] public section

universe w
variable {K H : Type w} [Field K] [AddCommGroup H] [Module K H] [FiniteDimensional K H]

theorem packed_squareFamily4_with_tangent {n a b w u v : ℕ}
    (hH : finrank K H = n+2*a) (ha : a ≤ 1) (p : Packed4 n w u v)
    (hb : 3*(b+2*w+3*u+4*v) = n.choose 2) :
    ∃ (T : Fin a → Submodule K H) (F : SquareFamily4 K H b w u v),
      (∀ i, finrank K (T i) = 2) ∧ ((⨆ i, wedgePiece (T i) 1) ⊔ F.space) = ⊤ := by
  have hn := p.dimension
  rcases show a=0 ∨ a=1 by omega with rfl|rfl
  · simp only [Nat.mul_zero,Nat.add_zero] at hH
    obtain ⟨F,hF⟩ := packed_squareFamily4 hH p hb
    exact ⟨Fin.elim0,F,fun i => i.elim0, by simp [hF]⟩
  · obtain ⟨U,hU⟩ := UnitTransfer.plane_of_dimension (K := K) (H := H) 2 (by omega)
    have hdim : finrank K (H ⧸ U) = n := by
      have hs := U.finrank_quotient_add_finrank
      omega
    obtain ⟨F,hF⟩ := packed_squareFamily4 hdim p hb
    obtain ⟨e, he⟩ := U.mkQ.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.2 U.mkQ_surjective)
    have hi : Function.Injective e :=
      (show Function.RightInverse e U.mkQ from fun x => LinearMap.congr_fun he x).injective
    let W := F.map e hi
    let f := exteriorPower.map 2 U.mkQ
    have hmap : W.space.map f = ⊤ := by
      rw [SquareFamily4.space_map,← Submodule.map_comp,← exteriorPower.map_comp,he,
        exteriorPower.map_id,Submodule.map_id,hF]
    refine ⟨fun _ => U,W,fun _ => hU,?_⟩
    rw [iSup_const,← square_quotient_kernel U hU]
    apply top_le_iff.mp
    intro x _
    obtain ⟨y,hy,heq⟩ := Submodule.mem_map.mp (hmap ▸ Submodule.mem_top (x := f x))
    have hz : x-y ∈ f.ker := by rw [LinearMap.mem_ker,map_sub,heq,sub_self]
    have h1 : f.ker ≤ f.ker ⊔ W.space := le_sup_left
    have h2 : W.space ≤ f.ker ⊔ W.space := le_sup_right
    simpa using (f.ker ⊔ W.space).add_mem (h1 hz) (h2 hy)


/-- A single allowed automorphism for each complete FOUR, FIVE or TWO block
suffices for full exterior-square rank. -/
theorem packed_square_orbits4 [Infinite K] {n a b w u v : ℕ}
    (hH : finrank K H = n+2*a) (ha : a ≤ 1) (p : Packed4 n w u v)
    (hb : 3*(b+2*w+3*u+4*v) = n.choose 2)
    (e₄ : ((Fin 4 → K) × K) →ₗ[K] H) (e₅ : (Fin 7 → K) →ₗ[K] H) (e₂ : (Fin 9 → K) →ₗ[K] H)
    (he₄ : Function.Injective e₄) (he₅ : Function.Injective e₅) (he₂ : Function.Injective e₂) :
    ∃ (T : Fin a → Submodule K H) (C : Fin b → Submodule K H)
      (g₄ : Fin w → H ≃ₗ[K] H) (g₅ : Fin u → H ≃ₗ[K] H) (g₂ : Fin v → H ≃ₗ[K] H),
      (∀ i, finrank K (T i) = 2) ∧ (∀ i, finrank K (C i) = 3) ∧
      ((((⨆ i, wedgePiece (T i) 1) ⊔ (⨆ i, powerPiece (C i) 2)) ⊔
        (⨆ i, fourSquare ((g₄ i).toLinearMap.comp e₄))) ⊔
        (⨆ i, fiveSquare ((g₅ i).toLinearMap.comp e₅))) ⊔
        (⨆ i, twoSquare ((g₂ i).toLinearMap.comp e₂)) = ⊤ := by
  obtain ⟨T,F,hT,hF⟩ := packed_squareFamily4_with_tangent hH ha p hb
  obtain ⟨r₄,hr₄⟩ := e₄.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr he₄)
  obtain ⟨r₅,hr₅⟩ := e₅.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr he₅)
  obtain ⟨r₂,hr₂⟩ := e₂.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr he₂)
  let S := Fin a ⊕ Fin b ⊕ Fin w ⊕ Fin u ⊕ Fin v
  let Q : S → Submodule K (⋀[K]^2 H) := Sum.elim (fun i => wedgePiece (T i) 1)
    (Sum.elim (fun i => powerPiece (F.ordinary i).val 2)
      (Sum.elim (fun _ => fourSquare e₄) (Sum.elim (fun _ => fiveSquare e₅) fun _ => twoSquare e₂)))
  let f : S → H →ₗ[K] H := Sum.elim (fun _ => LinearMap.id) (Sum.elim (fun _ => LinearMap.id)
    (Sum.elim (fun i => (F.four i).comp r₄)
      (Sum.elim (fun i => (F.five i).comp r₅) fun i => (F.two i).comp r₂)))
  have hf : (⨆ i, (Q i).map (exteriorPower.map 2 (f i))) = ⊤ := by
    simp only [S,Q,f,iSup_sum,Sum.elim_inl,Sum.elim_inr,exteriorPower.map_id,Submodule.map_id]
    simp only [fourSquare,fiveSquare,twoSquare,Submodule.map_iSup,powerPiece_map_linear,
      ← Submodule.map_comp,LinearMap.comp_assoc,hr₄,hr₅,hr₂,LinearMap.comp_id]
    rw [← hF]
    let A := ⨆ i, wedgePiece (T i) 1
    let B := ⨆ i, powerPiece (F.ordinary i).val 2
    let C := ⨆ i, fourSquare (F.four i)
    let D := ⨆ i, fiveSquare (F.five i)
    let E := ⨆ i, twoSquare (F.two i)
    change A ⊔ (B ⊔ (C ⊔ (D ⊔ E))) = A ⊔ (((B ⊔ D) ⊔ E) ⊔ C)
    ac_rfl
  let d := finrank K (⋀[K]^2 H)
  obtain ⟨g,hg⟩ := ExteriorOrbit.exists_orbit_of_linear_maps (Module.finBasis K H) Q
    (target := d) ⟨f,by rw [hf,finrank_top]⟩
  have htop : ExteriorOrbit.orbitSum Q g = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((Submodule.finrank_le _).antisymm hg)
  let gT (i : Fin a) := g (.inl i)
  let gC (i : Fin b) := g (.inr (.inl i))
  let g₄ (i : Fin w) := g (.inr (.inr (.inl i)))
  let g₅ (i : Fin u) := g (.inr (.inr (.inr (.inl i))))
  let g₂ (i : Fin v) := g (.inr (.inr (.inr (.inr i))))
  refine ⟨fun i => (T i).map (gT i).toLinearMap,
    fun i => (F.ordinary i).val.map (gC i).toLinearMap,g₄,g₅,g₂,
    fun i => ((gT i).finrank_map_eq _).trans (hT i),
    fun i => ((gC i).finrank_map_eq _).trans (F.ordinary i).property,?_⟩
  simp only [ExteriorOrbit.orbitSum,S,Q,iSup_sum,Sum.elim_inl,Sum.elim_inr,
    RankCertificate.map_wedgePiece_equiv,powerPiece_map_linear,fourSquare,fiveSquare,twoSquare,
    Submodule.map_iSup,← Submodule.map_comp] at htop
  simpa only [gT,gC,g₄,g₅,g₂,fourSquare,fiveSquare,twoSquare,sup_assoc] using htop

end
end BDD.GeneralDegree.FixedRectangular
