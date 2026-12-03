module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.ProxyFrames
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.OrdinaryCubic
public import BDdGLeanFormalization.GeneralDegree.SmallBlocks.TemplateTransport
public import BDdGLeanFormalization.GeneralDegree.Multiway.Proxy
import Mathlib.Tactic

open Module Set exteriorPower

namespace BDD.GeneralDegree.CubicAlternative

open Multiway

@[expose] public section

universe u
variable {K H V : Type u} [Field K] [AddCommGroup H] [Module K H] [FiniteDimensional K H]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] {I : Type*} [Fintype I]

/-- Exact placement of an ordered independent collection of planes, in
one ambient equivalence and on the original shared slot. -/
theorem place_group_of_full_frames {d : I → ℕ} (U : I → Submodule K H)
    (hd : ∀ i, finrank K (U i) = d i)
    (hsum : (∑ i, d i) ≤ finrank K ↥(⨆ i, U i))
    (e : H ≃ₗ[K] V)
    (w : (i : I) → Fin (d i) → V)
    (hw : LinearIndependent K (fun z : Σ i, Fin (d i) => w z.1 z.2)) :
    ∃ g : H ≃ₗ[K] V, ∀ i, (U i).map g.toLinearMap = Submodule.span K (range (w i)) := by
  classical
  let P : Submodule K H := ⨆ i, U i
  choose v hv he using fun i => full_frame_of_plane (hd i)
  have hv' : LinearIndependent K (fun z : Σ i, Fin (d i) => v z.1 z.2) := by
    rw [linearIndependent_iff_card_le_finrank_span,Fintype.card_sigma,Set.finrank,span_group_frame]
    rw [iSup_congr he]
    simpa only [Fintype.card_fin] using hsum
  let uv (i : I) (j : Fin (d i)) : P :=
    ⟨v i j,(le_iSup U i) (he i ▸ Submodule.subset_span (mem_range_self j))⟩
  have hli : LinearIndependent K (fun z : Σ i, Fin (d i) => uv z.1 z.2) := by
    apply LinearIndependent.of_comp P.subtype
    exact hv'
  have hspan (i : I) : (Submodule.span K (range (uv i))).map P.subtype = U i := by
    rw [Submodule.map_span,← Set.range_comp]
    exact he i
  have htop : (⨆ i, Submodule.span K (range (uv i))) = ⊤ := by
    apply Submodule.map_injective_of_injective (f := P.subtype) Subtype.val_injective
    rw [Submodule.map_iSup,iSup_congr hspan,Submodule.map_top,Submodule.range_subtype]
  obtain ⟨f,hf,hfspan⟩ := embed_full_group_frames uv w hli htop hw
  obtain ⟨g,hg⟩ := SmallBlocks.extend_embeddings e P.subtype f Subtype.val_injective hf
  refine ⟨g,fun i => ?_⟩
  rw [← hspan i,← Submodule.map_comp,hg,hfspan]

/-- The proxy planes of a forward enhanced group can be placed into chosen
full frames. The entire enhanced exterior subspace is then contained in
their tangent sum under the same ambient equivalence. -/
theorem forward_enhanced_in_proxy_tangents {s n : ℕ} (hs : 1 ≤ s) (hn : s ≤ n)
    (e : ((Ax s → K) × (Fin n → K)) ≃ₗ[K] V)
    (w : Fin s → Fin 3 → V) (hw : LinearIndependent K (fun z : Σ _ : Fin s, Fin 3 => w z.1 z.2)) :
    ∃ g : ((Ax s → K) × (Fin n → K)) ≃ₗ[K] V,
      ((PairFamily.forward (K := K) hs).enhancement (forwardDirections hn)).map
        (exteriorPower.map 3 g.toLinearMap) ≤
        ⨆ i, wedgePiece (Submodule.span K (range (w i))) 2 := by
  let U := PairFamily.proxy (S := forwardTuple K hs) (forwardDirections hn)
  obtain ⟨g,hg⟩ := place_group_of_full_frames U (PairFamily.forward_proxy_dim hs hn) (by
    change (∑ _ : Fin s, 3) ≤ finrank K ↥(⨆ i, PairFamily.proxy (S := forwardTuple K hs) (forwardDirections hn) i)
    rw [PairFamily.forward_proxy_sum_rank (K := K) hs hn]
    simp [Nat.mul_comm]) e w hw
  refine ⟨g,?_⟩
  have hm := Submodule.map_mono (f := exteriorPower.map 3 g.toLinearMap)
    ((PairFamily.forward (K := K) hs).enhancement_le_proxy (forwardDirections hn))
  rw [Submodule.map_iSup] at hm
  simp only [RankCertificate.map_wedgePiece_equiv] at hm
  change _ ≤ ⨆ i, wedgePiece ((U i).map g.toLinearMap) 2 at hm
  rw [iSup_congr (fun i => congrArg (fun S => wedgePiece S 2) (hg i))] at hm
  exact hm

end
end BDD.GeneralDegree.CubicAlternative
