module

public import BDdGLeanFormalization.GeneralDegree.SmallBlocks.TemplateTransport
public import BDdGLeanFormalization.GeneralDegree.DegreeFive.AffineWedge
import Mathlib.Tactic

/-! # One affine deformation for an entire heterogeneous configuration -/

open Module exteriorPower Set
namespace BDD.GeneralDegree.SmallBlocks

open UnitTransfer

@[expose] public section

universe w
variable {K V W : Type w} [Field K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W]

set_option maxHeartbeats 1500000 in
theorem lift_affine_mixed_witness [Infinite K] {G : Type*} [Fintype G] {p a b target : ℕ}
    (m : G → ℕ) (F D : (i : G) → Fin (m i) → Fin p → V)
    (Q : G → Submodule K (⋀[K]^(p+1) W)) (place : V ≃ₗ[K] W)
    (orbit : ∀ (t : K), t ≠ 0 → ∀ i,
      OrbitRelated (⨆ j, wedgePiece (Submodule.span K (range (fun l => F i j l+t • D i j l))) p) (Q i))
    (w : MixedOrbitWitness p a b target (fun i =>
      ⨆ j, wedgePiece (Submodule.span K (range (F i j))) p)) :
    MixedOrbitWitness p a b target Q := by
  obtain ⟨T,C,g,hT,hC,hr⟩ := w
  have frame (P : Submodule K V) {j : ℕ} (hj : finrank K P = j) :
      ∃ F : Fin j → V, Submodule.span K (range F) = P := by
    let b := Module.finBasisOfFinrankEq K P hj
    refine ⟨P.subtype ∘ b,?_⟩
    rw [range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
  choose TF hTF using fun i => frame (T i) (hT i)
  choose CF hCF using fun i => frame (C i) (hC i)
  let I := Fin a ⊕ Fin b ⊕ (Σ i : G, Fin (m i))
  let n : I → ℕ
    | .inl _ => p+1
    | .inr _ => p
  let f : (i : I) → Fin (n i) → V
    | .inl i => TF i
    | .inr (.inl i) => CF i
    | .inr (.inr i) => g i.1 ∘ F i.1 i.2
  let d : (i : I) → Fin (n i) → V
    | .inl _ => 0
    | .inr (.inl _) => 0
    | .inr (.inr i) => g i.1 ∘ D i.1 i.2
  let U (t : K) (i : G) :=
    ⨆ j, wedgePiece (Submodule.span K (range (fun l => F i j l+t • D i j l))) p
  have hsum (t : K) :
      (⨆ i : I, wedgePiece (Submodule.span K (range (fun j => f i j+t • d i j))) p) =
        (((⨆ i, wedgePiece (T i) p) ⊔ ⨆ i, wedgePiece (C i) p) ⊔
          ExteriorOrbit.orbitSum (U t) g) := by
    have hm (i : G) (j : Fin (m i)) :
        wedgePiece (Submodule.span K (range (fun l =>
          f (.inr (.inr ⟨i,j⟩)) l+t • d (.inr (.inr ⟨i,j⟩)) l))) p =
          moved (wedgePiece (Submodule.span K (range (fun l => F i j l+t • D i j l))) p) (g i) := by
      unfold moved
      rw [RankCertificate.map_wedgePiece_equiv, Submodule.map_span, ← range_comp]
      congr 3
      funext l
      simp [f,d,Function.comp_def,map_add,map_smul]
    have hleft (i : Fin a) : (fun j => f (.inl i) j+t • d (.inl i) j) = TF i := by
      funext j
      simp [f,d]
    have hright (i : Fin b) : (fun j => f (.inr (.inl i)) j+t • d (.inr (.inl i)) j) = CF i := by
      funext j
      simp [f,d]
    simp only [I,iSup_sum,iSup_sigma,hleft,hright,hTF,hCF,hm,ExteriorOrbit.orbitSum,
      U,Submodule.map_iSup,sup_assoc]
  have hr' : target ≤ finrank K ↥(⨆ i : I, wedgePiece (Submodule.span K (range (f i))) p) := by
    have h0 := hsum 0
    simp only [zero_smul,add_zero,U] at h0
    rwa [h0]
  obtain ⟨t,ht,hrt⟩ := DegreeFive.exists_nonzero_affine_wedge_rank p f d target hr'
  rw [hsum t] at hrt
  exact (show MixedOrbitWitness p a b target (U t) from ⟨T,C,g,hT,hC,hrt⟩).transport_retemplate
    place (fun i => (orbit t ht i).symm)

end
end BDD.GeneralDegree.SmallBlocks
