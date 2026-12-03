module

public import BDdGLeanFormalization.GeneralDegree.CommonFrames
public import BDdGLeanFormalization.GeneralDegree.UnitWitness
import Mathlib.Tactic

/-! # A polynomial rank lift with one shared deformation parameter -/

open Module exteriorPower exteriorPower.Hyperplane Set Set.powersetCard MvPolynomial PolynomialRank

namespace BDD.GeneralDegree.DegreeFive
open UnitTransfer ExteriorOrbit

@[expose] public section

universe u
variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

set_option maxHeartbeats 700000 in
/-- All columns are evaluated from affine frames in one common parameter.
The ambient directions used to generate the cones are held fixed. -/
theorem exists_nonzero_affine_wedge_rank [Infinite K] {I : Type*} [Fintype I] {d : I → ℕ}
    (p : ℕ) (F D : ∀ i, Fin (d i) → V) (r : ℕ)
    (hr : r ≤ finrank K ↥(⨆ i, wedgePiece (Submodule.span K (range (F i))) p)) :
    ∃ t : K, t ≠ 0 ∧ r ≤ finrank K ↥(⨆ i,
      wedgePiece (Submodule.span K (range (fun j => F i j+t • D i j))) p) := by
  classical
  let ι := Fin (finrank K V)
  let B := Module.finBasis K V
  let C := (B.exteriorPower (p+1)).equivFun
  let A := commonFrameMatrix (d := d) (p := fun _ => p) (c := fun _ => ι) B
    (fun _ j => C.toLinearMap.comp (wedgeRight p (B j)))
  let φ (u : Σ i, Fin (d i) × ι) : MvPolynomial Unit K :=
    MvPolynomial.C (B.equivFun (F u.1 u.2.1) u.2.2) +
      MvPolynomial.C (B.equivFun (D u.1 u.2.1) u.2.2) * X ()
  have he (x : Unit → K) (i : I) :
      frameAt B (s := d i) (fun u => eval x (φ ⟨i,u⟩)) = fun j => F i j+x () • D i j := by
    funext j
    apply B.equivFun.injective
    funext k
    change B.equivFun (B.equivFun.symm (fun k => eval x (φ ⟨i,j,k⟩))) k = _
    rw [LinearEquiv.apply_symm_apply]
    simp [φ,smul_eq_mul,mul_comm]
  have hspace (x : Unit → K) :
      colSpace A (fun u => eval x (φ u)) =
        (⨆ i, wedgePiece (Submodule.span K (range (fun j => F i j+x () • D i j))) p).map C.toLinearMap := by
    unfold A
    rw [colSpace_commonFrameMatrix]
    simp_rw [he,Submodule.map_iSup,wedgePiece_eq_iSup_wedgeRight B]
    simp only [Submodule.map_iSup,← Submodule.map_comp]
    rfl
  have hRank (x : Unit → K) : (A.map (eval fun u => eval x (φ u))).rank =
      finrank K ↥(⨆ i, wedgePiece (Submodule.span K (range (fun j => F i j+x () • D i j))) p) := by
    rw [Matrix.rank_eq_finrank_span_cols]
    change finrank K (colSpace A (fun u => eval x (φ u))) = _
    rw [hspace,C.finrank_map_eq]
  have hz (i : I) : (fun j => F i j+(0 : K) • D i j) = F i := by
    funext j
    rw [zero_smul,add_zero]
  have hgeneric := generic_specialized_rank A φ (b := r)
    ⟨fun _ => 0,by
      rw [hRank]
      have heq : (⨆ i : I, wedgePiece (Submodule.span K
        (range (fun j => F i j+(0 : K) • D i j))) p) =
          ⨆ i, wedgePiece (Submodule.span K (range (F i))) p :=
        iSup_congr fun i => congrArg (fun f : Fin (d i) → V => wedgePiece (Submodule.span K (range f)) p) (hz i)
      exact (congrArg (fun S : Submodule K (⋀[K]^(p+1) V) => r ≤ finrank K S) heq).mpr hr⟩
  have hnonzero : Generic (fun x : Unit → K => x () ≠ 0) := by
    exact ⟨X (),X_ne_zero _,fun x h => by simpa using h⟩
  obtain ⟨x,hx,hxr⟩ := (hnonzero.and hgeneric).exists
  exact ⟨x (),hx,(hRank x) ▸ hxr⟩

private theorem submodule_frame (W : Submodule K V) (n : ℕ) (hn : finrank K W = n) :
    ∃ f : Fin n → V, Submodule.span K (range f) = W := by
  let b := Module.finBasisOfFinrankEq K W hn
  refine ⟨W.subtype ∘ b,?_⟩
  rw [range_comp,← Submodule.map_span,b.span_eq,Submodule.map_top,Submodule.range_subtype]

set_option maxHeartbeats 1200000 in
/-- Transport a mixed witness from a limit to a legal member of an affine family,
while keeping the ordinary tangent and cone planes fixed. -/
theorem lift_affine_unit_witness [Infinite K] {W : Type u} [AddCommGroup W] [Module K W]
    {a b m r : ℕ} (F D : Fin 3 → Fin 4 → V)
    (Q : Submodule K (⋀[K]^5 W)) (place : V ≃ₗ[K] W)
    (orbit : ∀ t : K, t ≠ 0 →
      OrbitRelated (⨆ i, wedgePiece (Submodule.span K (range (fun j => F i j+t • D i j))) 4) Q)
    (w : Witness 4 a b m r (⨆ i, wedgePiece (Submodule.span K (range (F i))) 4)) :
    Witness 4 a b m r Q := by
  obtain ⟨T,C,g,hT,hC,hr⟩ := w
  choose TF hTF using fun i => submodule_frame (T i) 5 (hT i)
  choose CF hCF using fun i => submodule_frame (C i) 4 (hC i)
  let I := Fin a ⊕ Fin b ⊕ (Fin m × Fin 3)
  let n : I → ℕ
    | .inl _ => 5
    | .inr _ => 4
  let f : (i : I) → Fin (n i) → V
    | .inl i => TF i
    | .inr (.inl i) => CF i
    | .inr (.inr i) => g i.1 ∘ F i.2
  let d : (i : I) → Fin (n i) → V
    | .inl _ => 0
    | .inr (.inl _) => 0
    | .inr (.inr i) => g i.1 ∘ D i.2
  let U (t : K) := ⨆ i, wedgePiece (Submodule.span K (range (fun j => F i j+t • D i j))) 4
  have hsum (t : K) :
      (⨆ i : I, wedgePiece (Submodule.span K (range (fun j => f i j+t • d i j))) 4) =
        (((⨆ i, wedgePiece (T i) 4) ⊔ ⨆ i, wedgePiece (C i) 4) ⊔
          orbitSum (fun _ => U t) g) := by
    have hunit (i : Fin m) (j : Fin 3) :
        wedgePiece (Submodule.span K (range (fun l =>
          f (.inr (.inr (i,j))) l+t • d (.inr (.inr (i,j))) l))) 4 =
          moved (wedgePiece (Submodule.span K (range (fun l => F j l+t • D j l))) 4) (g i) := by
      unfold moved
      rw [RankCertificate.map_wedgePiece_equiv,Submodule.map_span,← range_comp]
      congr 3
      funext l
      simp [f,d,Function.comp_def,map_add,map_smul]
    simp only [I,iSup_sum,iSup_prod]
    have hleft (i : Fin a) : (fun j => f (.inl i) j+t • d (.inl i) j) = TF i := by
      funext j
      simp [f,d]
    have hright (i : Fin b) : (fun j => f (.inr (.inl i)) j+t • d (.inr (.inl i)) j) = CF i := by
      funext j
      simp [f,d]
    simp only [hleft,hright,hTF,hCF,hunit,orbitSum,U,Submodule.map_iSup,sup_assoc]
  have hr' : r ≤ finrank K ↥(⨆ i : I, wedgePiece (Submodule.span K (range (f i))) 4) := by
    have h0 := hsum 0
    simp only [zero_smul,add_zero,U] at h0
    rw [h0]
    exact hr
  obtain ⟨t,ht,hr⟩ := exists_nonzero_affine_wedge_rank 4 f d r hr'
  rw [hsum t] at hr
  exact (show Witness 4 a b m r (U t) from ⟨T,C,g,hT,hC,hr⟩).transport_related place (orbit t ht)

end
end BDD.GeneralDegree.DegreeFive
