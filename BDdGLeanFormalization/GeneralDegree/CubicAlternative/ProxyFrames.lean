module

public import BDdGLeanFormalization.GeneralDegree.OrdinarySplit
import Mathlib.Tactic

open Module PolynomialRank exteriorPower exteriorPower.Hyperplane Set

namespace BDD.GeneralDegree.CubicAlternative

@[expose] public section

variable {K H I ι : Type*} [Field K] [Infinite K] [AddCommGroup H] [Module K H] [Fintype ι]

/-- Any injective selection of rows has an independent full frame on a
nonempty polynomial open of the original shared frame variables. -/
theorem generic_selected_full_frame (b : Basis ι K H) {d : I → ℕ} {r : ℕ}
    (e : Fin r ↪ Σ i, Fin (d i)) (hr : r ≤ Fintype.card ι) :
    Generic (fun x : (Σ i, Fin (d i) × ι) → K =>
      LinearIndependent K (fun j : Fin r => frameAt b (fun t => x ⟨(e j).1,t⟩) (e j).2)) := by
  let f (t : Fin r × ι) : Σ i, Fin (d i) × ι := ⟨(e t.1).1,((e t.1).2,t.2)⟩
  have hf : Function.Injective f := by
    intro x y h
    have h₁ := congrArg (fun t : Σ i, Fin (d i) × ι => (⟨t.1,t.2.1⟩ : Σ i, Fin (d i))) h
    have h₂ := congrArg (fun t : Σ i, Fin (d i) × ι => t.2.2) h
    exact Prod.ext (e.injective h₁) h₂
  exact ((generic_independent_projection b b (LinearMap.id : H →ₗ[K] H) Function.surjective_id hr).mono
    (fun _ hx => hx)).rename f hf

/-- Several marked groups can impose frame independence simultaneously
with the cubic lower-rank open on the same variables. -/
theorem generic_selected_full_frames (b : Basis ι K H) {d : I → ℕ} {J : Type*} [Fintype J]
    (r : J → ℕ) (e : ∀ j : J, Fin (r j) ↪ Σ i, Fin (d i))
    (hr : ∀ j, r j ≤ Fintype.card ι) {P : ((Σ i, Fin (d i) × ι) → K) → Prop} (hP : Generic P) :
    Generic (fun x => P x ∧ ∀ j : J, LinearIndependent K
      (fun k : Fin (r j) => frameAt b (fun t => x ⟨(e j k).1,t⟩) (e j k).2)) :=
  hP.and (Generic.forall_fintype _ fun j => generic_selected_full_frame b (e j) (hr j))

/-- Simultaneous genuine cubic rank and full concatenated frames for
selected groups of ordinary cone or tangent bases. -/
theorem cubic_wedge_rank_with_group_frames [FiniteDimensional K H]
    [LinearOrder ι] [Fintype I] {J : Type*} [Fintype J]
    {d : I → ℕ} (b : Basis ι K H) (hd : ∀ i, d i ≤ Fintype.card ι) {target : ℕ}
    (h : ∃ v : (i : I) → Fin (d i) → H,
      target ≤ finrank K ↥(⨆ i, wedgePiece (Submodule.span K (range (v i))) 2))
    (r : J → ℕ) (e : ∀ j : J, Fin (r j) ↪ Σ i, Fin (d i))
    (hr : ∀ j, r j ≤ Fintype.card ι) :
    ∃ v : (i : I) → Fin (d i) → H,
      (∀ i, LinearIndependent K (v i)) ∧
      (∀ j, LinearIndependent K (fun k : Fin (r j) => v (e j k).1 (e j k).2)) ∧
      target ≤ finrank K ↥(⨆ i, wedgePiece (Submodule.span K (range (v i))) 2) := by
  let C := (b.exteriorPower 3).equivFun
  let D (_ : I) (j : ι) := C.toLinearMap.comp (wedgeRight 2 (b j))
  have hspan (v : (i : I) → Fin (d i) → H) :
      (⨆ i, ⨆ j, (powerPiece (Submodule.span K (range (v i))) 2).map (D i j)) =
        (⨆ i, wedgePiece (Submodule.span K (range (v i))) 2).map C.toLinearMap := by
    rw [Submodule.map_iSup]
    exact iSup_congr fun i => by
      rw [wedgePiece_eq_iSup_wedgeRight b,Submodule.map_iSup]
      exact iSup_congr fun j => (Submodule.map_comp _ _ _)
  have hgen := generic_frame_sum_rank (p := fun _ => 2) (c := fun _ => ι) b D
    (r := target) (by
      obtain ⟨v,hv⟩ := h
      exact ⟨v,by rw [hspan,C.finrank_map_eq]; exact hv⟩)
  have hgood : Generic (fun x : (Σ i, Fin (d i) × ι) → K =>
      target ≤ finrank K ↥(⨆ i, wedgePiece
        (Submodule.span K (range (frameAt b (s := d i) (fun t => x ⟨i,t⟩)))) 2)) :=
    hgen.mono fun x hx => by rwa [hspan,C.finrank_map_eq] at hx
  obtain ⟨x,hv,hx,he⟩ :=
    ((generic_commonFullFrames b hd).and (generic_selected_full_frames b r e hr hgood)).exists
  exact ⟨fun i => frameAt b (fun t => x ⟨i,t⟩),hv,he,hx⟩

omit [Infinite K] [Fintype ι] in
/-- The span of the concatenated rows is exactly the sum of the individual row spans. -/
theorem span_group_frame {d : I → ℕ} (v : (i : I) → Fin (d i) → H) :
    Submodule.span K (range (fun p : Σ i, Fin (d i) => v p.1 p.2)) =
      ⨆ i, Submodule.span K (range (v i)) := by
  rw [Submodule.iSup_span]
  congr 1
  ext x
  constructor
  · rintro ⟨⟨i,j⟩,rfl⟩
    exact Set.mem_iUnion.mpr ⟨i,⟨j,rfl⟩⟩
  · intro h
    obtain ⟨i,⟨j,rfl⟩⟩ := Set.mem_iUnion.mp h
    exact ⟨⟨i,j⟩,rfl⟩

omit [Infinite K] [Fintype ι] in
/-- A full tuple in a seed space can be placed into a larger tuple by one
linear embedding, carrying every constituent plane in the prescribed order. -/
theorem embed_full_group_frames {V : Type*} [AddCommGroup V] [Module K V]
    {d : I → ℕ}
    (src : (i : I) → Fin (d i) → V) (dst : (i : I) → Fin (d i) → H)
    (hsrc : LinearIndependent K (fun p : Σ i, Fin (d i) => src p.1 p.2))
    (htop : (⨆ i, Submodule.span K (range (src i))) = ⊤)
    (hdst : LinearIndependent K (fun p : Σ i, Fin (d i) => dst p.1 p.2)) :
    ∃ f : V →ₗ[K] H, Function.Injective f ∧
      ∀ i, (Submodule.span K (range (src i))).map f = Submodule.span K (range (dst i)) := by
  classical
  let b : Basis (Σ i, Fin (d i)) K V := Basis.mk hsrc (by rw [span_group_frame,htop])
  let f := (Finsupp.linearCombination K (fun p : Σ i, Fin (d i) => dst p.1 p.2)).comp b.repr.toLinearMap
  have hfd (i : I) (j : Fin (d i)) : f (src i j) = dst i j := by
    have hb : b ⟨i,j⟩ = src i j := by simp [b]
    change Finsupp.linearCombination K _ (b.repr (src i j)) = dst i j
    rw [← hb,Basis.repr_self,Finsupp.linearCombination_single,one_smul]
  have hf : Function.Injective f :=
    (linearIndependent_iff_injective_finsuppLinearCombination.mp hdst).comp b.repr.injective
  refine ⟨f,hf,fun i => ?_⟩
  have he : f ∘ src i = dst i := funext (hfd i)
  rw [Submodule.map_span,← Set.range_comp,he]

end
end BDD.GeneralDegree.CubicAlternative
