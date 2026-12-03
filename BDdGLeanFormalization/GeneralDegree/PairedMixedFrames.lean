module

public import BDdGLeanFormalization.PureConeHyperplane
public import BDdGLeanFormalization.GeneralDegree.OrdinaryMixedRank

/-! # The common parameters of the paired mixed terminal -/

open Module Set Set.powersetCard exteriorPower exteriorPower.Hyperplane PolynomialRank MvPolynomial
open PureCone PureCone.HyperplaneStep

namespace BDD.GeneralDegree.PairedMixed

@[expose] public section

abbrev Index (t b c m : ℕ) := Fin t ⊕ HyperplaneStep.Index b c m

abbrev size {t b c m : ℕ} (a : ℕ) : Index t b c m → ℕ
  | .inl _ => a+2
  | .inr i => HyperplaneStep.size a i

abbrev Frames (H : Type*) (a t b c m : ℕ) := (i : Index t b c m) → Fin (size a i) → H

variable {K H ι : Type*} [Field K] [AddCommGroup H] [Module K H]
  {a t b c m : ℕ}

def tangentSlope (f : Frames H a t b c m) (i : Fin t) :=
  Submodule.span K (range (f (.inl i)))

noncomputable def left (f : Frames H a t b c m) :=
  (⨆ i, wedgePiece (tangentSlope (K := K) f i) (a+2)) ⊔
    HyperplaneStep.left (K := K) (fun i => f (.inr i))

noncomputable def right (f : Frames H a t b c m) :=
  (⨆ i, wedgePiece (tangentSlope (K := K) f i) (a+1)) ⊔
    HyperplaneStep.right (K := K) (fun i => f (.inr i))

abbrev leftDegree (a : ℕ) {t b c m : ℕ} : Index t b c m → ℕ
  | .inl _ => a+2
  | .inr j => HyperplaneStep.leftDegree a j

noncomputable def leftGenerator [Fintype ι] (B : Basis ι K H)
    (j : Index t b c m) (i : ι) : (⋀[K]^(leftDegree a j) H) →ₗ[K] ⋀[K]^(a+3) H :=
  match j with
  | .inl _ => wedgeRight (a+2) (B i)
  | .inr j => HyperplaneStep.leftGenerator B j i

abbrev rightDegree (a : ℕ) {t b c m : ℕ} : (Index t b c m × Bool) → ℕ
  | (.inl _,_) => a+1
  | (.inr j,z) => HyperplaneStep.rightDegree a (j,z)

/-- The right tangent on a full (a+2)-frame uses all (a+1)-subsets of
its rows. A distinct generator index keeps all rows available. -/
abbrev rightLength (a : ℕ) {t b c m : ℕ} : (Index t b c m × Bool) → ℕ
  | (.inl _,_) => a+2
  | (.inr j,z) => HyperplaneStep.rightDegree a (j,z)

def rightSelect (a : ℕ) {t b c m : ℕ} :
    (j : Index t b c m × Bool) → Fin (rightLength a j) → Fin (size a j.1)
  | (.inl _,_),i => i
  | (.inr j,z),i => HyperplaneStep.rightRow a (j,z) i

noncomputable def rightGenerator [Fintype ι] (B : Basis ι K H)
    (j : Index t b c m × Bool) (i : ι) : (⋀[K]^(rightDegree a j) H) →ₗ[K] ⋀[K]^(a+2) H :=
  match j with
  | (.inl _,_) => wedgeRight (a+1) (B i)
  | (.inr j,z) => HyperplaneStep.rightGenerator B (j,z) i

variable [Fintype ι] [LinearOrder ι] [Nonempty ι]

theorem left_matrix_space (B : Basis ι K H)
    (x : (Σ i : Index t b c m, Fin (size a i) × ι) → K) :
    let E := (B.exteriorPower (a+3)).equivFun
    colSpace (commonFrameMatrix (d := size a) (p := leftDegree a)
      B (fun i j => E.toLinearMap.comp (leftGenerator B i j))) x =
      (left (K := K) (fun i => frameAt B (fun j => x ⟨i,j⟩))).map E.toLinearMap := by
  dsimp only
  rw [colSpace_commonFrameMatrix, left, Submodule.map_sup, iSup_sum]
  congr 1
  · rw [Submodule.map_iSup]
    apply iSup_congr
    intro i
    let U := Submodule.span K (range (frameAt B (fun j => x ⟨Sum.inl i,j⟩)))
    let E := (B.exteriorPower (a+3)).equivFun
    change (⨆ j, (powerPiece U (a+2)).map (E.toLinearMap.comp (wedgeRight (a+2) (B j)))) =
      (wedgePiece U (a+2)).map E.toLinearMap
    rw [wedgePiece_eq_iSup_wedgeRight B,Submodule.map_iSup]
    exact iSup_congr fun j => Submodule.map_comp _ _ _
  · have he := HyperplaneStep.left_matrix_space B
      (fun (j : Σ i : HyperplaneStep.Index b c m, Fin (HyperplaneStep.size a i) × ι) => x ⟨.inr j.1,j.2⟩)
    dsimp only at he
    rw [colSpace_commonFrameMatrix] at he
    exact he

theorem right_matrix_space (B : Basis ι K H)
    (x : (Σ i : Index t b c m, Fin (size a i) × ι) → K) :
    let E := (B.exteriorPower (a+2)).equivFun
    colSpace (subframeMatrix (d := size a) (p := rightDegree a)
      B (fun i j => E.toLinearMap.comp (rightGenerator B i j)) Prod.fst (rightSelect a)) x =
      (right (K := K) (fun i => frameAt B (fun j => x ⟨i,j⟩))).map E.toLinearMap := by
  dsimp only
  rw [colSpace_subframeMatrix,iSup_prod,iSup_sum,right,Submodule.map_sup]
  congr 1
  · rw [Submodule.map_iSup]
    apply iSup_congr
    intro i
    let U := Submodule.span K (range (frameAt B (fun j => x ⟨Sum.inl i,j⟩)))
    let E := (B.exteriorPower (a+2)).equivFun
    change (⨆ _ : Bool, ⨆ j, (powerPiece U (a+1)).map (E.toLinearMap.comp (wedgeRight (a+1) (B j)))) =
      (wedgePiece U (a+1)).map E.toLinearMap
    rw [iSup_const,wedgePiece_eq_iSup_wedgeRight B,Submodule.map_iSup]
    exact iSup_congr fun j => Submodule.map_comp _ _ _
  · have he := HyperplaneStep.right_matrix_space B
      (fun (j : Σ i : HyperplaneStep.Index b c m, Fin (HyperplaneStep.size a i) × ι) => x ⟨.inr j.1,j.2⟩)
    dsimp only at he
    rw [colSpace_subframeMatrix,iSup_prod] at he
    exact he

variable [FiniteDimensional K H]

omit [Fintype ι] [LinearOrder ι] [Nonempty ι] in
theorem parent_rank (f : Frames H a t b c m) (hf : ∀ i, LinearIndependent K (f i)) {l r : ℕ}
    (hL : l ≤ finrank K (left (K := K) f)) (hR : r ≤ finrank K (right (K := K) f)) :
    OrdinaryMixedRank K (H×K) (a+3) t (b+c+2*m) (l+r) := by
  let g : FrameTuple H a b c m := fun i => f (.inr i)
  let W := tangentSlope (K := K) f
  let T (i : Fin t) := outside (W i) 0
  let C := parentPlane (K := K) g
  obtain ⟨hc,hl,hr,hcspan⟩ := parent_geometry (K := K) g (fun i => hf (.inr i))
  have ht (i : Fin t) : finrank K (T i) = a+3 := by
    have h := (finrank_span_eq_card (hf (.inl i))).trans (Fintype.card_fin _)
    exact (finrank_outside _ _).trans (congrArg (· + 1) h)
  let A := ⨆ i, wedgePiece (W i) (a+2)
  let B := ⨆ i, wedgePiece (W i) (a+1)
  let S := ⨆ i, splitBlock (K := K) g i
  let D := A.prod B ⊔ S
  have hT : (⨆ i, wedgePiece (T i) (a+2)) = (A.prod B).map (join (a+2)) := by
    rw [show A.prod B = (⨆ i, (wedgePiece (W i) (a+2)).prod (wedgePiece (W i) (a+1))) by
      exact (iSup_prod_eq _ _).symm, Submodule.map_iSup]
    exact iSup_congr fun i => ordinary_outside_template _ _
  have hD : ((⨆ i, wedgePiece (T i) (a+2)) ⊔ ⨆ j, wedgePiece (C j) (a+2)) =
      D.map (join (a+2)) := by
    rw [hT,hcspan, ← Submodule.map_sup]
  have hL' : left (K := K) f ≤ leftTrace D := by
    refine sup_le ?_ (hl.trans (Submodule.comap_mono le_sup_right))
    apply (show A ≤ leftTrace (A.prod B) by
      rw [leftTrace, Submodule.prod_comap_inl]).trans
    exact Submodule.comap_mono le_sup_left
  have hR' : right (K := K) f ≤ rightTrace D := by
    change B ⊔ HyperplaneStep.right (K := K) g ≤ rightTrace D
    rw [hr]
    change B ⊔ S.map (LinearMap.snd K _ _) ≤ (A.prod B ⊔ S).map (LinearMap.snd K _ _)
    rw [Submodule.map_sup, Submodule.prod_map_snd]
  refine ordinaryMixedRank_of_families (k := a+2) T C (Fintype.card_fin _) ?_ ht hc ?_
  · simp [Fintype.card_sum,Fintype.card_prod,Nat.mul_comm]
    omega
  · rw [hD, ← (Submodule.equivMapOfInjective _ (join_injective _) _).finrank_eq, finrank_trace]
    exact Nat.add_le_add (hL.trans (Submodule.finrank_mono hL')) (hR.trans (Submodule.finrank_mono hR'))

variable [Infinite K]

omit [FiniteDimensional K H] in
theorem shared_frames (B : Basis ι K H) (ha : a+3 ≤ Fintype.card ι)
    {l r : ℕ} (hL : ∃ f : Frames H a t b c m, l ≤ finrank K (left (K := K) f))
    (hR : ∃ f : Frames H a t b c m, r ≤ finrank K (right (K := K) f)) :
    ∃ f : Frames H a t b c m, (∀ i, LinearIndependent K (f i)) ∧
      l ≤ finrank K (left (K := K) f) ∧ r ≤ finrank K (right (K := K) f) := by
  let E := (B.exteriorPower (a+3)).equivFun
  let E' := (B.exteriorPower (a+2)).equivFun
  let A := commonFrameMatrix (I := Index t b c m) (d := size a) (p := leftDegree a)
    B (fun i j => E.toLinearMap.comp (leftGenerator B i j))
  let C := subframeMatrix (I := Index t b c m) (d := size a) (p := rightDegree a)
    B (fun i j => E'.toLinearMap.comp (rightGenerator B i j)) Prod.fst (rightSelect a)
  let f (x : (Σ i : Index t b c m, Fin (size a i) × ι) → K) : Frames H a t b c m :=
    fun i => frameAt B (fun j => x ⟨i,j⟩)
  have hA (x : (Σ i : Index t b c m, Fin (size a i) × ι) → K) :
      ((A.map (eval x)).rank) = finrank K (left (K := K) (f x)) := by
    rw [← finrank_colSpace,left_matrix_space,E.finrank_map_eq]
  have hC (x : (Σ i : Index t b c m, Fin (size a i) × ι) → K) :
      ((C.map (eval x)).rank) = finrank K (right (K := K) (f x)) := by
    rw [← finrank_colSpace,right_matrix_space,E'.finrank_map_eq]
  obtain ⟨u,hu⟩ := hL
  obtain ⟨v,hv⟩ := hR
  obtain ⟨x,hx⟩ := commonFrameAt_surjective B u
  obtain ⟨y,hy⟩ := commonFrameAt_surjective B v
  change f x = u at hx
  change f y = v at hy
  have hl : l ≤ (A.map (eval x)).rank := by rwa [hA,hx]
  have hr : r ≤ (C.map (eval y)).rank := by rwa [hC,hy]
  have hg : ∀ i : Index t b c m, size a i ≤ Fintype.card ι := by
    rintro (i|i|i|i) <;> simp only [size,HyperplaneStep.size] <;> omega
  obtain ⟨z,hz,hzL,hzR⟩ := ((generic_commonFullFrames B hg).and
    ((generic_rank_ge A hl).and (generic_rank_ge C hr))).exists
  rw [hA] at hzL
  rw [hC] at hzR
  exact ⟨f z,hz,hzL,hzR⟩

end
end BDD.GeneralDegree.PairedMixed
