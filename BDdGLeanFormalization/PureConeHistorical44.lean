module

public import BDdGLeanFormalization.Rank.Historical.Cone44
public import BDdGLeanFormalization.PureConeInterpolation
import Mathlib.Tactic

/-! # Geometric interpretation of the stored degree-four, height-four auxiliary -/

open Module Set exteriorPower BDD.GeneralDegree

namespace PureCone.Cone44

@[expose] public section

variable {K : Type*} [Field K]

private abbrev Ambient (K : Type*) := Fin 7 → K

private def vectors (i : Fin 3) (j : Fin 3) : Ambient K :=
  fun t => if (masks i j).testBit t.val then 1 else 0

private def padded (i : Fin 6) : Frame K (Fin 7) 2 :=
  fun j t => (frame i j t : K)

private theorem chart (i j t : Fin 3) :
    (masks i j).testBit (Fin.castLE (by decide : 3 ≤ 7) t).val = decide (t = j) := by
  revert i j t
  decide +kernel

private theorem independent_vectors (i : Fin 3) :
    LinearIndependent K (vectors (K := K) i) := by
  let p : Ambient K →ₗ[K] (Fin 3 → K) :=
    LinearMap.pi fun t => LinearMap.proj (Fin.castLE (by decide) t)
  have h : p ∘ vectors i = Pi.basisFun K (Fin 3) := by
    funext j t
    change (if (masks i j).testBit (Fin.castLE (by decide : 3 ≤ 7) t).val then (1 : K) else 0) = _
    rw [chart, Pi.basisFun_apply]
    by_cases ht : t = j
    · subst t
      simp
    · simp [ht]
  exact LinearIndependent.of_comp p (h.symm ▸ (Pi.basisFun K (Fin 3)).linearIndependent)

private def planeRows (second : Bool) : Fin 2 → Fin 3 := ![0, if second then 2 else 1]

private theorem planeRows_inj (second : Bool) : Function.Injective (planeRows second) := by
  cases second <;> decide +kernel

private noncomputable def plane (i : Fin 3) (second : Bool) : Submodule K (Ambient K) :=
  Submodule.span K (Set.range (vectors i ∘ planeRows second))

private theorem plane_dim (i : Fin 3) (second : Bool) :
    finrank K (plane (K := K) i second) = 2 := by
  exact (finrank_span_eq_card ((independent_vectors (K := K) i).comp _
    (planeRows_inj second))).trans (Fintype.card_fin _)

private theorem same_span (i : Fin 3) :
    plane (K := K) i false ⊔ plane i true = Submodule.span K (Set.range (vectors i)) := by
  rw [plane, plane, ← Submodule.span_union]
  congr 1
  ext v
  constructor
  · rintro (⟨a,rfl⟩ | ⟨a,rfl⟩) <;> exact Set.mem_range_self _
  · rintro ⟨j,rfl⟩
    fin_cases j
    · exact Or.inl ⟨0,rfl⟩
    · exact Or.inl ⟨1,rfl⟩
    · exact Or.inr ⟨1,rfl⟩

private theorem intersection_dim (i : Fin 3) :
    finrank K ↥(plane (K := K) i false ⊓ plane i true) = 1 := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (plane (K := K) i false) (plane i true)
  rw [same_span, finrank_span_eq_card (independent_vectors i), Fintype.card_fin, plane_dim, plane_dim] at h
  omega

private theorem padded_zero (i : Fin 6) : padded (K := K) i 2 = 0 := by
  ext x
  simp [padded, frame, binaryFrame, paddedMasks]

private theorem padded_first (i : Fin 6) :
    padded (K := K) i 0 = vectors ⟨i.val/2, by omega⟩ 0 := by
  ext x
  simp [padded, frame, binaryFrame, paddedMasks, vectors]

private theorem padded_second (i : Fin 6) :
    padded (K := K) i 1 = vectors ⟨i.val/2, by omega⟩ (if i.val % 2 = 0 then 1 else 2) := by
  ext x
  simp [padded, frame, binaryFrame, paddedMasks, vectors]

private theorem span_padded (i : Fin 6) :
    Submodule.span K (Set.range (padded (K := K) i)) =
      plane ⟨i.val/2, by omega⟩ (decide (i.val % 2 ≠ 0)) := by
  rw [plane]
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro _ ⟨j,rfl⟩
    fin_cases j
    · change padded i 0 ∈ _
      rw [padded_first]
      exact Submodule.subset_span ⟨0,rfl⟩
    · change padded i 1 ∈ _
      rw [padded_second]
      apply Submodule.subset_span
      refine ⟨1, ?_⟩
      by_cases h : i.val % 2 = 0 <;> simp [planeRows,h]
    · change padded i 2 ∈ _
      rw [padded_zero]
      exact Submodule.zero_mem _
  · rintro _ ⟨j,rfl⟩
    apply Submodule.subset_span
    fin_cases j
    · exact ⟨0, padded_first i⟩
    · refine ⟨1, ?_⟩
      rw [padded_second]
      by_cases h : i.val % 2 = 0 <;> simp [planeRows,h]

private theorem pair_rank_le (i : Fin 3) :
    finrank K ↥(wedgePiece (plane (K := K) i false) 2 ⊔ wedgePiece (plane i true) 2) ≤ 9 := by
  obtain ⟨u,hu⟩ := exists_linearIndependent_snoc_of_lt_finrank (independent_vectors (K := K) i)
    (by simp [Ambient] : 3 < finrank K (Ambient K))
  let f : Fin 4 → Ambient K := Fin.snoc (vectors (K := K) i) u
  let s : Finset (Fin 4) := {0,1}
  let t : Finset (Fin 4) := {0,2}
  have hs : s.card = 2 := by decide
  have ht : t.card = 2 := by decide
  have hst : (s ∪ t).card = 3 := by decide
  have hnot : (3 : Fin 4) ∉ s ∪ t := by decide
  have hrows (z : Bool) : Set.range (fun j : Fin 2 => (planeRows z j).castSucc) =
      (if z then (t : Set (Fin 4)) else s) := by
    cases z
    · ext w
      change (∃ j : Fin 2, (planeRows false j).castSucc = w) ↔ w ∈ s
      revert w
      decide +kernel
    · ext w
      change (∃ j : Fin 2, (planeRows true j).castSucc = w) ↔ w ∈ t
      revert w
      decide +kernel
  have hspan (z : Bool) : Submodule.span K (f '' (if z then (t : Set (Fin 4)) else s)) =
      plane i z := by
    rw [← hrows, ← Set.range_comp, plane]
    congr 2
    funext j
    change f (planeRows z j).castSucc = vectors i (planeRows z j)
    simp [f]
  have hS : Submodule.span K (f '' (s : Set (Fin 4))) = plane i false := hspan false
  have hT : Submodule.span K (f '' (t : Set (Fin 4))) = plane i true := hspan true
  obtain ⟨_,hr,_,hd⟩ := paired_cone_of_frame f hu s t hs ht hst hnot
  rw [hS, hT] at hr hd
  rw [← hr]
  have hdim : finrank K (Ambient K) = 7 := by simp [Ambient]
  rw [hdim] at hd
  omega

set_option maxHeartbeats 700000 in
/-- The archived three correlated pairs have exactly the required projected rank. -/
theorem auxiliary44 (K : Type*) [Field K] [CharZero K] : AuxiliaryIndependent K 4 4 := by
  have htarget : projectedBudget 4 4 = 27 := by decide
  unfold AuxiliaryIndependent
  dsimp only
  rw [show outsideCount 4 4 = 0 by decide, show pairCount 4 4 = 3 by decide, htarget]
  refine ⟨Fin.elim0, fun i => plane i false, fun i => plane i true,
    (fun i => Fin.elim0 i), fun i => ⟨plane_dim i false, plane_dim i true, intersection_dim i⟩, ?_⟩
  rw [iSup_of_empty, bot_sup_eq]
  have hc (Z : Submodule K (Ambient K)) : cone 3 Z = wedgePiece Z 2 :=
    degreeFiltration_succ Z 2
  have he : (⨆ i : Fin 3, cone 3 (plane (K := K) i false) ⊔ cone 3 (plane i true)) =
      ⨆ i : Fin 3, wedgePiece (plane (K := K) i false) 2 ⊔ wedgePiece (plane i true) 2 :=
    iSup_congr fun i => congrArg₂ (· ⊔ ·) (hc _) (hc _)
  change finrank K ↥(⨆ i : Fin 3, cone 3 (plane (K := K) i false) ⊔ cone 3 (plane i true)) = 27
  rw [he]
  let Z : Fin 3 → Submodule K (⋀[K]^3 (Ambient K)) :=
    fun i => wedgePiece (plane (K := K) i false) 2 ⊔ wedgePiece (plane i true) 2
  change finrank K ↥(⨆ i, Z i) = 27
  apply le_antisymm
  · exact finrank_iSup_fin_le (K := K) (d := 9) Z (fun i => pair_rank_le (K := K) i)
  · have hr := frame_rank K
    change 27 ≤ (frameMatrix (padded (K := K))).rank at hr
    rw [rank_frameMatrix] at hr
    apply hr.trans
    apply Submodule.finrank_mono
    unfold tangentSpan
    refine iSup_le fun i => ?_
    rw [span_padded]
    let j : Fin 3 := ⟨i.val/2, by omega⟩
    have hi : wedgePiece (plane (K := K) j (decide (i.val % 2 ≠ 0))) 2 ≤ Z j := by
      by_cases he : i.val % 2 = 0
      · rw [show decide (i.val % 2 ≠ 0) = false by simp [he]]
        exact le_sup_left
      · rw [show decide (i.val % 2 ≠ 0) = true by simp [he]]
        exact le_sup_right
    exact hi.trans (le_iSup Z j)

end

end PureCone.Cone44
