module

public import BDdGLeanFormalization.GeneralDegree.OrdinaryMixedRank
public import BDdGLeanFormalization.GeneralDegree.RightFamilies
public import BDdGLeanFormalization.GeneralDegree.Duality

/-! # Soundness of checked ordinary internal steps -/

open Module Set exteriorPower PolynomialRank.Families

namespace BDD.GeneralDegree

@[expose] public section

variable {K H ι : Type*} [Field K] [AddCommGroup H] [Module K H] [FiniteDimensional K H]
  [Infinite K] [Fintype ι] [LinearOrder ι] [Nonempty ι]

theorem InternalStep.ordinary_right_witness (B : Basis ι K H)
    {s : MixedState} {step : InternalStep} {k : ℕ}
    (hdeg : s.degree = k+2) (hh : 2 ≤ s.height)
    (hd : finrank K H = s.degree+s.height-1)
    (checked : (step.ordinaryRight s).rect = true) :
    ∃ f : ∀ i : OrdinaryIndices s step, Fin ((ordinaryTag s step i).length k) → H,
      min (step.ordinaryRight s).ambient (step.ordinaryRight s).nominal ≤
        finrank K ↥(⨆ i, (ordinaryTag s step i).right k
          (ordinaryFrameSpan (K := K) k (ordinaryTag s step) f i)) := by
  let a := step.insideTangents
  let b := s.tangents-a
  let c := s.cones-step.insideCones
  let p : List (RightKind × ℕ) := [(.tangent,b),(.cofactor,a),(.cone,c)]
  have hav : k+2 ≤ finrank K H := by omega
  have ht : (RightKind.tangent.dimension k (finrank K H)) = tangentSize (s.degree-1) s.height := by
    simp only [RightKind.dimension, tangentSize]
    rw [show finrank K H-(k+1) = s.height by omega, show s.degree-1 = k+1 by omega]
  have hc : RightKind.cone.dimension k (finrank K H) = s.height+1 := by
    change finrank K H-k = s.height+1
    omega
  have hn : (finrank K H).choose (k+1) = replayCapacity (s.degree-1) s.height := by
    rw [replayCapacity_eq,capacity,show s.degree-1 = k+1 by omega, hd, hdeg]
    congr 1
    omega
  have he : RightSystem.mk ((finrank K H).choose (k+1))
      (p.map fun (p,c) => (c,p.dimension k (finrank K H))) step.insideCones
        (s.offset-step.leftOffset) = step.ordinaryRight s := by
    have hf : RightKind.cofactor.dimension k (finrank K H) = s.degree := hdeg.symm
    simp only [InternalStep.ordinaryRight,p,List.map_cons,List.map_nil,hn,ht,hc,hf,a,b,c]
  obtain ⟨v,U,_,hU,hr⟩ := RightKind.exists_right_frames_of_rect B k hav p
    step.insideCones (s.offset-step.leftOffset) (he ▸ checked)
  have hm : min (step.ordinaryRight s).ambient (step.ordinaryRight s).nominal ≤
      finrank K ↥((⨆ i : Slot (rightMultiplicity p), i.1.piece k (v i)) ⊔
        ⨆ i, powerPiece (U i) (k+1)) := by
    rw [← he]
    exact hr
  have hmul (t : RightKind) : rightMultiplicity p t =
      match t with | .tangent => b | .cofactor => a | .cone => c | .paired => 0 := by
    cases t <;> simp [p,rightMultiplicity,Pi.add_apply]
  let iT (i : Fin b) : Slot (rightMultiplicity p) := ⟨.tangent,Fin.cast (hmul .tangent).symm i⟩
  let iF (i : Fin a) : Slot (rightMultiplicity p) := ⟨.cofactor,Fin.cast (hmul .cofactor).symm i⟩
  let iC (i : Fin c) : Slot (rightMultiplicity p) := ⟨.cone,Fin.cast (hmul .cone).symm i⟩
  choose u hu using fun i => PureCone.HyperplaneStep.frame_of_plane (hU i)
  let f : ∀ i : OrdinaryIndices s step, Fin ((ordinaryTag s step i).length k) → H
    | .inl i => v (iF i)
    | .inr (.inl i) => v (iT i) ∘ RightKind.tangent.rows k false
    | .inr (.inr (.inl i)) => u i
    | .inr (.inr (.inr i)) => v (iC i) ∘ RightKind.cone.rows k false
  let P (i : OrdinaryIndices s step) := (ordinaryTag s step i).right k
    (ordinaryFrameSpan (K := K) k (ordinaryTag s step) f i)
  refine ⟨f,hm.trans (Submodule.finrank_mono ?_)⟩
  change _ ≤ ⨆ i, P i
  apply sup_le
  · apply iSup_le
    rintro ⟨t,j⟩
    cases t with
    | tangent =>
      have h : iT (Fin.cast (hmul .tangent) j) = ⟨.tangent,j⟩ := by simp [iT]
      have hr := le_iSup P (.inr (.inl (Fin.cast (hmul .tangent) j)))
      change RightKind.tangent.piece k (v (iT (Fin.cast (hmul .tangent) j))) ≤ _ at hr
      rwa [h] at hr
    | cofactor =>
      have h : iF (Fin.cast (hmul .cofactor) j) = ⟨.cofactor,j⟩ := by simp [iF]
      have hr := le_iSup P (.inl (Fin.cast (hmul .cofactor) j))
      change RightKind.cofactor.piece k (v (iF (Fin.cast (hmul .cofactor) j))) ≤ _ at hr
      rwa [h] at hr
    | cone =>
      have h : iC (Fin.cast (hmul .cone) j) = ⟨.cone,j⟩ := by simp [iC]
      have hr := le_iSup P (.inr (.inr (.inr (Fin.cast (hmul .cone) j))))
      change RightKind.cone.piece k (v (iC (Fin.cast (hmul .cone) j))) ≤ _ at hr
      rwa [h] at hr
    | paired => exact (Fin.cast (hmul .paired) j).elim0
  · apply iSup_le
    intro i
    have hr := le_iSup P (.inr (.inr (.inl i)))
    change powerPiece (Submodule.span K (range (u i))) (k+1) ≤ _ at hr
    rwa [hu] at hr

omit [AddCommGroup H] [Module K H] [FiniteDimensional K H] [Fintype ι] [LinearOrder ι] [Nonempty ι] in
/-- An arithmetic-checked block-free internal split is sound with either sign of offset. -/
theorem InternalStep.sound_ordinary {s child : MixedState} {step : InternalStep} {right : RightSystem}
    (hb : s.blocks = []) (checked : step.check s = some (child,right))
    (witness : OrdinaryAchieves K child) : OrdinaryAchieves K s := by
  obtain ⟨hq,hh,rfl,rfl⟩ := InternalStep.check_ordinary_shapes hb checked
  obtain ⟨ha,hc,_,_,_,_,hrect,_⟩ := InternalStep.check_ordinary_budget hb checked
  let k := s.degree-2
  have hk : s.degree = k+2 := by dsimp [k]; omega
  let n := s.degree+s.height-1
  let H := ExteriorSquare.Coord K n
  let : Nonempty (Fin n) := ⟨⟨0,by dsimp [n]; omega⟩⟩
  let B := Pi.basisFun K (Fin n)
  have hn : s.degree + (s.height-1) = n := by dsimp [n]; omega
  have hw := witness.2
  unfold InternalStep.ordinaryChild at hw
  dsimp only at hw
  rw [hn,hk] at hw
  have hw' : OrdinaryMixedRank K H (k+2) step.insideTangents
      (s.tangents-step.insideTangents+step.insideCones)
      (min (capacity s.degree (s.height-1))
        (HyperplaneBudgets.leftBudget s.degree s.height s.tangents step.insideTangents step.insideCones)) := by
    rw [hk]
    have he : s.height-1+1 = s.height := by omega
    simpa only [HyperplaneBudgets.leftBudget,tangentSize,he] using hw
  obtain ⟨f,hf,hr⟩ := InternalStep.ordinary_rank_of_check B hk (Fintype.card_fin n) hb checked
    (ordinaryLeftWitness hw') (InternalStep.ordinary_right_witness B hk (by omega)
      (ExteriorSquare.finrank_coord _ _) hrect)
  have hp := ordinaryMixedRank_of_parent_frames ha hc f hf hr
  have final := hp.map (hyperplaneCoordEquiv K s.degree s.height (by omega))
  exact ⟨hb,hk.symm ▸ final⟩

end
end BDD.GeneralDegree
