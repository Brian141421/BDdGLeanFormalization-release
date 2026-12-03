module

public import BDdGLeanFormalization.GeneralDegree.OrdinarySoundness
public import BDdGLeanFormalization.GeneralDegree.Classification

/-! # Soundness of ordinary root splits, including the stored dual child -/

open Module Set exteriorPower

namespace BDD.GeneralDegree

@[expose] public section

private theorem right_from_dual {K H : Type*} [Field K] [AddCommGroup H] [Module K H]
    [FiniteDimensional K H] {k l a b R : ℕ}
    (hd : (k+1)+(l+1) = finrank K H)
    (dual : OrdinaryMixedRank K (Dual K H) (l+1) b a R) :
    ∃ U : Fin b → Submodule K H, ∃ W : Fin a → Submodule K H,
      (∀ j, finrank K (U j) = k+1) ∧ (∀ i, finrank K (W i) = k+2) ∧
      R ≤ finrank K ↥((⨆ i, powerPiece (W i) (k+1)) ⊔ ⨆ j, wedgePiece (U j) k) := by
  obtain ⟨T,C,hT,hC,hr⟩ := ordinaryMixedRank_succ_iff.mp dual
  let U (j : Fin b) := (T j).dualCoannihilator
  let W (i : Fin a) := (C i).dualCoannihilator
  have hU (j : Fin b) : finrank K (U j) = k+1 := by
    have h := Subspace.finrank_add_finrank_dualCoannihilator_eq (T j)
    rw [hT j, ← hd] at h
    change l+1+finrank K (U j) = _ at h
    omega
  have hW (i : Fin a) : finrank K (W i) = k+2 := by
    have h := Subspace.finrank_add_finrank_dualCoannihilator_eq (C i)
    rw [hC i, ← hd] at h
    change l+finrank K (W i) = _ at h
    omega
  have hvol : finrank K (⋀[K]^(finrank K H) H) = finrank K K := by
    rw [exteriorPower.finrank_eq, Nat.choose_self, Module.finrank_self]
  let E := complementDuality (LinearEquiv.ofFinrankEq _ _ hvol) hd
  let S := (⨆ i, powerPiece (W i) (k+1)) ⊔ ⨆ j, wedgePiece (U j) k
  have ht (j : Fin b) : (wedgePiece (U j) k).map E.toLinearMap = wedgePiece (T j) l := by
    unfold E
    rw [map_tangent_complementDuality _ _ _ (hU j)]
    rw [show (U j).dualAnnihilator = T j from Subspace.dualCoannihilator_dualAnnihilator_eq]
  have hc (i : Fin a) : (powerPiece (W i) (k+1)).map E.toLinearMap = wedgePiece (C i) l := by
    unfold E
    rw [map_cofactor_complementDuality _ _ _ (hW i)]
    rw [show (W i).dualAnnihilator = C i from Subspace.dualCoannihilator_dualAnnihilator_eq]
  have he : S.map E.toLinearMap = (⨆ j, wedgePiece (T j) l) ⊔ ⨆ i, wedgePiece (C i) l := by
    simp only [S, Submodule.map_sup, Submodule.map_iSup, ht, hc, sup_comm]
  refine ⟨U,W,hU,hW,?_⟩
  rw [← he, E.finrank_map_eq] at hr
  exact hr

theorem rank_le_generic_of_tangents {K : Type*} [Field K] {k n r R : ℕ}
    (h : OrdinaryMixedRank K (ExteriorSquare.Coord K n) (k+1) r 0 R) :
    R ≤ fullGenericRank K k n r := by
  obtain ⟨T,C,hT,_,hr⟩ := ordinaryMixedRank_succ_iff.mp h
  rw [show (⨆ i : Fin 0, wedgePiece (C i) k) = ⊥ from iSup_of_empty _, sup_bot_eq] at hr
  choose f hf using fun i => PureCone.HyperplaneStep.frame_of_plane (hT i)
  apply hr.trans
  have he : tangentSpan f = (⨆ i, wedgePiece (T i) k) := by
    unfold tangentSpan
    exact iSup_congr fun i => congrArg (fun U => wedgePiece (K := K) U k) (hf i)
  rw [← he, ← rank_frameMatrix]
  exact rank_le_fullGenericRank f

set_option maxHeartbeats 800000 in
/-- An ordinary root is sound once its two stored mixed children attain
their checked budgets. The right child is converted by complement duality. -/
theorem RootStep.sound_ordinary {K : Type*} [Field K] [Infinite K] {step : RootStep}
    {key : RootKey} {left right : MixedState}
    (hb : step.blocks = []) (checked : step.check key = some (left,right))
    (hl : OrdinaryAchieves K left) (hr : OrdinaryAchieves K right) :
    AchievesRoot K key := by
  obtain ⟨rfl,rfl,hab,hcompat,hvalidL,hvalidR⟩ := RootStep.check_ordinary_shapes hb checked
  let q := step.orientedDegree key
  let h := step.orientedHeight key
  let a := step.inside
  let b := step.outside
  let L := capacity q (h-1)
  let R := capacity (q-1) h
  let PL := a*tangentSize q (h-1)+b*h
  let PR := b*tangentSize (q-1) h+a*q
  have hv (s : MixedState) (hs : s.validBudget [] = true) :
      2 ≤ s.degree ∧ 2 ≤ s.height ∧
      ((s.tangents*tangentSize s.degree s.height+s.cones*(s.height+1) : ℕ) : ℤ) =
        (capacity s.degree s.height : ℤ)+s.offset := by
    simp only [MixedState.validBudget, List.map_nil, List.sum_nil, Nat.add_zero,
      Bool.and_eq_true, decide_eq_true_eq, replayCapacity_eq] at hs
    exact hs.2
  have hdimL : 2 ≤ q ∧ 2 ≤ h-1 ∧ (PL : ℤ) = (L : ℤ)+step.leftOffset := by
    have z := hv _ hvalidL
    have hh : 2 ≤ h-1 := z.2.1
    have he : h-1+1 = h := by omega
    refine ⟨z.1,hh,?_⟩
    have hz : ((a*tangentSize q (h-1)+b*(h-1+1) : ℕ) : ℤ) =
        (L : ℤ)+step.leftOffset := z.2.2
    rwa [he] at hz
  have hdimR : 2 ≤ h ∧ 2 ≤ q-1 ∧
      ((b*tangentSize h (q-1)+a*(q-1+1) : ℕ) : ℤ) =
        (capacity h (q-1) : ℤ)+step.rightOffset := hv _ hvalidR
  have hq : 2 ≤ q := hdimL.1
  have hh : 2 ≤ h := hdimR.1
  let k := q-2
  let l := h-1
  have hk : q = k+2 := by dsimp [k]; omega
  have he : h = l+1 := by dsimp [l]; omega
  let n := q+h-1
  let H := ExteriorSquare.Coord K n
  let B := Pi.basisFun K (Fin n)
  have hn : finrank K H = n := ExteriorSquare.finrank_coord _ _
  have hnl : q+(h-1) = n := by dsimp [n]; omega
  have hnr : h+(q-1) = n := by dsimp [n]; omega
  have symmCap : capacity h (q-1) = R := by
    unfold R capacity
    rw [Nat.add_comm h (q-1), Nat.choose_symm_add]
  have symmSize : tangentSize h (q-1) = tangentSize (q-1) h := by simp [tangentSize, Nat.mul_comm]
  have hrOff : (PR : ℤ) = (R : ℤ)+step.rightOffset := by
    rw [symmCap,symmSize,show q-1+1=q by omega] at hdimR
    exact hdimR.2.2
  have hsum : L+R = capacity q h := by
    unfold L R capacity
    rw [hnl, show q-1+h=n by omega]
    exact HyperplaneBudgets.capacity_sum q h (by omega)
  have hsumP : PL+PR = (a+b)*tangentSize q h := by
    unfold PL PR tangentSize
    have h1 : q*(h-1)+1+q = q*h+1 := by
      calc
        _ = q*(h-1+1)+1 := by ring
        _ = _ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ h)]
    have h2 : h+((q-1)*h+1) = q*h+1 := by
      calc
        _ = (q-1+1)*h+1 := by ring
        _ = _ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ q)]
    calc
      _ = a*(q*(h-1)+1+q)+b*(h+((q-1)*h+1)) := by ring
      _ = _ := by rw [h1,h2,Nat.add_mul]
  have hqc : q+h = key.degree+key.height := by
    dsimp [q,h,RootStep.orientedDegree,RootStep.orientedHeight]
    split <;> omega
  have hcap : capacity q h = key.ambient := by
    cases hs : step.swap
    · simp [q,h,RootStep.orientedDegree,RootStep.orientedHeight,hs,RootKey.ambient]
    · simp only [q,h,RootStep.orientedDegree,RootStep.orientedHeight,hs,ite_true,RootKey.ambient]
      unfold capacity
      rw [Nat.add_comm key.height key.degree, Nat.choose_symm_add]
  have hnom : (a+b)*tangentSize q h = key.nominal := by
    change a+b = key.order at hab
    rw [hab]
    cases hs : step.swap <;>
      simp [q,h,RootStep.orientedDegree,RootStep.orientedHeight,hs,RootKey.nominal,tangentSize,Nat.mul_comm]
  have hbud : Compatible ((PL : ℤ)+PR-L-R) ((PL : ℤ)-L) ((PR : ℤ)-R) := by
    rw [show (PL : ℤ)+PR-L-R = (key.nominal : ℤ)-key.ambient by
      rw [← Int.natCast_add, hsumP, hnom, sub_sub, ← Int.natCast_add, hsum, hcap], show (PL : ℤ)-L = step.leftOffset by omega, show (PR : ℤ)-R = step.rightOffset by omega]
    exact hcompat
  have hleft : OrdinaryMixedRank K H (k+2) a b (min L PL) := by
    have z := hl.2
    change OrdinaryMixedRank K (ExteriorSquare.Coord K (q+(h-1))) q a b
      (min L (a*tangentSize q (h-1)+b*(h-1+1))) at z
    rw [hnl,show h-1+1=h by omega] at z
    change OrdinaryMixedRank K H q a b (min L PL) at z
    exact (congrArg (fun d => OrdinaryMixedRank K H d a b (min L PL)) hk) ▸ z
  have hright : OrdinaryMixedRank K H (l+1) b a (min R PR) := by
    have z := hr.2
    change OrdinaryMixedRank K (ExteriorSquare.Coord K (h+(q-1))) h b a
      (min (capacity h (q-1)) (b*tangentSize h (q-1)+a*(q-1+1))) at z
    rw [hnr,symmCap,symmSize,show q-1+1=q by omega] at z
    change OrdinaryMixedRank K H h b a (min R PR) at z
    exact (congrArg (fun d => OrdinaryMixedRank K H d b a (min R PR)) he) ▸ z
  have hhd : (k+1)+(l+1) = finrank K H := by rw [hn]; dsimp [n]; omega
  obtain ⟨U,W,hU,hW,hR⟩ := right_from_dual hhd (hright.map B.dualBasis.equivFun.symm)
  obtain ⟨T,C,hT,hC,hL⟩ := ordinaryMixedRank_succ_iff.mp hleft
  let J := Fin a ⊕ Fin b
  let tag : J → OrdinaryBlock
    | .inl _ => .insideTangent
    | .inr _ => .outsideTangent
  choose t ht using fun i => PureCone.HyperplaneStep.frame_of_plane (hT i)
  choose c hc using fun i => PureCone.HyperplaneStep.frame_of_plane (hC i)
  choose w hw using fun i => PureCone.HyperplaneStep.frame_of_plane (hW i)
  choose u hu using fun i => PureCone.HyperplaneStep.frame_of_plane (hU i)
  let fL : ∀ j : J, Fin ((tag j).length k) → H | .inl i => t i | .inr i => c i
  let fR : ∀ j : J, Fin ((tag j).length k) → H | .inl i => w i | .inr i => u i
  have hL' : ∃ f : ∀ j : J, Fin ((tag j).length k) → H,
      min L PL ≤ finrank K ↥(⨆ i, OrdinaryBlock.left k (ordinaryFrameSpan (K := K) k tag f i)) := by
    refine ⟨fL, ?_⟩
    have hz : (⨆ i, OrdinaryBlock.left k (ordinaryFrameSpan (K := K) k tag fL i)) =
        (⨆ i, wedgePiece (T i) (k+1)) ⊔ ⨆ j, wedgePiece (C j) (k+1) := by
      rw [iSup_sum]
      exact congrArg₂ (· ⊔ ·) (iSup_congr fun i => congrArg (fun Z => wedgePiece (K := K) Z (k+1)) (ht i))
        (iSup_congr fun i => congrArg (fun Z => wedgePiece (K := K) Z (k+1)) (hc i))
    exact (congrArg (fun S : Submodule K (⋀[K]^(k+2) H) => min L PL ≤ finrank K S) hz).mpr hL
  have hR' : ∃ f : ∀ j : J, Fin ((tag j).length k) → H,
      min R PR ≤ finrank K ↥(⨆ i, (tag i).right k (ordinaryFrameSpan (K := K) k tag f i)) := by
    refine ⟨fR, ?_⟩
    have hz : (⨆ i, (tag i).right k (ordinaryFrameSpan (K := K) k tag fR i)) =
        (⨆ i, powerPiece (W i) (k+1)) ⊔ ⨆ j, wedgePiece (U j) k := by
      rw [iSup_sum]
      exact congrArg₂ (· ⊔ ·) (iSup_congr fun i => congrArg (fun Z => powerPiece (K := K) Z (k+1)) (hw i))
        (iSup_congr fun i => congrArg (fun Z => wedgePiece (K := K) Z k) (hu i))
    exact (congrArg (fun S : Submodule K (⋀[K]^(k+1) H) => min R PR ≤ finrank K S) hz).mpr hR
  have avail (i : J) : (tag i).length k ≤ Fintype.card (Fin n) := by
    rcases i with i|i <;>
      simp only [tag, OrdinaryBlock.length, Fintype.card_fin] <;> (dsimp [n]; omega)
  obtain ⟨f,hf,hfR⟩ := ordinary_split_signed B k tag avail hbud hL' hR'
  let P (i : J) := (tag i).parentPlane (ordinaryFrameSpan (K := K) k tag f i)
  have hP (i : J) : finrank K (P i) = k+2 := by
    have hf' := (tag i).finrank_parentPlane k ((finrank_span_eq_card (hf i)).trans (Fintype.card_fin _))
    rcases i with i|i <;> exact hf'
  have hm : OrdinaryMixedRank K (H×K) (k+2) key.order 0 (min key.ambient key.nominal) := by
    apply ordinaryMixedRank_of_families (k := k+1) P (fun i : Fin 0 => i.elim0)
    · simpa [J,a,b] using hab
    · exact Fintype.card_fin _
    · exact hP
    · exact fun i => i.elim0
    · rw [show (⨆ i : Fin 0, wedgePiece (i.elim0 : Submodule K (H×K)) (k+1)) = ⊥ from iSup_of_empty _,sup_bot_eq]
      rwa [hsum,hsumP,hcap,hnom] at hfR
  have hg := rank_le_generic_of_tangents (hm.map (hyperplaneCoordEquiv K q h (by omega)))
  rw [hqc] at hg
  have hG : min key.ambient key.nominal ≤ fullGenericRank K (q-1)
      (key.degree+key.height) key.order := by
    rwa [show q-1=k+1 by omega]
  unfold AchievesRoot
  cases hs : step.swap
  · simpa [q,RootStep.orientedDegree,hs] using hG
  · have hd : (key.degree-1)+1+((q-1)+1) = key.degree+key.height := by
      have hq' : q = key.height := by simp [q,RootStep.orientedDegree,hs]
      have hh' : h = key.degree := by simp [h,RootStep.orientedHeight,hs]
      omega
    rw [rank_profile_dual hd]
    exact hG

end
end BDD.GeneralDegree
