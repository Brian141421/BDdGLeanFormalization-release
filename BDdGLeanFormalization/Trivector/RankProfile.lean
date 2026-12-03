module

public import BDdGLeanFormalization.Trivector.FrameRank

/-! # Full-frame rank profiles and critical orders -/

open Module exteriorPower Set

namespace Trivector

@[expose] public section

variable {K : Type*} [Field K]

theorem exists_maximum_frame (n r : ℕ) :
    ∃ v : Fin r → Frame K (Fin n), (frameMatrix v).rank = fullGenericRank K n r := by
  let P := polynomialFrameMatrix (K := K) (fullPattern (P := Fin r) (I := Fin n))
  have hb : (Set.range fun x => (P.map (MvPolynomial.eval x)).rank) ⊆ Set.Iic (Fintype.card (Set.powersetCard (Fin n) 3)) :=
    by rintro _ ⟨x,rfl⟩; exact Matrix.rank_le_card_height _
  obtain ⟨x,hx⟩ := (Set.range_nonempty (f := fun x => (P.map (MvPolynomial.eval x)).rank)).csSup_mem
    ((Set.finite_Iic _).subset hb)
  change (P.map (MvPolynomial.eval x)).rank = fullGenericRank K n r at hx
  rw [show P = _ from rfl, eval_polynomialFrameMatrix] at hx
  exact ⟨_,hx⟩

theorem rank_le_fullGenericRank {n r : ℕ} (v : Fin r → Frame K (Fin n)) :
    (frameMatrix v).rank ≤ fullGenericRank K n r := by
  have h := PolynomialRank.rank_le_maxRank
    (polynomialFrameMatrix (K := K) (fullPattern (P := Fin r) (I := Fin n)))
    (fun p => v p.1 p.2.1 p.2.2)
  rw [eval_polynomialFrameMatrix] at h
  exact h

theorem fullGenericRank_le_of_forall {n r b : ℕ}
    (h : ∀ v : Fin r → Frame K (Fin n), (frameMatrix v).rank ≤ b) :
    fullGenericRank K n r ≤ b := by
  obtain ⟨v,hv⟩ := exists_maximum_frame (K := K) n r
  exact hv ▸ h v

private theorem tangentSpan_add {I : Type*} [Fintype I] [LinearOrder I]
    {r s : ℕ} (v : Fin (r+s) → Frame K I) :
    tangentSpan v = tangentSpan (fun i : Fin r => v (i.castAdd s)) ⊔
      tangentSpan (fun i : Fin s => v (i.natAdd r)) := by
  unfold tangentSpan
  apply le_antisymm
  · apply iSup_le
    intro i
    exact Fin.addCases
      (fun j => (le_iSup (fun j : Fin r =>
        wedgePiece (Submodule.span K (Set.range (v (j.castAdd s)))) 2) j).trans le_sup_left)
      (fun j => (le_iSup (fun j : Fin s =>
        wedgePiece (Submodule.span K (Set.range (v (j.natAdd r)))) 2) j).trans le_sup_right) i
  · exact sup_le
      (iSup_le fun i => le_iSup (fun j => wedgePiece (Submodule.span K (Set.range (v j))) 2) (i.castAdd s))
      (iSup_le fun i => le_iSup (fun j => wedgePiece (Submodule.span K (Set.range (v j))) 2) (i.natAdd r))

private theorem tangent_dimension_bound {n : ℕ} (hn : 3 ≤ n) (v : Frame K (Fin n)) :
    finrank K (wedgePiece (Submodule.span K (Set.range v)) 2) ≤ D n := by
  let U := Submodule.span K (Set.range v)
  have hU : finrank K U ≤ 3 := by
    simpa [U, Set.finrank] using (finrank_range_le_card (R := K) v)
  change finrank K (wedgePiece U 2) ≤ _
  rw [finrank_wedgePiece, Module.finrank_pi, Fintype.card_fin]
  unfold D
  interval_cases h : finrank K U <;> norm_num [h, Nat.choose] <;> omega

theorem frame_rank_nominal {n r : ℕ} (hn : 3 ≤ n) (v : Fin r → Frame K (Fin n)) :
    (frameMatrix v).rank ≤ r*D n := by
  rw [rank_frameMatrix]
  induction r with
  | zero => rw [tangentSpan, iSup_of_empty, finrank_bot, zero_mul]
  | succ r ih =>
    rw [tangentSpan_add (r := r) (s := 1), Nat.succ_mul]
    let a := tangentSpan (fun i : Fin r => v (i.castAdd 1))
    let b := tangentSpan (fun i : Fin 1 => v (i.natAdd r))
    have hb : finrank K b ≤ D n := by
      unfold b tangentSpan
      rw [iSup_unique]
      exact tangent_dimension_bound hn _
    have ha : finrank K a ≤ r*D n := ih _
    have h := Submodule.finrank_sup_add_finrank_inf_eq a b
    change finrank K ↥(a ⊔ b) ≤ _
    omega

theorem rank_profile_upper {n : ℕ} (hn : 3 ≤ n) (r : ℕ) :
    fullGenericRank K n r ≤ min (r*D n) (M n) := by
  apply fullGenericRank_le_of_forall
  intro v
  refine le_min (frame_rank_nominal hn v) ?_
  rw [rank_frameMatrix]
  have he : finrank K (⋀[K]^3 (Fin n → K)) = M n := by
    rw [exteriorPower.finrank_eq, Module.finrank_pi, Fintype.card_fin]
    rfl
  exact (tangentSpan v).finrank_le.trans_eq he

theorem rank_profile_monotone (n : ℕ) : Monotone (fullGenericRank K n) := by
  intro r s hrs
  obtain ⟨v,hv⟩ := exists_maximum_frame (K := K) n r
  classical
  let w : Fin s → Frame K (Fin n) := fun i =>
    if h : i.val < r then v ⟨i.val,h⟩ else 0
  have hle : tangentSpan v ≤ tangentSpan w := by
    apply iSup_le
    intro i
    have he : w (Fin.castLE hrs i) = v i := dite_eq_left i.isLt
    rw [← he]
    exact le_iSup (fun j => wedgePiece (Submodule.span K (Set.range (w j))) 2) _
  rw [← hv,rank_frameMatrix]
  exact (Submodule.finrank_mono hle).trans ((rank_frameMatrix w).symm.trans_le (rank_le_fullGenericRank w))

theorem rank_profile_growth {n r s : ℕ} (hn : 3 ≤ n) (hrs : r ≤ s) :
    fullGenericRank K n s ≤ fullGenericRank K n r+(s-r)*D n := by
  apply fullGenericRank_le_of_forall
  intro w
  let t := s-r
  let e : Fin (r+t) ≃ Fin s := (Fin.castOrderIso (by dsimp [t]; omega)).toEquiv
  let w' := w ∘ e
  have hspan : tangentSpan w' = tangentSpan w := by
    unfold tangentSpan
    exact e.iSup_congr (fun _ => rfl)
  rw [rank_frameMatrix, ← hspan, tangentSpan_add (r := r) (s := t)]
  let a := fun i : Fin r => w' (i.castAdd t)
  let b := fun i : Fin t => w' (i.natAdd r)
  have ha : finrank K (tangentSpan a) ≤ fullGenericRank K n r :=
    (rank_frameMatrix a).symm.trans_le (rank_le_fullGenericRank a)
  have hb : finrank K (tangentSpan b) ≤ t*D n :=
    (rank_frameMatrix b).symm.trans_le (frame_rank_nominal hn b)
  have h := Submodule.finrank_sup_add_finrank_inf_eq (tangentSpan a) (tangentSpan b)
  change finrank K ↥(tangentSpan a ⊔ tangentSpan b) ≤ fullGenericRank K n r+t*D n
  omega

/-- Maximum full-frame rank for ordinary dimensions from its two critical orders. -/
theorem ordinary_profile_of_critical {n : ℕ} (hn : 3 ≤ n)
    (hlo : (M n/D n)*D n ≤ fullGenericRank K n (M n/D n))
    (hhi : M n ≤ fullGenericRank K n ((M n+D n-1)/D n)) (r : ℕ) :
    fullGenericRank K n r = min (r*D n) (M n) := by
  have hd : 0 < D n := by unfold D; omega
  apply RankCertificate.critical_rank_profile _ hd (rank_profile_monotone n) (rank_profile_upper hn)
    (fun _ _ h => rank_profile_growth hn h) ?_ ?_ r
  · exact hlo.antisymm' ((rank_profile_upper hn _).trans (min_le_left _ _))
  · exact hhi.antisymm' ((rank_profile_upper hn _).trans (min_le_right _ _))

end

end Trivector
