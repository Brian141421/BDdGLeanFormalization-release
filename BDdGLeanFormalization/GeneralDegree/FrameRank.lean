module

public import BDdGLeanFormalization.GeneralDegree.Budgets
public import BDdGLeanFormalization.Trivector.RankProfile
public import BDdGLeanFormalization.TangentCoordinates
public import BDdGLeanFormalization.Rank.Lifting

/-! # Polynomial full-frame coordinates for tangent sums in arbitrary positive exterior degree -/

open Module exteriorPower Set Set.powersetCard PolynomialRank MvPolynomial

namespace BDD.GeneralDegree

@[expose] public section

variable {K I P σ : Type*}

abbrev Frame (K I : Type*) (p : ℕ) := Fin (p+1) → I → K

variable {p : ℕ}

section IntegralCoordinates

variable {R S : Type*} [CommRing R] [CommRing S] [LinearOrder I]

/-- Exterior coordinates of all row replacements, also over an integral coefficient ring. -/
def frameMatrix (v : P → Frame R I p) :
    Matrix (powersetCard I (p+1)) (P × (Fin (p+1) × I)) R :=
  Matrix.of fun t c => (Matrix.of fun i j : Fin (p+1) =>
    if i = c.2.1 then (if ofFinEmbEquiv.symm t j = c.2.2 then 1 else 0)
    else v c.1 i (ofFinEmbEquiv.symm t j)).det

theorem frameMatrix_map (f : R →+* S) (v : P → Frame R I p) :
    (frameMatrix v).map f = frameMatrix (fun p i j => f (v p i j)) := by
  ext t c
  unfold frameMatrix
  rw [Matrix.map_apply, Matrix.of_apply, Matrix.of_apply, RingHom.map_det]
  congr 1
  ext i j
  by_cases h : i = c.2.1
  · by_cases h' : ofFinEmbEquiv.symm t j = c.2.2 <;> simp [h,h']
  · simp [h]

end IntegralCoordinates

/-- A parameter pattern either supplies a free coordinate or fixes the corresponding entry at zero. -/
def patternFrame [Zero K] (e : P → Fin (p+1) → I → Option σ) (x : σ → K) : P → Frame K I p :=
  fun p i j => (e p i j).elim 0 x

variable [Field K] [Fintype I] [LinearOrder I]

/-- The algebraic tangent span defined directly from the frame rows. -/
noncomputable def tangentSpan (v : P → Frame K I p) : Submodule K (⋀[K]^(p+1) (I → K)) :=
  ⨆ i, wedgePiece (Submodule.span K (Set.range (v i))) p

theorem frameMatrix_eq_tangentMatrix (v : P → Frame K I p) :
    frameMatrix v =
      (Matrix.of fun s (ij : P × (Fin (p+1) × I)) => tangentMatrix (Pi.basisFun K I) (v ij.1) s ij.2) := by
  ext s c
  unfold frameMatrix tangentMatrix
  simp only [Matrix.of_apply]
  congr 1
  ext i j
  rw [Matrix.of_apply, Matrix.of_apply]
  by_cases hi : i = c.2.1
  · subst i
    simp [Pi.basisFun_apply, Pi.single_apply, eq_comm]
  · simp [hi]

theorem rank_frameMatrix [Fintype P] (v : P → Frame K I p) :
    (frameMatrix v).rank = finrank K (tangentSpan v) := by
  rw [frameMatrix_eq_tangentMatrix, rank_tangentMatrices]
  rfl

/-- The full-frame polynomial matrix with one independent variable per entry. -/
noncomputable def polynomialMatrix (K : Type*) [Field K] (p n r : ℕ) :=
  frameMatrix (R := MvPolynomial (Fin r × Fin (p+1) × Fin n) K)
    (fun i a b => X (i,a,b))

theorem eval_polynomialMatrix (x : Fin r × Fin (p+1) × Fin n → K) :
    (polynomialMatrix K p n r).map (eval x) = frameMatrix (fun i a b => x (i,a,b)) := by
  rw [polynomialMatrix, frameMatrix_map]
  simp

/-- Generic maximal tangent rank in exterior degree `p+1`.
For an infinite field it agrees with rank over the rational function field. -/
noncomputable def fullGenericRank (K : Type*) [Field K] (p n r : ℕ) : ℕ :=
  PolynomialRank.maxRank (polynomialMatrix K p n r)

theorem fullGenericRank_eq_fractionRank [Infinite K] (p n r : ℕ) :
    fullGenericRank K p n r =
      ((polynomialMatrix K p n r).map
        (algebraMap _ (FractionRing (MvPolynomial (Fin r × Fin (p+1) × Fin n) K)))).rank :=
  RankCertificate.maxRank_eq_fractionRank _

theorem rank_degreeThree (n r : ℕ) :
    fullGenericRank K 2 n r = Trivector.fullGenericRank K n r := rfl

theorem exists_maximum_frame (p n r : ℕ) :
    ∃ v : Fin r → Frame K (Fin n) p, (frameMatrix v).rank = fullGenericRank K p n r := by
  let A := polynomialMatrix K p n r
  have hb : (Set.range fun x => (A.map (MvPolynomial.eval x)).rank) ⊆
      Set.Iic (Fintype.card (Set.powersetCard (Fin n) (p+1))) :=
    by rintro _ ⟨x,rfl⟩; exact Matrix.rank_le_card_height _
  obtain ⟨x,hx⟩ := (Set.range_nonempty (f := fun x => (A.map (MvPolynomial.eval x)).rank)).csSup_mem
    ((Set.finite_Iic _).subset hb)
  change ((polynomialMatrix K p n r).map (eval x)).rank = fullGenericRank K p n r at hx
  rw [eval_polynomialMatrix] at hx
  exact ⟨_,hx⟩

theorem rank_le_fullGenericRank {n r : ℕ} (v : Fin r → Frame K (Fin n) p) :
    (frameMatrix v).rank ≤ fullGenericRank K p n r := by
  have h := PolynomialRank.rank_le_maxRank (polynomialMatrix K p n r)
    (fun x => v x.1 x.2.1 x.2.2)
  rwa [eval_polynomialMatrix] at h

theorem fullGenericRank_le_of_forall {n r b : ℕ}
    (h : ∀ v : Fin r → Frame K (Fin n) p, (frameMatrix v).rank ≤ b) :
    fullGenericRank K p n r ≤ b := by
  obtain ⟨v,hv⟩ := exists_maximum_frame (K := K) p n r
  exact hv ▸ h v
private theorem tangentSpan_add {I : Type*} [Fintype I] [LinearOrder I]
    {r s : ℕ} (v : Fin (r+s) → Frame K I p) :
    tangentSpan v = tangentSpan (fun i : Fin r => v (i.castAdd s)) ⊔
      tangentSpan (fun i : Fin s => v (i.natAdd r)) := by
  unfold tangentSpan
  apply le_antisymm
  · apply iSup_le
    intro i
    exact Fin.addCases
      (fun j => (le_iSup (fun j : Fin r =>
        wedgePiece (Submodule.span K (Set.range (v (j.castAdd s)))) p) j).trans le_sup_left)
      (fun j => (le_iSup (fun j : Fin s =>
        wedgePiece (Submodule.span K (Set.range (v (j.natAdd r)))) p) j).trans le_sup_right) i
  · exact sup_le
      (iSup_le fun i => le_iSup (fun j => wedgePiece (Submodule.span K (Set.range (v j))) p) (i.castAdd s))
      (iSup_le fun i => le_iSup (fun j => wedgePiece (Submodule.span K (Set.range (v j))) p) (i.natAdd r))

private theorem tangent_dimension_bound {n : ℕ} (hn : p+1 ≤ n) (v : Frame K (Fin n) p) :
    finrank K (wedgePiece (Submodule.span K (Set.range v)) p) ≤ tangentSize (p+1) (n-(p+1)) := by
  let U := Submodule.span K (Set.range v)
  have hU : finrank K U ≤ p+1 := by
    simpa [U, Set.finrank] using (finrank_range_le_card (R := K) v)
  change finrank K (wedgePiece U p) ≤ _
  rw [finrank_wedgePiece, Module.finrank_pi, Fintype.card_fin]
  rcases lt_trichotomy (finrank K U) p with h | h | h
  · simp [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (h.trans (Nat.lt_succ_self p))]
  · rw [h, Nat.choose_self, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self p), add_zero, one_mul]
    have he : n-p = (n-(p+1))+1 := by omega
    rw [he]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (Nat.succ_pos p)) _
  · have he : finrank K U = p+1 := by omega
    rw [he, Nat.choose_succ_self_right, Nat.choose_self]
    rfl

theorem frame_rank_nominal {n r : ℕ} (hn : p+1 ≤ n) (v : Fin r → Frame K (Fin n) p) :
    (frameMatrix v).rank ≤ r*tangentSize (p+1) (n-(p+1)) := by
  rw [rank_frameMatrix]
  induction r with
  | zero => rw [tangentSpan, iSup_of_empty, finrank_bot, zero_mul]
  | succ r ih =>
    rw [tangentSpan_add (r := r) (s := 1), Nat.succ_mul]
    let a := tangentSpan (fun i : Fin r => v (i.castAdd 1))
    let b := tangentSpan (fun i : Fin 1 => v (i.natAdd r))
    have hb : finrank K b ≤ tangentSize (p+1) (n-(p+1)) := by
      unfold b tangentSpan
      rw [iSup_unique]
      exact tangent_dimension_bound hn _
    have ha : finrank K a ≤ r*tangentSize (p+1) (n-(p+1)) := ih _
    have h := Submodule.finrank_sup_add_finrank_inf_eq a b
    change finrank K ↥(a ⊔ b) ≤ _
    omega

theorem rank_profile_upper {n : ℕ} (hn : p+1 ≤ n) (r : ℕ) :
    fullGenericRank K p n r ≤ min (r*tangentSize (p+1) (n-(p+1))) (n.choose (p+1)) := by
  apply fullGenericRank_le_of_forall
  intro v
  refine le_min (frame_rank_nominal hn v) ?_
  rw [rank_frameMatrix]
  have he : finrank K (⋀[K]^(p+1) (Fin n → K)) = n.choose (p+1) := by
    rw [exteriorPower.finrank_eq, Module.finrank_pi, Fintype.card_fin]
  exact (tangentSpan v).finrank_le.trans_eq he

theorem rank_profile_monotone (p n : ℕ) : Monotone (fullGenericRank K p n) := by
  intro r s hrs
  obtain ⟨v,hv⟩ := exists_maximum_frame (K := K) p n r
  classical
  let w : Fin s → Frame K (Fin n) p := fun i =>
    if h : i.val < r then v ⟨i.val,h⟩ else 0
  have hle : tangentSpan v ≤ tangentSpan w := by
    apply iSup_le
    intro i
    have he : w (Fin.castLE hrs i) = v i := dite_eq_left i.isLt
    rw [← he]
    exact le_iSup (fun j => wedgePiece (Submodule.span K (Set.range (w j))) p) _
  rw [← hv,rank_frameMatrix]
  exact (Submodule.finrank_mono hle).trans ((rank_frameMatrix w).symm.trans_le (rank_le_fullGenericRank w))

theorem rank_profile_growth {n r s : ℕ} (hn : p+1 ≤ n) (hrs : r ≤ s) :
    fullGenericRank K p n s ≤ fullGenericRank K p n r+(s-r)*tangentSize (p+1) (n-(p+1)) := by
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
  have ha : finrank K (tangentSpan a) ≤ fullGenericRank K p n r :=
    (rank_frameMatrix a).symm.trans_le (rank_le_fullGenericRank a)
  have hb : finrank K (tangentSpan b) ≤ t*tangentSize (p+1) (n-(p+1)) :=
    (rank_frameMatrix b).symm.trans_le (frame_rank_nominal hn b)
  have h := Submodule.finrank_sup_add_finrank_inf_eq (tangentSpan a) (tangentSpan b)
  change finrank K ↥(tangentSpan a ⊔ tangentSpan b) ≤ fullGenericRank K p n r+t*tangentSize (p+1) (n-(p+1))
  omega


end

end BDD.GeneralDegree
