module

public import BDdGLeanFormalization.GeneralDegree.FrameRank
public import BDdGLeanFormalization.ExteriorDuality
public import BDdGLeanFormalization.Rank.ExteriorSigns
public import BDdGLeanFormalization.Trivector.MixedInduction

/-! # Full-rank frames and duality for generic tangent profiles -/

open Module exteriorPower PolynomialRank MvPolynomial

namespace BDD.GeneralDegree

@[expose] public section

variable {K : Type*} [Field K]

set_option maxHeartbeats 1000000 in
/-- The open row-independence test for a selected subfamily of the full frame parameters. -/
theorem generic_selected_rows {p n r : ℕ} {J : Type*} [Fintype J]
    (select : J → Fin r × Fin (p+1)) (v : Fin r → Frame K (Fin n) p)
    (hv : LinearIndependent K (fun j => v (select j).1 (select j).2)) :
    Generic (fun x : (Fin r × Fin (p+1) × Fin n) → K =>
      LinearIndependent K (fun j i => x ((select j).1,(select j).2,i))) := by
  let A : Matrix (Fin n) J (MvPolynomial (Fin r × Fin (p+1) × Fin n) K) :=
    Matrix.of fun i j => X ((select j).1,(select j).2,i)
  have he (x : (Fin r × Fin (p+1) × Fin n) → K) :
      (A.map (eval x)).col = fun j i => x ((select j).1,(select j).2,i) :=
    funext fun _ => funext fun _ => eval_X _
  refine (Trivector.generic_independent_columns A ⟨fun z => v z.1 z.2.1 z.2.2, ?_⟩).mono ?_
  · rwa [he]
  · intro x hx
    rwa [he] at hx

/-- For an infinite field a maximum is attained by a tuple of actual planes. -/
theorem exists_full_maximum_frame [Infinite K] {p n : ℕ} (hn : p+1 ≤ n) (r : ℕ) :
    ∃ v : Fin r → Frame K (Fin n) p, (∀ i, LinearIndependent K (v i)) ∧
      (frameMatrix v).rank = fullGenericRank K p n r := by
  have hmax := generic_maxRank (polynomialMatrix K p n r)
  have hopen : Generic (fun x : (Fin r × Fin (p+1) × Fin n) → K =>
      ∀ i, LinearIndependent K (fun j a => x (i,j,a))) := by
    apply Generic.forall_fintype
    intro i
    exact generic_selected_rows (fun j => (i,j))
      (fun _ j => Pi.basisFun K (Fin n) (Fin.castLE hn j))
      ((Pi.basisFun K (Fin n)).linearIndependent.comp _ (Fin.castLE_injective hn))
  obtain ⟨x,hx,hr⟩ := (hopen.and hmax).exists
  rw [eval_polynomialMatrix] at hr
  exact ⟨_,hx,hr⟩

theorem ambient_equiv_rank {p n r : ℕ}
    (v w : Fin r → Frame K (Fin n) p) (g : (Fin n → K) ≃ₗ[K] (Fin n → K))
    (hg : ∀ i, (Submodule.span K (Set.range (v i))).map g.toLinearMap =
      Submodule.span K (Set.range (w i))) :
    (frameMatrix v).rank = (frameMatrix w).rank := by
  rw [rank_frameMatrix, rank_frameMatrix]
  have he : (tangentSpan v).map (exteriorPower.map (p+1) g.toLinearMap) = tangentSpan w := by
    rw [tangentSpan, tangentSpan, Submodule.map_iSup]
    exact iSup_congr fun i => by rw [RankCertificate.map_wedgePiece_equiv, hg i]
  exact (Submodule.equivMapOfInjective _ (map_injective_field g.injective) _).finrank_eq.trans
    (congrArg (fun S : Submodule K (⋀[K]^(p+1) (Fin n → K)) => finrank K S) he)

private theorem dual_rank_le [Infinite K] {p l n r : ℕ} (hn : p+1+(l+1) = n) :
    fullGenericRank K p n r ≤ fullGenericRank K l n r := by
  let V := Fin n → K
  have hV : finrank K V = n := by simp [V]
  obtain ⟨v,hv,hr⟩ := exists_full_maximum_frame (K := K) (p := p) (n := n) (by omega) r
  let U i := Submodule.span K (Set.range (v i))
  have hU (i : Fin r) : finrank K (U i) = p+1 :=
    (finrank_span_eq_card (hv i)).trans (Fintype.card_fin _)
  let b := Pi.basisFun K (Fin n)
  let e := b.dualBasis.equivFun
  let W (i : Fin r) := (U i).dualAnnihilator.map e.toLinearMap
  have hW (i : Fin r) : finrank K (W i) = l+1 := by
    rw [show W i = _ from rfl, LinearEquiv.finrank_map_eq]
    have ha := Subspace.finrank_add_finrank_dualAnnihilator_eq (U i)
    rw [hU, hV] at ha
    omega
  let w (i : Fin r) (j : Fin (l+1)) : V :=
    ((finBasisOfFinrankEq K (W i) (hW i)) j : V)
  have hw (i : Fin r) : Submodule.span K (Set.range (w i)) = W i := by
    rw [show w i = (W i).subtype ∘ finBasisOfFinrankEq K (W i) (hW i) from rfl,
      Set.range_comp, ← Submodule.map_span, Basis.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hvol : finrank K (⋀[K]^(finrank K V) V) = finrank K K := by
    rw [exteriorPower.finrank_eq, Nat.choose_self, Module.finrank_self]
  let vol := LinearEquiv.ofFinrankEq _ _ hvol
  let c := complementDuality vol (hn.trans hV.symm)
  have hmap (i : Fin r) :
      ((wedgePiece (U i) p).map c.toLinearMap).map (exteriorPower.map (l+1) e.toLinearMap) =
        wedgePiece (W i) l := by
    rw [show c = _ from rfl, map_tangent_complementDuality _ _ _ (hU i),
      RankCertificate.map_wedgePiece_equiv]
  have hsum : ((tangentSpan v).map c.toLinearMap).map (exteriorPower.map (l+1) e.toLinearMap) =
      tangentSpan w := by
    rw [tangentSpan, tangentSpan, Submodule.map_iSup, Submodule.map_iSup]
    exact iSup_congr fun i => (hmap i).trans (by rw [hw])
  have hd : (frameMatrix v).rank = (frameMatrix w).rank := by
    rw [rank_frameMatrix, rank_frameMatrix, ← hsum]
    exact ((Submodule.equivMapOfInjective _ c.injective _).finrank_eq).trans
      (Submodule.equivMapOfInjective _ (map_injective_field e.injective) _).finrank_eq
  rw [← hr, hd]
  exact rank_le_fullGenericRank w

theorem rank_profile_dual [Infinite K] {p l n : ℕ} (hn : p+1+(l+1) = n) (r : ℕ) :
    fullGenericRank K p n r = fullGenericRank K l n r :=
  le_antisymm (dual_rank_le hn) (dual_rank_le (by omega))

end

end BDD.GeneralDegree
