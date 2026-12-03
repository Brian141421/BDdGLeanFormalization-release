module

public import BDdGLeanFormalization.GeneralDegree.SmallBlocks.SeedGeometry
import Mathlib.Tactic

/-! # Interpret the seed ranks and relations in actual exterior subspaces -/

open Module Matrix Set Set.powersetCard exteriorPower

namespace BDD.GeneralDegree.SmallBlocks

@[expose] public section

theorem finrank_fin_iSup_le {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {s d : ℕ} (S : Fin s → Submodule K V)
    (h : ∀ i, finrank K (S i) ≤ d) : finrank K ↥(⨆ i, S i) ≤ s*d := by
  induction s with
  | zero => simp
  | succ s ih =>
    have he : (⨆ i, S i) = S 0 ⊔ ⨆ i : Fin s, S i.succ := by
      apply le_antisymm
      · exact iSup_le (fun i => Fin.cases le_sup_left
          (fun j => (le_iSup (fun j : Fin s => S j.succ) j).trans le_sup_right) i)
      · exact sup_le (le_iSup S 0) (iSup_le fun i => le_iSup S i.succ)
    rw [he,Nat.succ_mul]
    have H := Submodule.finrank_sup_add_finrank_inf_eq (S 0) (⨆ i : Fin s, S i.succ)
    have H₀ := h 0
    have H₁ := ih (fun i => S i.succ) (fun i => h i.succ)
    omega

theorem rank_cast_of_minor {K : Type*} [Field K] {m n t : Type*}
    [Fintype m] [Fintype n] [Fintype t] [DecidableEq t]
    {A : Matrix m n ℤ} (r : t → m) (c : t → n) {B : Matrix t t ℤ}
    (h : B*A.submatrix r c=1) :
    Fintype.card t ≤ (A.map (Int.castRingHom K)).rank := by
  have hi := rank_cast_of_left_inverse K h
  have hr := rank_submatrix_le (A.map (Int.castRingHom K)) r c
  exact hi.ge.trans hr

theorem finrank_seed_lower {K : Type*} [Field K] {n p r m : ℕ} (hn : 0 < n)
    (rows : List (List ℕ)) (wedges : List (List (List ℤ)))
    (row : Fin r → Fin p ↪o Fin n) (hr : ∀ i j, row i j = rowsAt hn rows i.val j)
    (hs : Function.Surjective row)
    (S : Submodule K (⋀[K]^p (Fin n → K)))
    (hw : ∀ j : Fin m, wedgeAt K (frameAt n p (wedges.getD j.val [])) ∈ S)
    {d : ℕ} (h : d ≤ (coeffMatrix (p := p) (r := r) (m := m) hn rows wedges |>.map
      (Int.castRingHom K)).rank) : d ≤ finrank K S := by
  rw [← rank_wedge_span K hn rows wedges row hr hs] at h
  exact h.trans (Submodule.finrank_mono (Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact hw j)))

/-- An integral left inverse for selected coordinate probes proves independence
of the actual exterior vectors, over any coefficient field. -/
theorem independent_of_probes {K : Type*} [Field K] {V : Type*} [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {m : ℕ} (P : Fin m → V →ₗ[K] K) (v : Fin m → V)
    {A B : Matrix (Fin m) (Fin m) ℤ} (h : B*A=1)
    (hv : ∀ i j, P i (v j) = (A i j : K)) : LinearIndependent K v := by
  let f := LinearMap.pi P
  have he : f ∘ v = (A.map (Int.castRingHom K)).col := by
    funext j i
    exact hv i j
  have hspan : finrank K (Submodule.span K (range (f ∘ v))) = m := by
    rw [he, ← Matrix.rank_eq_finrank_span_cols, rank_cast_of_left_inverse K h, Fintype.card_fin]
  apply LinearIndependent.of_comp f
  rw [linearIndependent_iff_card_eq_finrank_span]
  simpa only [Fintype.card_fin,Set.finrank] using hspan.symm


namespace Frames
variable {s c : ℕ} (F : Frames s c) (K : Type*) [Field K]

/-- When every signed column is the corresponding adapted generator, the
certificate rank is the actual tangent sum rank. -/
theorem tangent_rank {r : ℕ} (rows : List (List ℕ)) (wedges : List (List (List ℤ)))
    (row : Fin r → Fin 3 ↪o Fin (3+c)) (hr : ∀ i j, row i j = rowsAt (show 0 < 3+c by omega) rows i.val j)
    (hs : Function.Surjective row)
    (hw : ∀ j : Fin (s*(1+3*c)), frameAt (3+c) 3 (wedges.getD j.val []) =
      F.tangentFrame ((tangentIndex (s := s) (c := c)).symm j).1 ((tangentIndex (s := s) (c := c)).symm j).2) :
    finrank K ↥(⨆ i, wedgePiece (F.plane K i) 2) =
      (coeffMatrix (n := 3+c) (p := 3) (r := r) (m := s*(1+3*c)) (by omega) rows wedges |>.map
        (Int.castRingHom K)).rank := by
  rw [← F.tangent_span_all K, ← rank_wedge_span K (m := s*(1+3*c)) (show 0 < 3+c by omega)
    rows wedges row hr hs]
  change finrank K (Submodule.span K (range fun j =>
    wedgeAt K (F.tangentFrame ((tangentIndex (s := s) (c := c)).symm j).1
      ((tangentIndex (s := s) (c := c)).symm j).2))) = _
  have eq : (fun j : Fin (s*(1+3*c)) =>
      wedgeAt K (frameAt (3+c) 3 (wedges.getD j.val []))) =
      (fun j => wedgeAt K (F.tangentFrame ((tangentIndex (s := s) (c := c)).symm j).1
        ((tangentIndex (s := s) (c := c)).symm j).2)) := by
    funext j
    exact congrArg (wedgeAt K) (hw j)
  rw [eq]

/-- Evaluate the sum of the actual relation components in each exterior
coordinate. The full signed matrix identity is consequently a zero sum in
the exterior power. -/
theorem relation_sum_zero {l r : ℕ} (M : Matrix (Fin (s*(1+3*c))) (Fin l) ℤ)
    (rows : List (List ℕ)) (wedges : List (List (List ℤ)))
    (row : Fin r → Fin 3 ↪o Fin (3+c)) (hr : ∀ i j, row i j = rowsAt (show 0 < 3+c by omega) rows i.val j)
    (hs : Function.Surjective row)
    (hw : ∀ j : Fin (s*(1+3*c)), frameAt (3+c) 3 (wedges.getD j.val []) =
      F.tangentFrame ((tangentIndex (s := s) (c := c)).symm j).1 ((tangentIndex (s := s) (c := c)).symm j).2)
    (hz : coeffMatrix (n := 3+c) (p := 3) (r := r) (m := s*(1+3*c)) (by omega) rows wedges * M = 0)
    (j : Fin l) : ∑ i, F.relation K M j i = 0 := by
  let b := (Pi.basisFun K (Fin (3+c))).exteriorPower 3
  apply b.repr.injective
  ext z
  obtain ⟨i,hi⟩ := hs (ofFinEmbEquiv.symm z)
  have hzi : ofFinEmbEquiv (row i) = z := by simp only [hi,Equiv.apply_symm_apply]
  change b.repr (∑ x, F.relation K M j x) z = b.repr 0 z
  rw [← hzi]
  change coordProbe K (row i) (∑ x, F.relation K M j x) = coordProbe K (row i) 0
  rw [map_zero]
  simp only [relation,map_sum,map_smul,smul_eq_mul]
  let e := tangentIndex (s := s) (c := c)
  let v (x : Fin s × TIndex c) : K :=
    (M (e x) j : K)*coordProbe K (row i) (F.tangentColumn K x.1 x.2)
  change (∑ a, ∑ b, v (a,b)) = 0
  rw [← Fintype.sum_prod_type v, ← e.symm.sum_comp v]
  have hcoeff (x : Fin (s*(1+3*c))) :
      coordProbe K (row i) (F.tangentColumn K ((tangentIndex (s := s) (c := c)).symm x).1
        ((tangentIndex (s := s) (c := c)).symm x).2) =
        (coeffMatrix (n := 3+c) (p := 3) (r := r) (m := s*(1+3*c)) (by omega) rows wedges i x : K) := by
    simp only [tangentColumn,← hw,coordProbe_apply,coeffMatrix,Matrix.of_apply,hr]
  simp only [v,e,Equiv.apply_symm_apply,hcoeff]
  have hh := congrArg (fun N : Matrix (Fin r) (Fin l) ℤ => (N i j : K)) hz
  rw [Matrix.mul_apply, Int.cast_sum] at hh
  simpa only [Int.cast_mul,Matrix.zero_apply,Int.cast_zero,mul_comm] using hh

def columnInPlane {s c : ℕ} (i : Fin s) (j : Fin (1+3*c)) : Fin (s*(1+3*c)) :=
  finProdFinEquiv (i,j)

theorem relation_probe {l r : ℕ} (M : Matrix (Fin (s*(1+3*c))) (Fin l) ℤ)
    (rows : List (List ℕ)) (wedges : List (List (List ℤ)))
    (row : Fin r → Fin 3 ↪o Fin (3+c)) (hr : ∀ i j, row i j = rowsAt (show 0 < 3+c by omega) rows i.val j)
    (hw : ∀ j : Fin (s*(1+3*c)), frameAt (3+c) 3 (wedges.getD j.val []) =
      F.tangentFrame ((tangentIndex (s := s) (c := c)).symm j).1 ((tangentIndex (s := s) (c := c)).symm j).2)
    (i : Fin r) (j : Fin l) (a : Fin s) :
    coordProbe K (row i) (F.relation K M j a) =
      ((∑ t : Fin (1+3*c),
        coeffMatrix (n := 3+c) (p := 3) (r := r) (m := s*(1+3*c)) (by omega)
          rows wedges i (columnInPlane a t) * M (columnInPlane a t) j : ℤ) : K) := by
  let e : TIndex c ≃ Fin (1+3*c) :=
    ((Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv)
  have he (t : TIndex c) :
      columnInPlane a (e t) = (tangentIndex (s := s) (c := c)) (a,t) := rfl
  rw [← e.sum_comp]
  simp only [relation,map_sum,map_smul,smul_eq_mul,Int.cast_sum,Int.cast_mul,he]
  apply Finset.sum_congr rfl
  intro t _
  rw [mul_comm]
  congr 1
  have hw' := hw ((tangentIndex (s := s) (c := c)) (a,t))
  rw [Equiv.symm_apply_apply] at hw'
  rw [tangentColumn, ← hw', coordProbe_apply]
  simp only [coeffMatrix,Matrix.of_apply,hr]

end Frames

end
end BDD.GeneralDegree.SmallBlocks
