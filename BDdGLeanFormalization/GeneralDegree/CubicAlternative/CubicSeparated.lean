module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.CubicExtension
import Mathlib.Tactic
import Mathlib.LinearAlgebra.DirectSum.Finite

open Module Set exteriorPower ExteriorSquare

namespace BDD.GeneralDegree.CubicAlternative

@[expose] public section

universe u
variable {K B H : Type u} {I : Type*} [Field K] [AddCommGroup B] [Module K B] [FiniteDimensional K B]
  [AddCommGroup H] [Module K H] [FiniteDimensional K H]

theorem indep_of_sum_finrank {V J : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Fintype J] (S : J → Submodule K V)
    (h : (∑ i, finrank K (S i)) ≤ finrank K ↥(⨆ i, S i)) : iSupIndep S := by
  classical
  let f := DirectSum.coeLinearMap S
  rw [← DirectSum.range_coeLinearMap,← Module.finrank_directSum] at h
  change finrank K _ ≤ finrank K f.range at h
  have hnull := LinearMap.finrank_range_add_finrank_ker f
  have hker : LinearMap.ker f = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  exact iSupIndep_of_dfinsupp_lsum_injective _ (LinearMap.ker_eq_bot.mp hker)

noncomputable def cubicGroup (P : I → Submodule K B) : Submodule K (⋀[K]^3 (B×H)) :=
  ⨆ i, wedgePiece ((P i).map (LinearMap.inl K B H)) 2

/-- A marked group on the first summand is compatible with an independent
ordinary tangent and cone prefix supported on the complementary summand. -/
theorem cubic_separated_prefix (P : I → Submodule K B) {a c d : ℕ}
    (hn : 6 ≤ finrank K H)
    (h : CubicMixedRank (⊥ : Submodule K (⋀[K]^3 H)) a c 0
      (ordinaryCubicNominal (finrank K H) a c 0))
    (hd : d ≤ finrank K (cubicGroup (H := H) P)) :
    CubicMixedRank (cubicGroup (H := H) P) a c 0
      (d + ordinaryCubicNominal (finrank K (B×H)) a c 0) := by
  obtain ⟨T,C,Z,hT,hC,hZ,hr⟩ := cubicMixedRank_iff_planes.mp h
  let U : Fin a ⊕ Fin c → Submodule K H := Sum.elim T C
  let Q := cubicGroup (H := H) P
  have hz : (⨆ i : Fin 0, powerPiece (Z i) 3) = ⊥ := iSup_of_empty _
  rw [hz,sup_bot_eq] at hr
  have hi : iSupIndep (fun i => wedgePiece (U i) 2) := by
    apply indep_of_sum_finrank
    rw [iSup_sum,Fintype.sum_sum_type]
    have h1 (i : Fin a) : finrank K (wedgePiece (U (.inl i)) 2) = 3*finrank K H-8 :=
      CubicPiece.finrank_space .tangent _ (hT i) hn
    have h2 (i : Fin c) : finrank K (wedgePiece (U (.inr i)) 2) = finrank K H-2 :=
      CubicPiece.finrank_space .cone _ (hC i) hn
    simp only [h1,h2,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact hr
  let e := LinearEquiv.prodComm K H B
  let F := LinearMap.inr K B H
  have hI : iSupIndep (fun i => wedgePiece ((U i).map F) 2) := by
    have h0 := cubic_wedge_ambient_indep (V := B) (by omega : 3 ≤ finrank K H) U hi
    have hm := LinearMap.iSupIndep_map (exteriorPower.map 3 e.toLinearMap)
      (exteriorPower.map_injective_field e.injective) h0
    have hcomp : e.toLinearMap.comp (LinearMap.inl K H B) = F := by
      ext x <;> rfl
    simp only [RankCertificate.map_wedgePiece_equiv,← Submodule.map_comp,hcomp] at hm
    exact hm
  let T' (i : Fin a) := (T i).map F
  let C' (i : Fin c) := (C i).map F
  have hT' (i) : finrank K (T' i) = 3 :=
    (Submodule.equivMapOfInjective _ LinearMap.inr_injective _).finrank_eq.symm.trans (hT i)
  have hC' (i) : finrank K (C' i) = 2 :=
    (Submodule.equivMapOfInjective _ LinearMap.inr_injective _).finrank_eq.symm.trans (hC i)
  let S := ⨆ i, wedgePiece ((U i).map F) 2
  have hS : (⨆ i, wedgePiece (T' i) 2) ⊔ (⨆ i, wedgePiece (C' i) 2) = S := by
    dsimp only [S]
    rw [iSup_sum]
    rfl
  have hdis : Disjoint Q S := cubic_separated_sums P U
  have he := Submodule.finrank_sup_add_finrank_inf_eq Q S
  rw [hdis.eq_bot,finrank_bot,add_zero] at he
  have hg : 6 ≤ finrank K (B × H) := by rw [Module.finrank_prod]; omega
  have hnew : finrank K S = ordinaryCubicNominal (finrank K (B×H)) a c 0 := by
    rw [finrank_iSup_of_indep _ hI,Fintype.sum_sum_type]
    have h1 (i : Fin a) : finrank K (wedgePiece ((U (.inl i)).map F) 2) = 3*finrank K (B×H)-8 :=
      CubicPiece.finrank_space .tangent _ (hT' i) hg
    have h2 (i : Fin c) : finrank K (wedgePiece ((U (.inr i)).map F) 2) = finrank K (B×H)-2 :=
      CubicPiece.finrank_space .cone _ (hC' i) hg
    simp only [h1,h2,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      ordinaryCubicNominal,Nat.mul_zero,Nat.add_zero]
    rfl
  refine (cubicMixedRank_iff_planes_with_background _).mpr ⟨T',C',Fin.elim0,hT',hC',fun i => i.elim0,?_⟩
  have he0 : (⨆ i : Fin 0, powerPiece ((Fin.elim0 i : Submodule K (B×H))) 3) = ⊥ := iSup_of_empty _
  rw [he0,sup_bot_eq,hS]
  change _ ≤ finrank K ↥(Q ⊔ S)
  rw [he,hnew]
  exact Nat.add_le_add_right hd _

end
end BDD.GeneralDegree.CubicAlternative
