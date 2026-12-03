module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.PacketData.SeedColumns
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.OrdinaryCubic
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.CubicExtension
public import BDdGLeanFormalization.PureConeArchived
import Mathlib.Tactic

open Module exteriorPower Set ExteriorSquare

namespace BDD.GeneralDegree.CubicAlternative

open PacketData UnitTransfer

@[expose] public section

universe u
variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V]

/-- Every short row list is contained in a plane of its advertised size. -/
theorem exists_plane_containing_frame [FiniteDimensional K V] {d : ℕ} (hd : d ≤ finrank K V)
    (v : Fin d → V) : ∃ U : Submodule K V, finrank K U = d ∧ ∀ j, v j ∈ U := by
  classical
  let U := Submodule.span K (range v)
  have hU : finrank K U ≤ d := by
    rw [← Fintype.card_fin d]
    exact (finrank_span_le_card _).trans (by
      convert Fintype.card_range_le v
      rw [Set.toFinset_card])
  obtain ⟨W,hW⟩ := Submodule.exists_isCompl U
  have hr := Submodule.finrank_add_eq_of_isCompl hW
  obtain ⟨P,hP⟩ := plane_of_dimension (K := K) (H := W) (d-finrank K U) (by omega)
  let Q := P.map W.subtype
  have he : finrank K Q = d-finrank K U :=
    (Submodule.equivMapOfInjective _ Subtype.val_injective P).finrank_eq.symm.trans hP
  have hle : Q ≤ W := Submodule.map_le_iff_le_comap.mpr (fun p _ => p.prop)
  have hj := Submodule.finrank_sup_add_finrank_inf_eq U Q
  rw [(hW.disjoint.mono_right hle).eq_bot,finrank_bot,add_zero,he] at hj
  exact ⟨U ⊔ Q,by omega,fun j => Submodule.mem_sup_left (Submodule.subset_span (mem_range_self j))⟩

private theorem full_wedge_mem (U : Submodule K V) {d : ℕ} (f : Fin d → V)
    (hf : ∀ i, f i ∈ U) : ιMulti K d f ∈ powerPiece U d := by
  rw [powerPiece_eq_range]
  refine ⟨ιMulti K d (fun i => ⟨f i,hf i⟩),?_⟩
  rw [map_apply_ιMulti]
  rfl

private theorem cubic_first_two (U : Submodule K V) (f : Fin 3 → V)
    (h0 : f 0 ∈ U) (h1 : f 1 ∈ U) : ιMulti K 3 f ∈ wedgePiece U 2 := by
  let v : Fin 2 → V := ![f 0,f 1]
  have he : Fin.snoc v (f 2) = f := by
    funext i
    fin_cases i <;> rfl
  rw [← he]
  have hle : Submodule.span K (range v) ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    fin_cases j
    · exact h0
    · exact h1
  exact (wedge_cubic_mono hle) (PureCone.Archived.snoc_mem (K := K) v (f 2))

/-- The exact ordered coordinate extras from the archived matrix. -/
noncomputable def seedExtraSpace (K : Type*) [Field K] (i : Fin 54) :
    Submodule K (⋀[K]^3 (Fin (seedAt i).n → K)) :=
  Submodule.span K (range fun j : Fin (seedAt i).extras.size =>
    ((Pi.basisFun K (Fin (seedAt i).n)).exteriorPower 3)
      (rowSupport (checkedExtraRow (seedAt i) j (seedAt_extras i))))

/-- An archived matrix lower bound gives a geometric witness on actual
full-dimensional containing planes and exactly the archived extra space. -/
theorem seed_cubic_of_rank [CharZero K] (i : Fin 54) (hn : 4 ≤ (seedAt i).n) (hs : SeedRankOK i) :
    CubicMixedRank (seedExtraSpace K i) (seedAt i).a (seedAt i).c (seedAt i).b (seedAt i).target := by
  let s := seedAt i
  let w (rows : Array ℕ) (j : ℕ) : Fin s.n → K := fun k => (bitVec rows j k.val : K)
  change 4 ≤ s.n at hn
  have hd : finrank K (Fin s.n → K) = s.n := finrank_coord K _
  choose T hT ht using fun a : Fin s.a =>
    exists_plane_containing_frame (K := K) (d := 3) (by omega) (fun j => w s.tangents[a.val]! j.val)
  choose C hC hc using fun c : Fin s.c =>
    exists_plane_containing_frame (K := K) (d := 2) (by omega) (fun j => w s.cones[c.val]! j.val)
  choose B hB hb using fun b : Fin s.b =>
    exists_plane_containing_frame (K := K) (d := 4) (by omega) (fun j => w s.cofactors[b.val]! j.val)
  apply (cubicMixedRank_iff_planes_with_background _).mpr
  refine ⟨T,C,B,hT,hC,hB,(archived_seed_span_of_rank i hs).trans (Submodule.finrank_mono ?_)⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  rcases j with ⟨a,u|⟨p,e⟩⟩|⟨c,e⟩|⟨b,sk⟩|z
  · apply Submodule.mem_sup_right
    apply Submodule.mem_sup_left
    apply Submodule.mem_sup_left
    apply le_iSup (fun a => wedgePiece (T a) 2) a
    apply cubic_first_two
    · exact ht a (0 : Fin 3)
    · exact ht a (1 : Fin 3)
  · apply Submodule.mem_sup_right
    apply Submodule.mem_sup_left
    apply Submodule.mem_sup_left
    apply le_iSup (fun a => wedgePiece (T a) 2) a
    apply cubic_first_two <;> fin_cases p
    · exact ht a (0 : Fin 3)
    · exact ht a (0 : Fin 3)
    · exact ht a (1 : Fin 3)
    · exact ht a (1 : Fin 3)
    · exact ht a (2 : Fin 3)
    · exact ht a (2 : Fin 3)
  · apply Submodule.mem_sup_right
    apply Submodule.mem_sup_left
    apply Submodule.mem_sup_right
    apply le_iSup (fun c => wedgePiece (C c) 2) c
    apply cubic_first_two
    · exact hc c (0 : Fin 2)
    · exact hc c (1 : Fin 2)
  · apply Submodule.mem_sup_right
    apply Submodule.mem_sup_right
    apply le_iSup (fun b => powerPiece (B b) 3) b
    apply full_wedge_mem
    intro j
    let row (r : Fin 3) : Fin 4 := ⟨if r.val < sk.val then r.val else r.val+1,by split <;> omega⟩
    have hj : (fun k : Fin s.n => (adaptedFrame s (.inr (.inr (b,sk))) j k.val : K)) =
        w s.cofactors[b.val]! (row j).val := by
      fin_cases j <;> rfl
    exact hj.symm ▸ hb b (row j)
  · apply Submodule.mem_sup_left
    exact Submodule.subset_span (mem_range_self z)

theorem ordinary_seed_of_rank [CharZero K] (i : Fin 54) (hn : 6 ≤ (seedAt i).n)
    (he : (seedAt i).extras.size = 0) (hs : SeedRankOK i) :
    OrdinaryCubicIndependent K (seedAt i).n (seedAt i).a (seedAt i).c (seedAt i).b := by
  have hz : seedExtraSpace K i = ⊥ := by
    let : IsEmpty (Fin (seedAt i).extras.size) := ⟨fun j => (Fin.cast he j).elim0⟩
    simp [seedExtraSpace]
  have hr := seed_cubic_of_rank (K := K) i (by omega) hs
  have ht : (seedAt i).target = ordinaryCubicNominal (seedAt i).n (seedAt i).a (seedAt i).c (seedAt i).b := by
    have hsize := seedAt_sizes i
    simp only [seedSizeOK,decide_eq_true_eq] at hsize
    rw [hsize.2.2.2,he,ordinaryCubicNominal,show 1+3*((seedAt i).n-3)=3*(seedAt i).n-8 by omega]
    ac_rfl
  rwa [hz,ht] at hr

end
end BDD.GeneralDegree.CubicAlternative
