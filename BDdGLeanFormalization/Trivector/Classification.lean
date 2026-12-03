module

public import BDdGLeanFormalization.Trivector.BStep
public import BDdGLeanFormalization.Trivector.ExceptionSeven

/-! # The all-dimension rank profile and its remaining witness obligations -/

open Module
open scoped DirectSum

namespace Trivector

@[expose] public section

variable {K : Type*} [Field K]

def expectedRank (n r : ℕ) : ℕ :=
  if n=7 ∧ r=3 then 34
  else if n=9 ∧ r=4 then 74
  else min (r*D n) (M n)

/-- The finite ordinary checkpoints. Exact exceptional ranks are treated
separately from the successful neighboring orders. -/
def OrdinaryCheckpoints (K : Type*) [Field K] (n : ℕ) : Prop :=
  if n=7 then 26 ≤ fullGenericRank K 7 2 ∧ 35 ≤ fullGenericRank K 7 4
  else if n=9 then 57 ≤ fullGenericRank K 9 3 ∧ 84 ≤ fullGenericRank K 9 5
  else (M n/D n)*D n ≤ fullGenericRank K n (M n/D n) ∧
    M n ≤ fullGenericRank K n ((M n+D n-1)/D n)

theorem rank_seven_profile (he : fullGenericRank K 7 3 = 34)
    (hlo : 26 ≤ fullGenericRank K 7 2) (hhi : 35 ≤ fullGenericRank K 7 4) (r : ℕ) :
    fullGenericRank K 7 r = expectedRank 7 r := by
  have hD : D 7 = 13 := by decide
  have hM : M 7 = 35 := by decide
  obtain h | h : r = 3 ∨ r ≠ 3 := em _
  · subst r
    exact he
  simp only [expectedRank, true_and, ite_eq_right h, show 7 ≠ 9 by decide, false_and, ite_false,
    hD,hM]
  have hu := rank_profile_upper (K := K) (n := 7) (by decide) r
  rw [hD,hM] at hu
  refine hu.antisymm ?_
  by_cases hr : r ≤ 2
  · have hg := rank_profile_growth (K := K) (n := 7) (by decide) hr
    rw [hD] at hg
    omega
  · have hg := rank_profile_monotone (K := K) 7 (show 4 ≤ r by omega)
    omega

theorem rank_nine_profile (he : fullGenericRank K 9 4 = 74)
    (hlo : 57 ≤ fullGenericRank K 9 3) (hhi : 84 ≤ fullGenericRank K 9 5) (r : ℕ) :
    fullGenericRank K 9 r = expectedRank 9 r := by
  have hD : D 9 = 19 := by decide
  have hM : M 9 = 84 := by decide
  obtain h | h : r = 4 ∨ r ≠ 4 := em _
  · subst r
    exact he
  simp only [expectedRank, true_and, ite_eq_right h, show 9 ≠ 7 by decide, false_and, ite_false,
    hD,hM]
  have hu := rank_profile_upper (K := K) (n := 9) (by decide) r
  rw [hD,hM] at hu
  refine hu.antisymm ?_
  by_cases hr : r ≤ 3
  · have hg := rank_profile_growth (K := K) (n := 9) (by decide) hr
    rw [hD] at hg
    omega
  · have hg := rank_profile_monotone (K := K) 9 (show 5 ≤ r by omega)
    omega

/-- Tangents to disjoint coordinate three-planes are independent in degree three. -/
theorem rank_disjoint_coordinate_blocks {n r : ℕ} (hn : 3 ≤ n)
    (v : Fin r → Frame K (Fin n)) (J : Fin r → Set (Fin n))
    (hJ : Pairwise (fun i j => Disjoint (J i) (J j)))
    (hv : ∀ i, Submodule.span K (Set.range (v i)) =
      exteriorPower.coordinateSpan (Pi.basisFun K (Fin n)) (J i))
    (hd : ∀ i, finrank K ↥(Submodule.span K (Set.range (v i))) = 3) :
    (frameMatrix v).rank = r*D n := by
  classical
  let b := Pi.basisFun K (Fin n)
  let C (i : Fin r) := exteriorPower.wedgePiece (Submodule.span K (Set.range (v i))) 2
  let P (i : Fin r) : Set (Set.powersetCard (Fin n) 3) :=
    {s | 2 ≤ exteriorPower.supportCount s.val (J i)}
  have hC (i : Fin r) : C i = exteriorPower.coordinateSpan (b.exteriorPower 3) (P i) := by
    change exteriorPower.wedgePiece (Submodule.span K (Set.range (v i))) 2 = _
    rw [hv i, exteriorPower.wedgePiece, exteriorPower.graded_supportFiltration_coordinateSpan]
  have hp : Pairwise (fun i j => Disjoint (P i) (P j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro s hi hj
    let F (k : Fin r) := @Finset.filter _ (fun l => l ∈ J k) (Classical.decPred _) s.val
    have hdis : Disjoint (F i) (F j) := by
      apply Finset.disjoint_left.mpr
      intro l hi' hj'
      exact Set.disjoint_left.mp (hJ hij) (Finset.mem_filter.mp hi').2 (Finset.mem_filter.mp hj').2
    have hcap : (F i ∪ F j).card ≤ s.val.card :=
      Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    rw [Finset.card_union_of_disjoint hdis, s.property] at hcap
    change 2 ≤ (F i).card at hi
    change 2 ≤ (F j).card at hj
    omega
  have hind : iSupIndep C := by
    intro i
    have hdis : Disjoint (C i) (exteriorPower.coordinateSpan (b.exteriorPower 3) (P i)ᶜ) := by
      rw [hC]
      exact coordinateSpan_disjoint _ _ disjoint_compl_right
    refine hdis.mono_right (iSup_le fun j => iSup_le fun hij => ?_)
    rw [hC]
    apply (exteriorPower.coordinateSpan_le _).mpr
    intro s hs
    exact exteriorPower.basis_mem_coordinateSpan _ (show s ∉ P i from fun h =>
      Set.disjoint_left.mp (hp hij) hs h)
  have hout (i : Fin r) : finrank K (C i) = D n := by
    change finrank K (exteriorPower.wedgePiece _ 2) = _
    rw [exteriorPower.finrank_tangent _ (hd i), Module.finrank_pi, Fintype.card_fin]
    unfold D
    omega
  rw [rank_frameMatrix]
  change finrank K ↥(⨆ i, C i) = _
  rw [Submodule.iSup_eq_range_dfinsupp_lsum,
    LinearMap.finrank_range_of_inj hind.dfinsupp_lsum_injective]
  change finrank K (⨁ i, C i) = _
  let _ (i : Fin r) : Module.Free K (C i) := Module.Free.of_basis (Basis.ofVectorSpace K (C i))
  rw [Module.finrank_directSum]
  simp [hout]

/-- A family of disjoint blocks of three standard basis vectors supplies its
full nominal rank. -/
theorem rank_injected_coordinate_frames {n r : ℕ} (hn : 3 ≤ n) (e : Fin r × Fin 3 ↪ Fin n) :
    (frameMatrix (fun i j => Pi.basisFun K (Fin n) (e (i,j)))).rank = r*D n := by
  let v : Fin r → Frame K (Fin n) := fun i j => Pi.basisFun K (Fin n) (e (i,j))
  let J (i : Fin r) : Set (Fin n) := Set.range fun j : Fin 3 => e (i,j)
  have hJ : Pairwise (fun i j => Disjoint (J i) (J j)) := by
    intro i j h
    apply Set.disjoint_left.mpr
    rintro _ ⟨a,rfl⟩ ⟨b,hb⟩
    exact h (congrArg Prod.fst (e.injective hb).symm)
  have hv (i : Fin r) : Submodule.span K (Set.range (v i)) =
      exteriorPower.coordinateSpan (Pi.basisFun K (Fin n)) (J i) := by
    rw [exteriorPower.coordinateSpan, ← Set.range_comp]
    rfl
  have hd (i : Fin r) : finrank K ↥(Submodule.span K (Set.range (v i))) = 3 := by
    have hi : LinearIndependent K (v i) :=
      (Pi.basisFun K (Fin n)).linearIndependent.comp _ (fun _ _ h => congrArg Prod.snd (e.injective h))
    rw [finrank_span_eq_card hi, Fintype.card_fin]
  exact rank_disjoint_coordinate_blocks hn v J hJ hv hd

theorem seven_lower_neighbor : 26 ≤ fullGenericRank K 7 2 := by
  let e : Fin 2 × Fin 3 ↪ Fin 7 := finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb (by decide))
  have h := rank_le_fullGenericRank (fun i j => Pi.basisFun K (Fin 7) (e (i,j)))
  rw [rank_injected_coordinate_frames (by decide) e] at h
  exact h

theorem nine_lower_neighbor : 57 ≤ fullGenericRank K 9 3 := by
  let e : Fin 3 × Fin 3 ↪ Fin 9 := finProdFinEquiv.toEmbedding
  have h := rank_le_fullGenericRank (fun i j => Pi.basisFun K (Fin 9) (e (i,j)))
  rw [rank_injected_coordinate_frames (by decide) e] at h
  exact h

/-- The two complementary coordinate three-planes in dimension six fill
the whole exterior cube. -/
theorem checkpoint_six_symbolic : OrdinaryCheckpoints K 6 := by
  classical
  let b := Pi.basisFun K (Fin 6)
  let A : Set (Fin 6) := {j | j.val < 3}
  let B := Aᶜ
  let E : Fin 3 ≃ A :=
    ⟨fun i => ⟨⟨i.val,by have := i.isLt; omega⟩,i.isLt⟩,
      fun i => ⟨i.val.val,i.property⟩, fun _ => rfl, fun _ => rfl⟩
  let E' : Fin 3 ≃ B :=
    ⟨fun i => ⟨⟨i.val+3,by have := i.isLt; omega⟩,by
      change ¬i.val+3<3; omega⟩,
      fun i => ⟨i.val.val-3,by have := i.val.isLt; omega⟩,
      fun i => Fin.ext (by simp), fun i => Subtype.ext (Fin.ext (by
        have hi : ¬i.val.val < 3 := i.property
        change i.val.val-3+3=i.val.val
        omega))⟩
  let v : Fin 2 → Frame K (Fin 6) := ![fun i => b (E i).val, fun i => b (E' i).val]
  have hA : Submodule.span K (Set.range (v 0)) = exteriorPower.coordinateSpan b A := by
    unfold exteriorPower.coordinateSpan
    congr 1
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨(E i).val,(E i).property,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨E.symm ⟨i,hi⟩,congrArg (fun a : A => b a.val) (Equiv.apply_symm_apply E ⟨i,hi⟩)⟩
  have hB : Submodule.span K (Set.range (v 1)) = exteriorPower.coordinateSpan b B := by
    unfold exteriorPower.coordinateSpan
    congr 1
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨(E' i).val,(E' i).property,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨E'.symm ⟨i,hi⟩,congrArg (fun a : B => b a.val) (Equiv.apply_symm_apply E' ⟨i,hi⟩)⟩
  have hT : tangentSpan v = ⊤ := by
    apply eq_top_iff.mpr
    rw [← (b.exteriorPower 3).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨s,rfl⟩
    have he : exteriorPower.supportCount s.val A + exteriorPower.supportCount s.val B = 3 := by
      rw [exteriorPower.supportCount, exteriorPower.supportCount]
      let p : Fin 6 → Prop := fun i => i ∈ A
      have he : @Finset.filter (Fin 6) (fun i => i ∈ B) (Classical.decPred _) s.val =
          @Finset.filter (Fin 6) (fun i => ¬p i) (Classical.decPred _) s.val := by
        ext i
        simp only [Finset.mem_filter, B, Set.mem_compl_iff, p]
      rw [he]
      have hh := @Finset.card_filter_add_card_filter_not (Fin 6) s.val p
        (Classical.decPred _) (Classical.decPred _)
      exact hh.trans s.property
    rcases (show 2 ≤ exteriorPower.supportCount s.val A ∨
        2 ≤ exteriorPower.supportCount s.val B by omega) with ha | hb
    · refine (le_iSup (fun i => exteriorPower.wedgePiece (Submodule.span K (Set.range (v i))) 2) 0) ?_
      rw [hA, exteriorPower.wedgePiece, exteriorPower.graded_supportFiltration_coordinateSpan]
      exact exteriorPower.basis_mem_coordinateSpan _ ha
    · refine (le_iSup (fun i => exteriorPower.wedgePiece (Submodule.span K (Set.range (v i))) 2) 1) ?_
      rw [hB, exteriorPower.wedgePiece, exteriorPower.graded_supportFiltration_coordinateSpan]
      exact exteriorPower.basis_mem_coordinateSpan _ hb
  have hv := rank_le_fullGenericRank v
  rw [rank_frameMatrix, hT, finrank_top, exteriorPower.finrank_eq, Module.finrank_pi,
    Fintype.card_fin] at hv
  exact ⟨hv,hv⟩

/-- Strong induction from the ordinary finite range and the established F ranks. -/
theorem classification_of_mixed [Infinite K]
    (bases : ∀ n, 6 ≤ n → n ≤ 43 → OrdinaryCheckpoints K n)
    (exception7 : fullGenericRank K 7 3 = 34) (exception9 : fullGenericRank K 9 4 = 74)
    (mixed : ∀ n, 44 ≤ n → ∀ e, F K n e) :
    ∀ n r, 6 ≤ n → fullGenericRank K n r = expectedRank n r := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro r hn
    by_cases h7 : n=7
    · subst n
      have hb := bases 7 (by decide) (by decide)
      exact rank_seven_profile exception7 hb.1 hb.2 r
    by_cases h9 : n=9
    · subst n
      have hb : 57 ≤ fullGenericRank K 9 3 ∧ 84 ≤ fullGenericRank K 9 5 :=
        bases 9 (by decide) (by decide)
      exact rank_nine_profile exception9 hb.1 hb.2 r
    rw [expectedRank, ite_eq_right (fun h => h7 h.1), ite_eq_right (fun h => h9 h.1)]
    by_cases hb : n ≤ 43
    · obtain ⟨hl,hh⟩ := (show _ ∧ _ from by simpa [OrdinaryCheckpoints,h7,h9] using bases n hn hb)
      exact ordinary_profile_of_critical (by omega) hl hh r
    · have hchild (s : ℕ) : fullGenericRank K (n-27) s = min (s*D (n-27)) (M (n-27)) := by
        have he := ih (n-27) (by omega) s (by omega)
        rwa [expectedRank, ite_eq_right (fun h => by omega), ite_eq_right (fun h => by omega)] at he
      obtain ⟨hl,hh⟩ := ordinary_step (by omega : 44 ≤ n) hchild (mixed n (by omega))
      exact ordinary_profile_of_critical (by omega)
        (by simpa [(critical_floor (n := n) (by omega)).1] using hl)
        (by simpa [critical_ceiling (n := n) (by omega)] using hh) r

/-- The preferred finite plan, using the proved two-block, F and ordinary steps. -/
theorem classification_of_rectangular_extension [Infinite K]
    (rect : ∀ d, 4 ≤ d → d ≤ 7 → Rect K d)
    (b54 : B K 54)
    (fBases : ∀ n, 31 ≤ n → n ≤ 57 → ∀ e, F K n e)
    (ordinaryBases : ∀ n, 6 ≤ n → n ≤ 43 → OrdinaryCheckpoints K n)
    (exception7 : fullGenericRank K 7 3 = 34) (exception9 : fullGenericRank K 9 4 = 74) :
    ∀ n r, 6 ≤ n → fullGenericRank K n r = expectedRank n r := by
  have hm := (mixed_coverage rect b54 fBases
    (fun _ _ hn _ _ => b_step hn) (fun _ e hn => f_step hn e)).2
  exact classification_of_mixed ordinaryBases exception7 exception9 (fun n hn => hm n (by omega))

end

end Trivector
