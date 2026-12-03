module

public import BDdGLeanFormalization.GeneralDegree.SmallBlocks.TemplateTransport
public import BDdGLeanFormalization.GeneralDegree.CommonLineRight
import Mathlib.Tactic

/-! # The exact common-line limit and its right cubic rank -/

open Module exteriorPower exteriorPower.Hyperplane ExteriorSquare Set
namespace BDD.GeneralDegree.SmallBlocks

open UnitTransfer

@[expose] public section

variable (K : Type*) [Field K]

def limitPlace {m n : ℕ} (_hm : m ≤ n) : Coord K (m+1) →ₗ[K] Coord K n × K :=
  ((includeCoordinates K m n).comp (LinearMap.pi fun j : Fin m => LinearMap.proj j.succ)).prod
    (LinearMap.proj 0)

theorem limitPlace_injective {m n : ℕ} (hm : m ≤ n) : Function.Injective (limitPlace K hm) := by
  intro x y h
  have hf := includeCoordinates_injective K hm (congrArg Prod.fst h)
  have hs := congrArg Prod.snd h
  funext i
  refine Fin.cases hs (fun j => congrFun hf j) i

theorem includeCoordinates_axis {m n : ℕ} (hm : m ≤ n) (i : Fin m) :
    includeCoordinates K m n (axis K i) = axis K (i.castLE hm) := by
  funext j
  by_cases hj : j.val < m
  · simp only [includeCoordinates, LinearMap.pi_apply, dite_eq_left hj, LinearMap.proj_apply, axis, Pi.single_apply]
    split_ifs with hh hh' hh'
    · rfl
    · exfalso
      exact hh' (Fin.ext (congrArg (Fin.val : Fin m → ℕ) hh))
    · exfalso
      exact hh (Fin.ext (congrArg (Fin.val : Fin n → ℕ) hh'))
    · rfl
  · have hj' : i.castLE hm ≠ j := by
      intro he
      exact hj ((Fin.ext_iff.mp he) ▸ i.isLt)
    simp [includeCoordinates, hj, axis, Ne.symm hj']

theorem limitPlace_axis_zero {m n : ℕ} (hm : m ≤ n) :
    limitPlace K hm (axis K 0) = (0,1) := by
  apply Prod.ext
  · change includeCoordinates K m n (fun j : Fin m => axis K 0 j.succ) = 0
    have he : (fun j : Fin m => axis K 0 j.succ) = 0 := by
      funext j
      simp [axis,Fin.succ_ne_zero]
    rw [he,map_zero]
  · simp [limitPlace,axis]

theorem limitPlace_axis_succ {m n : ℕ} (hm : m ≤ n) (i : Fin m) :
    limitPlace K hm (axis K i.succ) = (axis K (i.castLE hm),0) := by
  apply Prod.ext
  · change includeCoordinates K m n (fun j : Fin m => axis K i.succ j.succ) = _
    have he : (fun j : Fin m => axis K i.succ j.succ) = axis K i := by
      funext j
      simp [axis,Pi.single_apply,Fin.succ_inj]
    rw [he,includeCoordinates_axis K hm i]
  · simp [limitPlace,axis,Ne.symm (Fin.succ_ne_zero i)]

def pairIndex {m : ℕ} (i : Fin m) (j : Fin 2) : Fin (2*m) :=
  ⟨2*i.val+j.val, by have := i.isLt; have := j.isLt; omega⟩

theorem pairIndex_injective {m : ℕ} :
    Function.Injective (fun z : Fin m × Fin 2 => pairIndex z.1 z.2) := by
  rintro ⟨i,j⟩ ⟨i',j'⟩ he
  have h := Fin.ext_iff.mp he
  change 2*i.val+j.val = 2*i'.val+j'.val at h
  have := j.isLt
  have := j'.isLt
  apply Prod.ext
  · exact Fin.ext (show i.val = i'.val by omega)
  · exact Fin.ext (show j.val = j'.val by omega)

def pairEmbedding {m n : ℕ} (hm : 2*m ≤ n) (i : Fin m) : Fin 2 ↪ Fin n :=
  ⟨fun j => (pairIndex i j).castLE hm, by
    intro j j' he
    have hh : pairIndex i j = pairIndex i j' := Fin.ext (congrArg (Fin.val : Fin n → ℕ) he)
    exact congrArg Prod.snd (pairIndex_injective (a₁ := (i,j)) (a₂ := (i,j')) hh)⟩

def pairSupport {m n : ℕ} (hm : 2*m ≤ n) (i : Fin m) : Finset (Fin n) :=
  Finset.univ.map (pairEmbedding hm i)

noncomputable def limitPlane {m n : ℕ} (hm : 2*m ≤ n) (i : Fin m) : Submodule K (Coord K n) :=
  coordinateSpan (Pi.basisFun K _) (pairSupport hm i : Set (Fin n))

theorem limitPlane_rank {m n : ℕ} (hm : 2*m ≤ n) (i : Fin m) :
    finrank K (limitPlane K hm i) = 2 := by
  rw [limitPlane,finrank_coordinateSpan_finset]
  simp [pairSupport]

theorem limit_right_rank {m n : ℕ} (hm : 2*m ≤ n) :
    finrank K ↥(⨆ i, wedgePiece (limitPlane K hm i) 2) = m*(n-2) := by
  have hd : Pairwise fun i j => Disjoint (pairSupport hm i : Set (Fin n)) (pairSupport hm j : Set (Fin n)) := by
    intro i j hij
    refine Set.disjoint_left.mpr ?_
    intro z hz hz'
    change z ∈ Finset.univ.map (pairEmbedding hm i) at hz
    obtain ⟨a,_,ha⟩ := Finset.mem_map.mp hz
    change z ∈ Finset.univ.map (pairEmbedding hm j) at hz'
    obtain ⟨b,_,hb⟩ := Finset.mem_map.mp hz'
    have he : pairIndex i a = pairIndex j b := Fin.ext (congrArg (Fin.val : Fin n → ℕ) (ha.trans hb.symm))
    exact hij (congrArg Prod.fst (pairIndex_injective (a₁ := (i,a)) (a₂ := (j,b)) he))
  have hr := (commonFactor_plane_piece_ranks (Pi.basisFun K (Fin n)) (pairSupport hm)
    (fun i => by simp [pairSupport]) hd).1
  change finrank K ↥(⨆ i, wedgePiece (limitPlane K hm i) 2) =
    Fintype.card (Fin m)*(finrank K (Coord K n)-2) at hr
  rwa [finrank_coord,Fintype.card_fin] at hr

theorem limitPlane_span {m n : ℕ} (hm : 2*m ≤ n) (i : Fin m) :
    limitPlane K hm i = Submodule.span K (range fun j : Fin 2 => axis K ((pairIndex i j).castLE hm)) := by
  unfold limitPlane coordinateSpan
  congr 1
  ext x
  constructor
  · rintro ⟨j,hj,rfl⟩
    change j ∈ Finset.univ.map (pairEmbedding hm i) at hj
    obtain ⟨l,_,rfl⟩ := Finset.mem_map.mp hj
    exact ⟨l,by simp [axis, pairEmbedding, Pi.basisFun_apply]⟩
  · rintro ⟨j,rfl⟩
    exact ⟨pairEmbedding hm i j,Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩,
      by simp [axis, pairEmbedding, Pi.basisFun_apply]⟩

theorem zeroPlane_outside {m n : ℕ} (hm : 2*m ≤ n) (i : Fin m) :
    Submodule.span K (range (fun j : Fin 3 => limitPlace K hm
      (![axis K 0,axis K (pairIndex i 0).succ,axis K (pairIndex i 1).succ] j))) =
        outside (limitPlane K hm i) 0 := by
  rw [outside,limitPlane_span,Submodule.map_span,← range_comp]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    fin_cases j
    · change limitPlace K hm (axis K 0) ∈ _
      rw [limitPlace_axis_zero]
      exact (le_sup_right : _ ≤ (_ ⊔ _ : Submodule K (Coord K n × K))) (Submodule.mem_span_singleton_self _)
    · change limitPlace K hm (axis K (pairIndex i 0).succ) ∈ _
      rw [limitPlace_axis_succ]
      exact (le_sup_left : _ ≤ (_ ⊔ _ : Submodule K (Coord K n × K))) (Submodule.subset_span ⟨0,rfl⟩)
    · change limitPlace K hm (axis K (pairIndex i 1).succ) ∈ _
      rw [limitPlace_axis_succ]
      exact (le_sup_left : _ ≤ (_ ⊔ _ : Submodule K (Coord K n × K))) (Submodule.subset_span ⟨1,rfl⟩)
  · apply sup_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      fin_cases j
      · exact Submodule.subset_span ⟨1,limitPlace_axis_succ K hm (pairIndex i 0)⟩
      · exact Submodule.subset_span ⟨2,limitPlace_axis_succ K hm (pairIndex i 1)⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨⟩
      exact Submodule.subset_span ⟨0,limitPlace_axis_zero K hm⟩

theorem zeroWedges_product {m n : ℕ} (hm : 2*m ≤ n) :
    (⨆ i : Fin m, wedgePiece (outside (limitPlane K hm i) 0) 3) =
      ((⊥ : Submodule K (⋀[K]^4 (Coord K n))).prod
        (⨆ i, wedgePiece (limitPlane K hm i) 2)).map (join 3) := by
  have he (i : Fin m) := ordinary_outside_cone_template 2 (limitPlane K hm i)
    (show finrank K (limitPlane K hm i) < 2+1 from by rw [limitPlane_rank]; decide)
  simp_rw [he, ← Submodule.map_iSup, iSup_prod_eq]
  congr 2
  exact iSup_eq_bot.mpr fun _ => rfl

end
end BDD.GeneralDegree.SmallBlocks
