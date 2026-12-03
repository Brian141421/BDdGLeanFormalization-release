module

public import BDdGLeanFormalization.GeneralDegree.Multiway.SeedRanks
import Mathlib.Tactic

/-! The repeated tangent supports of the forward seed. -/

open Module exteriorPower Set

namespace BDD.GeneralDegree.Multiway

@[expose] public section

/-- Pairs of coordinate axes coming from different ordered planes. -/
def CrossPair (s : ℕ) := {S : powersetCard (Ax s) 2 // ∀ i, S.val ≠ pairAxes i}

instance (s : ℕ) : Fintype (CrossPair s) := by
  unfold CrossPair
  infer_instance

private def radialSupport {s : ℕ} (i : Fin s) : powersetCard (Ax s) 2 :=
  ⟨pairAxes i, card_pairAxes i⟩

private theorem radialSupport_injective (s : ℕ) :
    Function.Injective (radialSupport (s := s)) := by
  intro i j h
  have hx : pairAxis i 0 ∈ pairAxes i := Finset.mem_map.mpr ⟨0,Finset.mem_univ _,rfl⟩
  have he : pairAxes i = pairAxes j := congrArg Subtype.val h
  have hx' : pairAxis i 0 ∈ pairAxes j := he ▸ hx
  exact ((mem_pairAxes _ _).mp hx).symm.trans ((mem_pairAxes _ _).mp hx')

/-- The number of independent repeated supports equals the tangent loss. -/
theorem card_crossPair (s : ℕ) : Fintype.card (CrossPair s) = loss s := by
  classical
  let r (S : powersetCard (Ax s) 2) := S ∈ Set.range (radialSupport (s := s))
  have he : Nonempty (CrossPair s ≃ {S // ¬ r S}) := ⟨Equiv.subtypeEquivRight (by
    intro S
    unfold r radialSupport
    constructor
    · rintro h ⟨i,hi⟩
      exact h i (congrArg Subtype.val hi).symm
    · intro h i hi
      apply h
      exact ⟨i,Subtype.ext hi.symm⟩)⟩
  have hR : Fintype.card {S // r S} = s := by
    exact (Fintype.card_congr (Equiv.ofInjective _ (radialSupport_injective s))).symm.trans
      (Fintype.card_fin _)
  rw [Fintype.card_congr he.some, Fintype.card_subtype_compl, hR,
    ← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.card_fin]
  have h := seed_budget s
  unfold loss at *
  cases s with
  | zero => decide
  | succ n =>
    have h' : (n+1)* (2*((n+1)*2-2)+1) = 2*(2*(n+1)*n)+(n+1) := by
      rw [show (n+1)*2-2 = n*2 by omega]
      ring
    change ((n+1)*2).choose 2+2*(n+1)*((n+1)-1) = _ at h
    rw [h',Nat.add_sub_cancel] at h
    rw [Nat.add_sub_cancel]
    omega

/-- Membership in precisely two distinct forward tangent supports, with
the indices recovered from the two occupied pair blocks. -/
theorem crossPair_incidence {s : ℕ} (S : CrossPair s) :
    ∃ i j : Fin s, i ≠ j ∧
      ∀ r : Fin s, 1 ≤ (S.val.val ∩ pairAxes r).card ↔ r = i ∨ r = j := by
  obtain ⟨x,y,hxy,hS⟩ := Finset.card_eq_two.mp (Set.powersetCard.card_eq S.val)
  let i := (finProdFinEquiv.symm x).1
  let j := (finProdFinEquiv.symm y).1
  have xi := (mem_pairAxes i x).mpr rfl
  have yj := (mem_pairAxes j y).mpr rfl
  have hij : i ≠ j := by
    intro h
    apply S.prop i
    have hle : S.val.val ⊆ pairAxes i := by
      rw [hS]
      simp [Finset.insert_subset_iff,xi, h ▸ yj]
    exact Finset.eq_of_subset_of_card_le hle (by
      rw [card_pairAxes,Set.powersetCard.card_eq])
  refine ⟨i,j,hij,fun r => ?_⟩
  rw [hS]
  constructor
  · intro hr
    obtain ⟨a,ha⟩ := Finset.card_pos.mp hr
    obtain ⟨ha,hr'⟩ := Finset.mem_inter.mp ha
    rcases Finset.mem_insert.mp ha with (rfl | ha)
    · exact Or.inl ((mem_pairAxes _ _).mp hr').symm
    · obtain rfl := Finset.mem_singleton.mp ha
      exact Or.inr ((mem_pairAxes _ _).mp hr').symm
  · rintro (rfl | rfl)
    · exact Finset.card_pos.mpr ⟨x,Finset.mem_inter.mpr ⟨by simp,xi⟩⟩
    · exact Finset.card_pos.mpr ⟨y,Finset.mem_inter.mpr ⟨by simp,yj⟩⟩

variable (K : Type*) [Field K]

noncomputable def crossVector {s : ℕ} (S : CrossPair s) : ⋀[K]^2 (Ax s → K) :=
  (Pi.basisFun K (Ax s)).exteriorPower 2 S.val

theorem crossVector_incidence {s : ℕ} (S : CrossPair s) :
    ∃ i j : Fin s, i ≠ j ∧
      crossVector K S ∈ wedgePiece (forwardPlanes K i) 1 ∧
      crossVector K S ∈ wedgePiece (forwardPlanes K j) 1 := by
  obtain ⟨i,j,hij,hr⟩ := crossPair_incidence S
  refine ⟨i,j,hij,?_,?_⟩
  · rw [forwardPlanes,wedge_coordinate]
    exact basis_mem_coordinateSpan _ ((hr i).mpr (Or.inl rfl))
  · rw [forwardPlanes,wedge_coordinate]
    exact basis_mem_coordinateSpan _ ((hr j).mpr (Or.inr rfl))

/-- Cross supports are independent even after quotienting by the sum of
the original radial lines. -/
theorem crossVector_independent_mod_radial (s : ℕ) :
    LinearIndependent K (fun S : CrossPair s =>
      (⨆ i : Fin s, powerPiece (forwardPlanes K i) 2).mkQ (crossVector K S)) := by
  let b := (Pi.basisFun K (Ax s)).exteriorPower 2
  have hr : (⨆ i : Fin s, powerPiece (forwardPlanes K i) 2) =
      coordinateSpan b (Set.range (radialSupport (s := s))) := by
    simp_rw [forwardPlanes,powerPiece_coordinateSpan,coordinateSpan_iSup]
    congr 1
    ext S
    simp only [Set.mem_iUnion,Set.mem_ofPred_eq,Set.mem_range]
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨i,Subtype.ext (Finset.eq_of_subset_of_card_le hi (by
        rw [Set.powersetCard.card_eq,card_pairAxes])).symm⟩
    · rintro ⟨i,rfl⟩
      exact ⟨i, Set.Subset.rfl⟩
  rw [hr,linearIndependent_iff']
  intro T a h i hi
  have hz : (∑ j ∈ T, a j • crossVector K j) ∈ coordinateSpan b (Set.range radialSupport) := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum]
    simpa only [map_smul] using h
  have hf : b.repr (∑ j ∈ T, a j • crossVector K j) i.val = 0 := by
    by_contra hn
    obtain ⟨j,hj⟩ := (b.mem_span_image.mp hz) (Finsupp.mem_support_iff.mpr hn)
    exact i.prop j (congrArg Subtype.val hj).symm
  change b.repr (∑ j ∈ T, a j • b j.val) i.val = 0 at hf
  rw [map_sum] at hf
  change Finsupp.lapply (R := K) i.val (∑ j ∈ T, b.repr (a j • b j.val)) = 0 at hf
  rw [map_sum] at hf
  have hf' : (∑ j ∈ T, if j.val.val = i.val.val then a j else 0) = 0 := by
    simpa [Basis.repr_self,Finsupp.single_apply,Subtype.ext_iff] using hf
  rw [Finset.sum_eq_single i] at hf'
  · simpa using hf'
  · intro j _ hj
    exact ite_eq_right (fun h => hj (Subtype.ext (Subtype.ext h)))
  · exact fun hn => (hn hi).elim

end
end BDD.GeneralDegree.Multiway
