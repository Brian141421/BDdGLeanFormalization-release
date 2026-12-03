module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.SeedContainment
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.PacketData.PilotRouting
import Mathlib.Tactic

open Module exteriorPower Set

namespace BDD.GeneralDegree.CubicAlternative

open PacketData PolynomialRank.Families

@[expose] public section

/-- Once the background and all ordinary pieces attain their full nominal
sum, the background can be replaced by any of its actual subspaces. -/
theorem cubic_background_shrink {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {Q Q' : Submodule K (⋀[K]^3 V)} {a c b : ℕ}
    (hn : 6 ≤ finrank K V) (hsub : Q' ≤ Q)
    (h : CubicMixedRank Q a c b (finrank K Q + ordinaryCubicNominal (finrank K V) a c b)) :
    CubicMixedRank Q' a c b (finrank K Q' + ordinaryCubicNominal (finrank K V) a c b) := by
  obtain ⟨v,hv,hr⟩ := h
  let S := ⨆ s : Slot (CubicPiece.count a c b), s.1.space (Submodule.span K (range (v s)))
  have hS := cubicMixed_finrank_le (⊥ : Submodule K (⋀[K]^3 V)) hn v hv
  rw [bot_sup_eq,finrank_bot,zero_add] at hS
  change finrank K S ≤ ordinaryCubicNominal (finrank K V) a c b at hS
  change _ ≤ finrank K ↥(Q ⊔ S) at hr
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq Q S
  have hdim : finrank K S = ordinaryCubicNominal (finrank K V) a c b := by omega
  have hzero : finrank K ↥(Q ⊓ S) = 0 := by omega
  have hd : Disjoint Q S := disjoint_iff.mpr (Submodule.finrank_eq_zero.mp hzero)
  have hsum' := Submodule.finrank_sup_add_finrank_inf_eq Q' S
  rw [(hd.mono_left hsub).eq_bot,finrank_bot,add_zero,hdim] at hsum'
  exact ⟨v,hv,hsum'.ge⟩

set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

def reverse3Triple (t : ℕ × ℕ × ℕ) : Bool :=
  let (x,y,z) := t
  decide (z = 7 ∨ (z = 6 ∧ x % 2 = 0 ∧ y = x+1))

/-- The size-three reverse support in the ordered first eight axes. A
triple contains the last axis or consists of one ordered pair and axis 6. -/
def reverse3SeedSelected : Finset (Fin (seedAt 52).extras.size) :=
  Finset.univ.filter fun i => reverse3Triple (seedAt 52).extras[i.val]!

/-- The filtered archived cube gives precisely the indicated 24 ordered triples. -/
theorem reverse3_seed_support_exact :
    ((seedAt 52).extras.toList.filter reverse3Triple) =
      (List.range 8).flatMap (fun x => (List.range 8).flatMap (fun y =>
        (List.range 8).filterMap fun z =>
          if x < y ∧ y < z ∧ reverse3Triple (x,y,z) = true then some (x,y,z) else none)) := by
  decide +kernel

private theorem reverse3_extras_nodup : (seedAt 52).extras.toList.Nodup := by decide +kernel

private theorem seed52Row_injective : Function.Injective
    (fun j : Fin (seedAt 52).extras.size =>
      checkedExtraRow (seedAt 52) j (seedAt_extras 52)) := by
  intro i j h
  apply Fin.ext
  have hi := checkedExtraRow_coords (seedAt 52) i (seedAt_extras 52)
  have hj := checkedExtraRow_coords (seedAt 52) j (seedAt_extras 52)
  change checkedExtraRow (seedAt 52) i (seedAt_extras 52) =
    checkedExtraRow (seedAt 52) j (seedAt_extras 52) at h
  have he : (seedAt 52).extras[i.val]! = (seedAt 52).extras[j.val]! := by rw [hi,hj,h]
  rw [getElem!_pos (seedAt 52).extras i.val i.isLt,getElem!_pos (seedAt 52).extras j.val j.isLt] at he
  have hi' : i.val < (seedAt 52).extras.toList.length := by simp
  have hj' : j.val < (seedAt 52).extras.toList.length := by simp
  exact (reverse3_extras_nodup.getElem_inj_iff (hi := hi') (hj := hj')).mp (by simpa using he)

noncomputable def reverse3SeedSpace (K : Type*) [Field K] :
    Submodule K (⋀[K]^3 (Fin (seedAt 52).n → K)) :=
  Submodule.span K (range fun j : reverse3SeedSelected =>
    ((Pi.basisFun K (Fin (seedAt 52).n)).exteriorPower 3)
      (rowSupport (checkedExtraRow (seedAt 52) j.val (seedAt_extras 52))))

theorem reverse3SeedSpace_le (K : Type*) [Field K] : reverse3SeedSpace K ≤ seedExtraSpace K 52 := by
  apply Submodule.span_mono
  rintro _ ⟨j,rfl⟩
  exact ⟨j.val,rfl⟩

theorem reverse3SeedSpace_rank (K : Type*) [Field K] : finrank K (reverse3SeedSpace K) = 24 := by
  let B := (Pi.basisFun K (Fin (seedAt 52).n)).exteriorPower 3
  have hi := ((rowEquiv (seedAt 52)).injective.comp seed52Row_injective).comp
    (Subtype.val_injective (p := fun j => j ∈ reverse3SeedSelected))
  have h := finrank_span_eq_card (B.linearIndependent.comp _ hi)
  change finrank K (reverse3SeedSpace K) = _ at h
  exact h.trans (by rw [Fintype.card_coe]; decide +kernel)

theorem seed52Extra_rank (K : Type*) [Field K] : finrank K (seedExtraSpace K 52) = 56 := by
  let B := (Pi.basisFun K (Fin (seedAt 52).n)).exteriorPower 3
  have hi := (rowEquiv (seedAt 52)).injective.comp seed52Row_injective
  have h := finrank_span_eq_card (B.linearIndependent.comp _ hi)
  change finrank K (seedExtraSpace K 52) = _ at h
  exact h.trans ((Fintype.card_fin _).trans (by decide +kernel))

/-- The full cube at seed 52 gives the actual 24-dimensional reverse
coordinate background of source 8710 by independent subspace replacement. -/
theorem plan8710 {K : Type*} [Field K] [CharZero K] (hs : SeedRankOK (52 : Fin 54)) :
    CubicMixedRank (reverse3SeedSpace K) allPlans[81]!.spec.a allPlans[81]!.spec.c
      allPlans[81]!.spec.b allPlans[81]!.spec.nominal := by
  have hd : finrank K (Fin (seedAt 52).n → K) = 41 := (ExteriorSquare.finrank_coord _ _).trans (by decide +kernel)
  have h := seed_cubic_of_rank (K := K) 52 (by decide +kernel) hs
  have hp : CubicMixedRank (seedExtraSpace K 52) 72 1 535
      (finrank K (seedExtraSpace K 52) +
        ordinaryCubicNominal (finrank K (Fin (seedAt 52).n → K)) 72 1 535) := by
    rw [seed52Extra_rank,hd]
    exact h
  have hres := cubic_background_shrink (by omega) (reverse3SeedSpace_le K) hp
  rw [reverse3SeedSpace_rank,hd] at hres
  exact hres

end
end BDD.GeneralDegree.CubicAlternative
