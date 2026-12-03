module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.PackedSquares
public import BDdGLeanFormalization.GeneralDegree.FixedRectangular.GroupedPacking
import Mathlib.Tactic

namespace BDD.GeneralDegree.CubicAlternative

open FixedRectangular

@[expose] public section

abbrev FirstLayer (bs : List BlockMultiplicity) (A : Fin bs.length → ℕ) := Σ i, Fin (A i)
abbrev SecondLayer (bs : List BlockMultiplicity) (A : Fin bs.length → ℕ) :=
  Σ i, Fin ((bs.get i).count - A i)

/-- Reassemble the original copies at each list position. -/
def layerSlots {bs : List BlockMultiplicity} (A : Fin bs.length → ℕ)
    (h : ∀ i, A i ≤ (bs.get i).count) : FirstLayer bs A ⊕ SecondLayer bs A ≃ BlockSlots bs :=
  (Equiv.sigmaSumDistrib (fun i => Fin (A i)) (fun i => Fin ((bs.get i).count-A i))).symm.trans (Equiv.sigmaCongrRight fun i =>
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (h i))))

theorem layerSlots_left_label {bs : List BlockMultiplicity} (A : Fin bs.length → ℕ)
    (h : ∀ i, A i ≤ (bs.get i).count) (i : FirstLayer bs A) :
    (layerSlots A h (.inl i)).1 = i.1 := rfl

theorem layerSlots_right_label {bs : List BlockMultiplicity} (A : Fin bs.length → ℕ)
    (h : ∀ i, A i ≤ (bs.get i).count) (i : SecondLayer bs A) :
    (layerSlots A h (.inr i)).1 = i.1 := rfl

/-- Each layer's costs are taken from the original zip, with no regrouping. -/
theorem checked_square_allocation {n : ℕ} {bs : List BlockMultiplicity} {xs : List ℕ}
    (hc : checkSquarePacking n bs xs = true) :
    ∃ hlen : xs.length = bs.length,
      let A (i : Fin bs.length) := xs.get (Fin.cast hlen.symm i)
      11 ≤ n ∧ (∀ i, A i ≤ (bs.get i).count) ∧
      (∑ i : FirstLayer bs A, (bs.get i.1).block.squareSlots)+8 ≤ n ∧
      (∑ i : SecondLayer bs A, (bs.get i.1).block.squareSlots)+5 ≤ n := by
  obtain ⟨hpre,hcnt⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hn,hlen,h₁,h₂⟩ := of_decide_eq_true hpre
  let A (i : Fin bs.length) := xs.get (Fin.cast hlen.symm i)
  have hz : (bs.zip xs).length = bs.length := by simp [hlen]
  have hzget (i : Fin bs.length) :
      (bs.zip xs).get (Fin.cast hz.symm i) = (bs.get i,A i) := by
    simp [A,List.get_eq_getElem]
  have hlim (i : Fin bs.length) : A i ≤ (bs.get i).count := by
    have h := List.all_eq_true.mp hcnt _ ((bs.zip xs).get_mem (Fin.cast hz.symm i))
    rw [hzget] at h
    exact of_decide_eq_true h
  have hsum (F : BlockMultiplicity × ℕ → ℕ) :
      ((bs.zip xs).map F).sum = ∑ i : Fin bs.length, F (bs.get i,A i) := by
    rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
    exact Fintype.sum_equiv (finCongr hz) _ _ (fun i => by
      have h := hzget ((finCongr hz) i)
      simpa [List.get_eq_getElem] using congrArg F h)
  refine ⟨hlen,hn,hlim,?_,?_⟩
  · rw [hsum] at h₁
    rw [Fintype.sum_sigma]
    simpa [A,nsmul_eq_mul] using h₁
  · rw [hsum] at h₂
    rw [Fintype.sum_sigma]
    simpa [A,nsmul_eq_mul] using h₂

def groupedKind (b : LocalBlock) (h : b.groupedSquareSupported = true) : SquareKind := by
  cases b with
  | four => exact .four
  | five => exact .five
  | two => exact .two
  | multi s => exact .multi s
  | unit | reverseMulti => contradiction

theorem groupedKind_cost (b : LocalBlock) (h : b.groupedSquareSupported = true) :
    (groupedKind b h).cost = b.squareSlots := by cases b <;> first | rfl | contradiction

theorem groupedKind_count (b : LocalBlock) (h : b.groupedSquareSupported = true) :
    (groupedKind b h).count = b.shape.planes := by cases b <;> first | rfl | contradiction

theorem card_planes_add_layers {bs : List BlockMultiplicity} (A : Fin bs.length → ℕ)
    (hA : ∀ i, A i ≤ (bs.get i).count)
    (g : (i : Fin bs.length) → ((bs.get i).block).groupedSquareSupported = true) :
    Fintype.card (PlaneCount (fun j : FirstLayer bs A => groupedKind (bs.get j.1).block (g j.1))) +
      Fintype.card (PlaneCount (fun j : SecondLayer bs A => groupedKind (bs.get j.1).block (g j.1))) =
      layerLoad bs := by
  simp only [PlaneCount,Fintype.card_sigma,Fintype.card_fin,groupedKind_count]
  rw [Fintype.sum_sigma,Fintype.sum_sigma,← Finset.sum_add_distrib]
  change (∑ i : Fin bs.length, ((∑ _ : Fin (A i), (bs.get i).block.shape.planes) +
    (∑ _ : Fin ((bs.get i).count-A i), (bs.get i).block.shape.planes))) = _
  simp only [Finset.sum_const,Fintype.card_fin,Finset.card_univ,nsmul_eq_mul,← Nat.add_mul]
  have hs (i : Fin bs.length) : A i+((bs.get i).count-A i) = (bs.get i).count :=
    Nat.add_sub_of_le (hA i)
  calc
    _ = ∑ i : Fin bs.length, (bs.get i).count*(bs.get i).block.shape.planes := by
      apply Finset.sum_congr rfl
      intro i _
      change (A i+((bs.get i).count-A i))*(bs.get i).block.shape.planes = _
      rw [hs i]
    _ = layerLoad bs := by
      rw [← List.sum_ofFn]
      unfold layerLoad
      simpa only [List.get_eq_getElem] using
        congrArg List.sum (List.ofFn_getElem_eq_map bs (fun x => x.count*x.block.shape.planes))

end
end BDD.GeneralDegree.CubicAlternative
