module

public import BDdGLeanFormalization.GeneralDegree.FixedRectangular.Slots
public import BDdGLeanFormalization.GeneralDegree.SmallBlocks.InternalSlots
import Mathlib.Tactic

/-! The labelled right rectangular rank bound for any ordered marked family. -/

open Module exteriorPower
open BDD.GeneralDegree.ExteriorOrbit

namespace BDD.GeneralDegree.FixedRectangular

@[expose] public section

abbrev RightLabel (n : ℕ) := Fin 3 ⊕ Fin n

/-- The order of the three ordinary groups is outside tangent, inside
tangent, outside cone. The remaining labels record list positions. -/
def rightLabels {n : ℕ} (a b α β : ℕ) (m : Fin n → ℕ) : List (RightLabel n × ℕ) :=
  [(.inl 0,a-α),(.inl 1,α),(.inl 2,b-β)] ++ List.ofFn fun i => (.inr i,m i)

def rightCount {n : ℕ} (a b α β : ℕ) (m : Fin n → ℕ) : RightLabel n → ℕ :=
  Sum.elim ![a-α,α,b-β] m

theorem rightMultiplicity_rightLabels {n a b α β : ℕ} (m : Fin n → ℕ) (i : RightLabel n) :
    rightMultiplicity (rightLabels a b α β m) i = rightCount a b α β m i := by
  simp only [rightMultiplicity, rightLabels, List.map_append, List.sum_append, Pi.add_apply,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.map_ofFn,
    List.sum_ofFn, Finset.sum_apply, Function.comp_apply]
  cases i with
  | inl i => fin_cases i <;> simp [rightCount]
  | inr i => simp [rightCount, Pi.single_apply, eq_comm]

universe u
variable {K H : Type u} [Field K] [AddCommGroup H] [Module K H] [FiniteDimensional K H]

/-- The original sorted rectangular test yields one actual automorphism per
labelled copy, with radial lines added to the certified exterior rank. -/
theorem split_right_witness [Infinite K] {k h a b α β n : ℕ} {er : ℤ}
    (hd : finrank K H = k+1+h) (m : Fin n → ℕ)
    (R : Fin n → Submodule K (⋀[K]^(k+1) H))
    (X Y Z : Submodule K H) (hX : finrank K X = k+2) (hY : finrank K Y = k+1)
    (hZ : finrank K Z = k)
    (checked : (RightSystem.mk (replayCapacity (k+1) h)
      ([(a-α,tangentSize (k+1) h),(α,k+2),(b-β,h+1)] ++
        List.ofFn (fun i => (m i,finrank K (R i)))) β er).rect = true) :
    ∃ g : SmallBlocks.SplitSlots a b α β (Σ i, Fin (m i)) → H ≃ₗ[K] H,
      min (capacity (k+1) h)
        ((a-α)*tangentSize (k+1) h+α*(k+2)+(b-β)*(h+1)+
          (∑ i, m i * finrank K (R i))+β) ≤
      finrank K ↥(orbitSum (SmallBlocks.splitSlots (fun _ => powerPiece X (k+1))
        (fun _ => wedgePiece Y k) (fun _ => powerPiece Y (k+1)) (fun _ => wedgePiece Z k)
        (fun i => R i.1)) g) := by
  let Q : RightLabel n → Submodule K (⋀[K]^(k+1) H) :=
    Sum.elim ![wedgePiece Y k,powerPiece X (k+1),wedgePiece Z k] R
  have h1 : finrank K (Q (.inl 0)) = tangentSize (k+1) h := by
    change finrank K (wedgePiece Y k) = _
    rw [finrank_wedgePiece, hY, Nat.choose_succ_self_right, Nat.choose_self, hd,
      Nat.add_sub_cancel_left]
    simp [tangentSize, add_comm, mul_comm]
  have h2 : finrank K (Q (.inl 1)) = k+2 := by
    change finrank K (powerPiece X (k+1)) = _
    rw [finrank_powerPiece, hX, Nat.choose_succ_self_right]
  have h3 : finrank K (Q (.inl 2)) = h+1 := by
    change finrank K (wedgePiece Z k) = _
    rw [finrank_wedgePiece, hZ, Nat.choose_self, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self _), hd]
    simp
    omega
  have hp : ((rightLabels a b α β m).map fun (i,c) => (c,finrank K (Q i))) =
      [(a-α,tangentSize (k+1) h),(α,k+2),(b-β,h+1)] ++
        List.ofFn (fun i => (m i,finrank K (R i))) := by
    simp [rightLabels, List.map_ofFn, h1,h2,h3]
    rfl
  have hcap : (finrank K H).choose (k+1) = capacity (k+1) h := by rw [hd, capacity]
  obtain ⟨g,gr,hr⟩ := exists_orbit_witnesses_of_rect (Module.finBasis K H) Q Y hY
    (rightLabels a b α β m) β er (by rwa [hp,hcap,← replayCapacity_eq])
  let f (i : RightLabel n) (j : Fin (rightCount a b α β m i)) :=
    g ⟨i, Fin.cast (rightMultiplicity_rightLabels m i).symm j⟩
  let G : SmallBlocks.SplitSlots a b α β (Σ i, Fin (m i)) → H ≃ₗ[K] H :=
    SmallBlocks.splitSlots (f (.inl 1)) (f (.inl 0)) gr (f (.inl 2)) (fun i => f (.inr i.1) i.2)
  have he : ((rightLabels a b α β m).map fun (i,c) => c * finrank K (Q i)).sum =
      (a-α)*tangentSize (k+1) h+α*(k+2)+(b-β)*(h+1)+(∑ i, m i * finrank K (R i)) := by
    simp [rightLabels, List.map_ofFn, List.sum_ofFn, h1,h2,h3]
    change _ + (_ + (_ + (∑ i, m i * finrank K (R i)))) = _
    ac_rfl
  rw [he, hcap] at hr
  refine ⟨G,hr.trans (Submodule.finrank_mono ?_)⟩
  apply sup_le
  · apply iSup_le
    rintro ⟨i,j⟩
    let z := Fin.cast (rightMultiplicity_rightLabels m i) j
    have hz : f i z = g ⟨i,j⟩ := by simp [f,z]
    rw [← hz]
    cases i with
    | inl i =>
      fin_cases i
      · exact le_iSup_of_le (.inr (.inl z)) le_rfl
      · exact le_iSup_of_le (.inl z) le_rfl
      · exact le_iSup_of_le (.inr (.inr (.inr (.inl z)))) le_rfl
    | inr i =>
      exact le_iSup_of_le (.inr (.inr (.inr (.inr ⟨i,z⟩)))) le_rfl
  · apply iSup_le
    intro i
    exact le_iSup_of_le (.inr (.inr (.inl i))) le_rfl

end
end BDD.GeneralDegree.FixedRectangular
