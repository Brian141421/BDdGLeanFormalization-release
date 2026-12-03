module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.PacketData.SeedMatrix
import Mathlib.Tactic
import all Init.Data.Array.Basic
import all Init.Data.Array.Bootstrap

/-! Scalar checks for the archived adapted frames. -/

namespace BDD.GeneralDegree.CubicAlternative.PacketData

@[expose] public section

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

/-- The first `d` columns of the packed `d` rows are the identity. -/
def chartOK (d : ℕ) (rows : Array ℕ) : Bool :=
  decide (rows.size = d) &&
    (List.range d).all fun i =>
      (List.range d).all fun j => rows[i]!.testBit j == (i == j)

def seedChartsOK (s : SeedLiteral) : Bool :=
  decide (4 ≤ s.n ∧ s.tangents.size = s.a ∧ s.cones.size = s.c ∧ s.cofactors.size = s.b) &&
    s.tangents.all (chartOK 3) && s.cones.all (chartOK 2) && s.cofactors.all (chartOK 4) &&
    s.extras.all (fun (i,j,k) => decide (i < j ∧ j < k ∧ k < s.n))

theorem seed00_charts : seedChartsOK seed00 = true := by decide +kernel

/-- Scalar dimensions agree with the advertised numbers of frames and
adapted matrix columns. -/
def seedSizeOK (s : SeedLiteral) : Bool :=
  decide (s.tangents.size = s.a ∧ s.cones.size = s.c ∧ s.cofactors.size = s.b ∧
    s.target = s.a*(1+3*(s.n-3))+s.c*(s.n-2)+s.b*4+s.extras.size)

theorem seedSizes00 : seeds00.all seedSizeOK = true := by decide +kernel
theorem seedSizes01 : seeds01.all seedSizeOK = true := by decide +kernel
theorem seedSizes02 : seeds02.all seedSizeOK = true := by decide +kernel
theorem seedSizes03 : seeds03.all seedSizeOK = true := by decide +kernel
theorem seedSizes04 : seeds04.all seedSizeOK = true := by decide +kernel
theorem seedSizes05 : seeds05.all seedSizeOK = true := by decide +kernel
theorem seedSizes06 : seeds06.all seedSizeOK = true := by decide +kernel

theorem allSeedSizes : allSeeds.all seedSizeOK = true := by
  simp only [allSeeds,Array.all_append,seedSizes00,seedSizes01,seedSizes02,seedSizes03,
    seedSizes04,seedSizes05,seedSizes06,Bool.true_and]

theorem seedAt_sizes (i : Fin 54) : seedSizeOK (seedAt i) = true := by
  have h := allSeedSizes
  rw [Array.all_eq_true] at h
  exact h i.val (allSeeds_size.symm ▸ i.isLt)

theorem chart_linearIndependent {K : Type*} [Field K] {d n : ℕ} (hd : d ≤ n)
    (rows : Array ℕ) (h : chartOK d rows = true) :
    LinearIndependent K (fun i : Fin d => fun j : Fin n =>
      (bitVec rows i.val j.val : K)) := by
  let f : (Fin n → K) →ₗ[K] (Fin d → K) :=
    LinearMap.pi (fun j => LinearMap.proj (Fin.castLE hd j))
  apply LinearIndependent.of_comp f
  have he : (f ∘ (fun i : Fin d => fun j : Fin n => (bitVec rows i.val j.val : K))) =
      fun i : Fin d => Pi.single i (1 : K) := by
    funext i j
    have h1 := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 i.val
      (List.mem_range.mpr i.isLt)
    have h2 := List.all_eq_true.mp h1 j.val (List.mem_range.mpr j.isLt)
    change (bitVec rows i.val j.val : K) = _
    unfold bitVec
    have hbit : rows[i.val]!.testBit j.val = (i.val == j.val) := by simpa using h2
    rw [hbit]
    by_cases heq : i = j
    · subst j
      simp
    · have hne : i.val ≠ j.val := fun h' => heq (Fin.ext h')
      simp [hne,heq]
  rw [he]
  exact Pi.linearIndependent_single_one _ _

end
end BDD.GeneralDegree.CubicAlternative.PacketData
