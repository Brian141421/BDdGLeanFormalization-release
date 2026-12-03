module

public import BDdGLeanFormalization.GeneralDegree.UnitSeed
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Notation

/-! # Signed coordinate probes for the unit seed's cofactors and cones -/

open Module Set exteriorPower
open scoped BigOperators

namespace BDD.GeneralDegree.UnitTransfer

@[expose] public section

private abbrev Label := Fin 3 × Fin 4

private def cofactorFrame (K : Type*) [Field K] (p : Label) (i : Fin 3) : Fin 8 → K :=
  seedFrame K p.1 (p.2.succAbove i)

private def coneFrame (K : Type*) [Field K] (p : Label) : Fin 5 → Fin 8 → K :=
  Fin.lastCases (if p.1 = 1 then seedE K p.2 else seedF K p.2) (seedFrame K p.1)

/-- Coordinate rows for the two pure bidegrees and one mixed bidegree.
A mixed probe sees exactly one graph cofactor. -/
private def cofactorRow (p : Label) : Fin 3 → Fin 8 :=
  if p.1 = 0 then fun i => Fin.castLE (by decide) (p.2.succAbove i)
  else if p.1 = 1 then fun i => Fin.natAdd 4 (p.2.succAbove i)
  else ![![2, 3, 5], ![2, 3, 4], ![1, 3, 4], ![1, 2, 4]] p.2

/-- A bidegree (3,2) probe for each graph cone direction, together with the
pure-side bidegrees (4,1) and (1,4). -/
private def coneRow (p : Label) : Fin 5 → Fin 8 :=
  if p.1 = 0 then ![0, 1, 2, 3, Fin.natAdd 4 p.2]
  else if p.1 = 1 then ![Fin.castLE (by decide) p.2, 4, 5, 6, 7]
  else ![![0, 2, 3, 4, 5], ![0, 1, 3, 5, 6], ![0, 1, 2, 6, 7], ![1, 2, 3, 4, 7]] p.2

/-- The three types of coordinate entries are zero or one. -/
private def seedEntry (p : Fin 3) (i : Fin 4) (j : Fin 8) : ℤ :=
  if j.val = i.val then (if p = 1 then 0 else 1)
  else if j.val = i.val + 4 then (if p = 0 then 0 else 1)
  else 0

private theorem seedEntry_cast (K : Type*) [Field K] (p : Fin 3) (i : Fin 4) (j : Fin 8) :
    (seedEntry p i j : K) = seedFrame K p i j := by
  fin_cases p <;> fin_cases i <;> fin_cases j <;>
    norm_num [seedEntry, seedFrame, seedE, seedF, Pi.single_apply, Pi.add_apply,
      Fin.ext_iff, Fin.castLE, Fin.natAdd]

private def coneEntry (p : Label) (i : Fin 5) (j : Fin 8) : ℤ :=
  Fin.lastCases (if j.val = p.2.val + (if p.1 = 1 then 0 else 4) then 1 else 0)
    (fun l => seedEntry p.1 l j) i

private theorem coneEntry_cast (K : Type*) [Field K] (p : Label) (i : Fin 5) (j : Fin 8) :
    (coneEntry p i j : K) = coneFrame K p i j := by
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [coneEntry, coneFrame, Fin.lastCases_last, Fin.lastCases_last]
    by_cases h : p.1 = 1
    · simp [h, seedE, Pi.single_apply, Fin.ext_iff, apply_ite (Int.cast : ℤ → K)]
    · simp [h, seedF, Pi.single_apply, Fin.ext_iff, Fin.natAdd, Nat.add_comm,
        apply_ite (Int.cast : ℤ → K)]
  · simp [coneEntry, coneFrame, seedEntry_cast]

/-- Laplace expansion used only for the three- and five-vector local
coefficient identities. -/
private def localDet : (n : ℕ) → Matrix (Fin n) (Fin n) ℤ → ℤ
  | 0, _ => 1
  | n+1, A =>
    (List.ofFn fun j : Fin (n+1) =>
      (-1) ^ (j : ℕ) * A 0 j * localDet n (A.submatrix Fin.succ j.succAbove)).sum

private theorem localDet_eq (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) :
    localDet n A = A.det := by
  induction n with
  | zero => simp [localDet]
  | succ n ih =>
    rw [localDet, Matrix.det_succ_row_zero, List.sum_ofFn]
    simp_rw [ih]

private def coefficient {n : ℕ} (rows : Fin n → Fin 8) (v : Fin n → Fin 8 → ℤ) : ℤ :=
  localDet n (Matrix.of fun i j => v i (rows j))

private def cofCoeff (p q : Label) : ℤ :=
  coefficient (cofactorRow p) (fun i => seedEntry q.1 (q.2.succAbove i))

private def coneCoeff (p q : Label) : ℤ :=
  coefficient (coneRow p) (coneEntry q)

private def coneSign (j : Fin 4) : ℤ := if j = 1 then 1 else -1

private def cofactorIdentity (p q : Label) : Prop :=
  cofCoeff p q - (if p.1 = 2 then 0 else 1) * cofCoeff (2, p.2) q =
    if p = q then 1 else 0

private def coneIdentity (p q : Label) : Prop :=
  (if p.1 = 2 then coneSign p.2 * coneCoeff p q
    else coneCoeff p q - (if p.1 = 0 then 1 else -1) * coneSign p.2 *
      coneCoeff (2, p.2) q) = if p = q then 1 else 0

private instance (p q : Label) : Decidable (cofactorIdentity p q) := Int.decEq _ _
private instance (p q : Label) : Decidable (coneIdentity p q) := Int.decEq _ _

set_option maxRecDepth 8000 in
private theorem cofactor_identities : ∀ p q, cofactorIdentity p q := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem cone_identities : ∀ p q, coneIdentity p q := by decide +kernel

variable (K : Type*) [Field K]

private noncomputable def coordinateProbe {n : ℕ} (rows : Fin n → Fin 8) :
    Module.Dual K (⋀[K]^n (Fin 8 → K)) :=
  pairingDual K (Fin 8 → K) n
    (ιMulti K n (fun j => LinearMap.proj (R := K) (rows j)))

private theorem coordinateProbe_apply {n : ℕ} (rows : Fin n → Fin 8)
    (v : Fin n → Fin 8 → ℤ) :
    coordinateProbe K rows (ιMulti K n (fun i j => (v i j : K))) =
      (coefficient rows v : K) := by
  simp only [coordinateProbe, pairingDual_ιMulti_ιMulti, LinearMap.proj_apply,
    coefficient, localDet_eq]
  exact ((Int.castRingHom K).map_det (Matrix.of fun i j => v i (rows j))).symm

private theorem linearIndependent_of_probes {n : ℕ} (v : Label → ⋀[K]^n (Fin 8 → K))
    (P : Label → Module.Dual K (⋀[K]^n (Fin 8 → K)))
    (h : ∀ p q, P p (v q) = if p = q then 1 else 0) : LinearIndependent K v := by
  let L := LinearMap.pi P
  apply LinearIndependent.of_comp L
  have he : L ∘ v = fun q => Pi.single q (1 : K) := by
    funext q p
    change P p (v q) = _
    rw [h, Pi.single_apply]
  rw [he]
  exact Pi.linearIndependent_single_one _ _

private theorem cofactor_independent :
    LinearIndependent K (fun p => ιMulti K 3 (cofactorFrame K p)) := by
  let P (p : Label) := coordinateProbe K (cofactorRow p) -
    (if p.1 = 2 then (0 : K) else 1) • coordinateProbe K (cofactorRow (2, p.2))
  apply linearIndependent_of_probes K _ P
  intro p q
  have h (b : Label) : coordinateProbe K (cofactorRow b) (ιMulti K 3 (cofactorFrame K q)) =
      (cofCoeff b q : K) := by
    rw [cofCoeff, ← coordinateProbe_apply]
    simp only [seedEntry_cast]
    rfl
  have he := congrArg (Int.cast : ℤ → K) (cofactor_identities p q)
  change (↑(cofCoeff p q - (if p.1 = 2 then 0 else 1) * cofCoeff (2, p.2) q) : K) =
    ↑(if p = q then (1 : ℤ) else 0) at he
  by_cases hp : p.1 = 2 <;> simpa [P, hp, h, apply_ite (Int.cast : ℤ → K)] using he

private theorem cone_independent :
    LinearIndependent K (fun p => ιMulti K 5 (coneFrame K p)) := by
  let P (p : Label) :=
    if p.1 = 2 then (coneSign p.2 : K) • coordinateProbe K (coneRow p)
    else coordinateProbe K (coneRow p) -
      ((if p.1 = 0 then (1 : K) else -1) * (coneSign p.2 : K)) •
        coordinateProbe K (coneRow (2, p.2))
  apply linearIndependent_of_probes K _ P
  intro p q
  have h (b : Label) : coordinateProbe K (coneRow b) (ιMulti K 5 (coneFrame K q)) =
      (coneCoeff b q : K) := by
    rw [coneCoeff, ← coordinateProbe_apply]
    simp only [coneEntry_cast]
  have he := congrArg (Int.cast : ℤ → K) (cone_identities p q)
  change (↑(if p.1 = 2 then coneSign p.2 * coneCoeff p q
    else coneCoeff p q - (if p.1 = 0 then 1 else -1) * coneSign p.2 * coneCoeff (2, p.2) q) : K) =
    ↑(if p = q then (1 : ℤ) else 0) at he
  by_cases hp : p.1 = 2 <;> by_cases hz : p.1 = 0 <;>
    simpa [P, hp, hz, h, apply_ite (Int.cast : ℤ → K), smul_eq_mul] using he

private theorem finrank_three_le {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (S : Fin 3 → Submodule K V) (d : ℕ)
    (hd : ∀ i, finrank K (S i) = d) : finrank K ↥(⨆ i, S i) ≤ 3*d := by
  rw [iSup_fin_three]
  have h₁ := Submodule.finrank_sup_add_finrank_inf_eq (S 0) (S 1)
  have h₂ := Submodule.finrank_sup_add_finrank_inf_eq (S 0 ⊔ S 1) (S 2)
  simp only [hd] at h₁ h₂
  omega

/-- Exact rank of the sum of the three cofactor pieces. -/
theorem seed_cofactor_rank :
    finrank K ↥(⨆ i, powerPiece (seedPlane K i) 3) = 12 := by
  apply le_antisymm (finrank_three_le K _ 4 (fun i => finrank_cofactor _ (seedPlane_finrank K i)))
  have h := finrank_span_eq_card (cofactor_independent K)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
  rw [← h]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨p, rfl⟩
  apply Submodule.mem_iSup_of_mem p.1
  rw [powerPiece_eq_range]
  let f (i : Fin 3) : seedPlane K p.1 :=
    ⟨cofactorFrame K p i, Submodule.subset_span (mem_range_self (p.2.succAbove i))⟩
  exact ⟨ιMulti K 3 f, map_apply_ιMulti _ _⟩

set_option maxHeartbeats 800000 in
/-- Exact rank of the sum of the three ordinary cone pieces. -/
theorem seed_cone_rank :
    finrank K ↥(⨆ i, wedgePiece (seedPlane K i) 4) = 12 := by
  apply le_antisymm (finrank_three_le K _ 4 (fun i => by
    rw [finrank_cone _ (seedPlane_finrank K i), Module.finrank_pi, Fintype.card_fin]))
  have h := finrank_span_eq_card (cone_independent K)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
  rw [← h]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨p, rfl⟩
  apply Submodule.mem_iSup_of_mem p.1
  let v := if p.1 = 1 then seedE K p.2 else seedF K p.2
  let f : Fin 5 → Fin 8 → K := Fin.lastCases 0 (seedFrame K p.1)
  have hf : Submodule.span K (range f) = seedPlane K p.1 := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [show f (Fin.last 4) = 0 from Fin.lastCases_last]
        exact Submodule.zero_mem _
      · rw [show f i.castSucc = seedFrame K p.1 i from Fin.lastCases_castSucc i]
        exact Submodule.subset_span (mem_range_self i)
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨i.castSucc, Fin.lastCases_castSucc i⟩
  rw [← hf, wedgePiece_eq_span_replacements]
  apply Submodule.subset_span
  refine ⟨(Fin.last 4,v), ?_⟩
  apply congrArg (ιMulti K 5)
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [Function.update_self, coneFrame, Fin.lastCases_last, v]
  · rw [Function.update_of_ne (Fin.castSucc_ne_last i)]
    simp only [f, coneFrame, Fin.lastCases_castSucc]

end

end BDD.GeneralDegree.UnitTransfer
