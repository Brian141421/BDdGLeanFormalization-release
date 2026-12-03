module

public import BDdGLeanFormalization.PureConeArchived
public import BDdGLeanFormalization.Trivector.ArchivedFiniteRanks
public import BDdGLeanFormalization.GeneralDegree.ConeReplay
public import Mathlib.Tactic.DeriveFintype

/-! # The fixed numerical boundary for cubic ranks and pure-cone interpolation -/

namespace BDD.Computations

@[expose] public section

open Trivector Trivector.Archived RankCertificate

inductive CubicKey
  | rectangleFour
  | rectangleFive
  | monitored
  | mixed (n : Fin 27) (order : Fin 2)
  | ordinaryLower (n : Fin 30)
  | ordinaryUpper (n : Fin 29)
  deriving Fintype

def upperAmbient (i : Fin 29) := i.val+14+(if i.val < 2 then 0 else 1)

def cubicRankOK : CubicKey → Prop
  | .rectangleFour => rectWidth 4 ≤ (rectangleMatrix (d := 4) (by decide)).rank
  | .rectangleFive => rectWidth 5 ≤ (rectangleMatrix (d := 5) (by decide)).rank
  | .monitored => 18954 ≤ monitoredMatrix.rank
  | .mixed i e =>
      let n := i.val+31
      (if e.val = 0 then W n-H n else W n) ≤ (oneBlockMatrix n e).rank
  | .ordinaryLower i =>
      let n := i.val+14
      (M n/D n)*D n ≤ (ordinaryMatrix n (M n/D n)).rank
  | .ordinaryUpper i =>
      let n := upperAmbient i
      M n ≤ (ordinaryMatrix n ((M n+D n-1)/D n)).rank

abbrev ComputationKey := CubicKey ⊕ PureCone.Archived.OpenConeKey

theorem key_count : Fintype.card ComputationKey = 139 := by decide +kernel

def rankOK : ComputationKey → Prop
  | .inl key => cubicRankOK key
  | .inr key => PureCone.Archived.target key ≤ (PureCone.Archived.auxMatrix key).rank

def ComputeOK : Prop := ∀ key : ComputationKey, rankOK key

theorem cubic_keys_iff : (∀ key, cubicRankOK key) ↔ CubicFiniteMatrixRanks := by
  constructor
  · intro h
    refine ⟨h .rectangleFour,h .rectangleFive,h .monitored,?_,?_⟩
    · intro n hn hn' e
      let i : Fin 27 := ⟨n-31, by omega⟩
      have he : i.val+31 = n := by dsimp [i]; omega
      exact he ▸ h (.mixed i e)
    · intro n hn hn'
      let i : Fin 30 := ⟨n-14, by omega⟩
      have hi : i.val+14 = n := by dsimp [i]; omega
      have hl : (M n/D n)*D n ≤ (ordinaryMatrix n (M n/D n)).rank :=
        hi ▸ h (.ordinaryLower i)
      refine ⟨hl,?_⟩
      by_cases he : n = 16
      · rw [he] at hl ⊢
        exact hl
      · let j : Fin 29 := ⟨if n < 16 then n-14 else n-15, by split <;> omega⟩
        have hj : upperAmbient j = n := by
          unfold upperAmbient
          by_cases hn16 : n < 16
          · have hjv : j.val = n-14 := by simp [j, hn16]
            rw [hjv, ite_eq_left (by omega : n-14 < 2)]
            omega
          · have hjv : j.val = n-15 := by simp [j, hn16]
            rw [hjv, ite_eq_right (by omega : ¬n-15 < 2)]
            omega
        exact hj ▸ h (.ordinaryUpper j)
  · rintro ⟨h4,h5,hB,hF,hO⟩ k
    cases k with
    | rectangleFour => exact h4
    | rectangleFive => exact h5
    | monitored => exact hB
    | mixed i e =>
        have hi := i.isLt
        exact hF (i.val+31) (by omega) (by omega) e
    | ordinaryLower i =>
        have hi := i.isLt
        exact (hO (i.val+14) (by omega) (by omega)).1
    | ordinaryUpper i =>
        have hi := i.isLt
        exact (hO (upperAmbient i)
          (by unfold upperAmbient; split <;> omega)
          (by unfold upperAmbient; split <;> omega)).2

theorem computeOK_iff :
    ComputeOK ↔ CubicFiniteMatrixRanks ∧ PureCone.Archived.FiniteMatrixRanks := by
  constructor
  · intro hc
    exact ⟨cubic_keys_iff.mp (fun k => hc (.inl k)), fun k => hc (.inr k)⟩
  · rintro ⟨hc,hp⟩ (c|p)
    · exact cubic_keys_iff.mpr hc c
    · exact hp p

variable {K : Type*} [Field K] [CharZero K]

theorem cubic_and_pure_cone_of_computations (h : ComputeOK) :
    (∀ n r, 6 ≤ n → fullGenericRank K n r = expectedRank n r) ∧
    ∀ q h, 4 ≤ q → PureCone.Interpolates K q h := by
  obtain ⟨hc,hp⟩ := computeOK_iff.mp h
  exact ⟨classification_of_matrix_ranks hc, PureCone.Archived.interpolates_of_matrix_ranks hp⟩

/-- The existing Gr(4,253) common-line construction also uses the unified registry. -/
theorem archived_253_common_line_of_computations (h : ComputeOK) :
    ∃ f : BDD.GeneralDegree.CommonLine.Frames (Fin 250 → K) 2628 15 1 151503 5401,
      (∀ i, LinearIndependent K (f i)) ∧
      LinearIndependent K (fun j : Fin 15 × Fin 2 => f (.inr (.inl j.1)) j.2) ∧
      2565357 ≤ Module.finrank K (BDD.GeneralDegree.CommonLine.left (K := K) f) ∧
      31123 ≤ Module.finrank K (BDD.GeneralDegree.CommonLine.right (K := K) f) ∧
      Module.finrank K (BDD.GeneralDegree.CommonLine.parent (K := K) f) = 2596480 :=
  archived_253_common_line_of_matrix_ranks (K := K) (computeOK_iff.mp h).1

end
end BDD.Computations

namespace BDD.GeneralDegree.Terminal

@[expose] public section

/-- Every checked ordinary cone terminal follows from the fixed auxiliary matrices. -/
theorem cone_fills_of_matrix_ranks {K : Type*} [Field K] [CharZero K] (s : MixedState)
    (h : Terminal.check s .cone = true) (hdegree : 4 ≤ s.degree)
    (hr : PureCone.Archived.FiniteMatrixRanks) :
    OrdinaryMixedFills K (ExteriorSquare.Coord K (s.degree+s.height))
      s.degree s.tangents s.cones :=
  cone_fills_of_interpolates s h
    (PureCone.Archived.interpolates_of_matrix_ranks hr s.degree s.height hdegree)

/-- Right terminal of archive root (12,23,3012461), record 22 of
`certificates/cert_12_20_259.jsonl.gz` in the reduced finite remainder. -/
def archivedCone23Height9 : MixedState := ⟨23,9,0,2804880,[],.cone,true,0⟩

theorem archivedCone23Height9_checked : Terminal.check archivedCone23Height9 .cone = true := by
  decide +kernel

/-- The actual normalized terminal fills, from the 23 specified auxiliary ranks. -/
theorem archivedCone23Height9_fills {K : Type*} [Field K] [CharZero K]
    (hr : PureCone.Archived.FiniteMatrixRanks) :
    OrdinaryMixedFills K (ExteriorSquare.Coord K 32) 23 0 2804880 :=
  cone_fills_of_matrix_ranks archivedCone23Height9 archivedCone23Height9_checked (by decide) hr

end
end BDD.GeneralDegree.Terminal
