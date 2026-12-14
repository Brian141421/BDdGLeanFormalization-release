module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.QuarticMarkedPilot
public import BDdGLeanFormalization.Rank.Elimination
public import BDdGLeanFormalization.GeneralDegree.ArchivedMatrices.NestedRegistry
public import BDdGLeanFormalization.GeneralDegree.ArchivedMatrices.CyclicRegistry
public import BDdGLeanFormalization.GeneralDegree.ArchivedMatrices.BinaryDirectRegistry
public import BDdGLeanFormalization.GeneralDegree.ArchivedMatrices.BinaryMixed
public import BDdGLeanFormalization.GeneralDegree.ArchivedMatrices.BinarySeedSound

/-! # Verified numerical checker integration -/

namespace BDD.GeneralDegree.MatrixCheckIntegration

open Trivector Trivector.Archived RankCertificate CubicAlternative

@[expose] public section

/-- Reference elimination with materialized columns. -/
def countPivots {K : Type*} [Field K] [DecidableEq K] {n : ℕ} :
    ℕ → List (Vector K n) → ℕ
  | 0, _ | _+1, [] => 0
  | fuel+1, x :: xs =>
    match (List.finRange n).find? (fun i => decide (x.get i ≠ 0)) with
    | none => countPivots fuel xs
    | some i =>
      let inverse := (x.get i)⁻¹
      let pivot := Vector.ofFn (fun j => inverse * x.get j)
      1 + countPivots fuel (xs.map fun y =>
        let coefficient := y.get i
        Vector.ofFn (fun j => y.get j - coefficient * pivot.get j))

private theorem countPivots_eq {K : Type*} [Field K] [DecidableEq K] {n : ℕ}
    (fuel : ℕ) (xs : List (Vector K n)) :
    countPivots fuel xs =
      (eliminateAux (List.finRange n) fuel (xs.map Vector.get)).pivots.length := by
  induction fuel generalizing xs with
  | zero => rfl
  | succ fuel ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      rw [countPivots, List.map_cons, eliminateAux]
      cases (List.finRange n).find? (fun i => decide (x.get i ≠ 0)) with
      | none => exact ih xs
      | some i =>
        dsimp only
        rw [ih, List.map_map, List.map_map]
        have he : (fun y : Vector K n => (Vector.ofFn (fun j => y.get j - y.get i *
            (Vector.ofFn (fun j => (x.get i)⁻¹ * x.get j)).get j)).get) =
            fun y => clear x.get i y.get := by
          funext y j
          simp [Vector.get, clear_apply]
          rfl
        simp only [Function.comp_def, he, List.length_cons, Nat.add_comm]

/-- Boolean rank check on a matrix with finite ordinal indices. -/
def checkRank {K : Type*} [Field K] [DecidableEq K] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (target : ℕ) : Bool :=
  decide (target ≤ countPivots n ((List.finRange n).map (fun i => Vector.ofFn (A.col i))))

theorem checkRank_eq_true_iff {K : Type*} [Field K] [DecidableEq K] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (target : ℕ) :
    checkRank A target = true ↔ target ≤ A.rank := by
  rw [checkRank, decide_eq_true_eq, countPivots_eq, List.map_map]
  have hc : Vector.get ∘ (fun i => Vector.ofFn (A.col i)) = A.col := by
    funext i j
    simp [Vector.get]
    rfl
  rw [hc, ← eliminate_matrix_rank A (List.finRange m) (List.finRange n)
    (fun _ => by simp) (fun _ => by simp), eliminate, List.length_map, List.length_finRange]

/-- Check the two literal matrices in the original numerical registry. -/
def checkCubicRectangles : Bool :=
  checkRank (rectangleMatrix (d := 4) (by decide)) (rectWidth 4) &&
    checkRank (rectangleMatrix (d := 5) (by decide)) (rectWidth 5)

/-- The remaining original obligations, after removing the two rectangles. -/
def remainingOriginal : Prop :=
  ∀ key : BDD.Computations.ComputationKey,
    (match key with
    | .inl .rectangleFour | .inl .rectangleFive => False
    | _ => True) → BDD.Computations.rankOK key

theorem original_of_checked_rectangles (checked : checkCubicRectangles = true)
    (remaining : remainingOriginal) : BDD.Computations.ComputeOK := by
  have h := Bool.and_eq_true_iff.mp checked
  intro key
  rcases key with key | key
  · cases key with
    | rectangleFour => exact (checkRank_eq_true_iff _ _).mp h.1
    | rectangleFive => exact (checkRank_eq_true_iff _ _).mp h.2
    | _ => exact remaining _ trivial
  · exact remaining _ trivial

/-- Classification with the rectangle ranks supplied by their Boolean checker.
The other matrix premises and the replay premise are still explicit. -/
theorem classification_of_checked_rectangles (K : Type*) [Field K] [CharZero K]
    (rectangles : checkCubicRectangles = true) (original : remainingOriginal)
    (archived : ArchivedMatrices.ArchivedRanksOK) (seeds : SeedsOK finishingSeedIds)
    {plans : Array PacketData.PlanLiteral} {routes : List FiniteRoute}
    (replay : checkFiniteArchiveWithQuarticPilot plans routes = true)
    (k d r : ℕ) (hk : 3 ≤ k) (hd : 3 ≤ d) :
    fullGenericRank K (k-1) (k+d) r = expectedRank k d r :=
  classification_of_checked_final_archive K
    ⟨original_of_checked_rectangles rectangles original, archived, seeds⟩ replay k d r hk hd

open BDD.Geometry in
/-- Projective secant dimension with the same checked rectangle premises. -/
theorem projective_chart_of_checked_rectangles (K : Type*) [Field K] [CharZero K]
    (rectangles : checkCubicRectangles = true) (original : remainingOriginal)
    (archived : ArchivedMatrices.ArchivedRanksOK) (seeds : SeedsOK finishingSeedIds)
    {plans : Array PacketData.PlanLiteral} {routes : List FiniteRoute}
    (replay : checkFiniteArchiveWithQuarticPilot plans routes = true)
    {k d r : ℕ} (hk : 3 ≤ k) (hd : 3 ≤ d) (hr : 0 < r)
    (t : Set.powersetCard (Fin (k+d)) (k-1+1)) :
    ringKrullDim (MvPolynomial (Set.powersetCard (Fin (k+d)) (k-1+1)) K ⧸
      pointIdeal (projectiveChartImage
        (projectiveClosure (projectivize (affineSecantPoints K (k-1) (k+d) r))) t)) + 1 =
      expectedRank k d r :=
  projective_chart_of_checked_final_archive K
    ⟨original_of_checked_rectangles rectangles original, archived, seeds⟩ replay hk hd hr t

/-- The archived inequalities whose encodings use the cyclic or nested backend. -/
def remainingArchived : Prop :=
  ∀ key : ArchivedMatrices.ArchivedMatrixKey,
    (ArchivedMatrices.archivedSpec key).spec.isDirect = false → ArchivedMatrices.archivedRankOK key

/-- Assemble the exact numerical boundary from the 22 checked inequalities
and the 365 remaining rank propositions. -/
theorem extended_of_checked_rectangles_and_direct
    (rectangles : checkCubicRectangles = true)
    (direct : ArchivedMatrices.checkDirectArchive = true)
    (original : remainingOriginal) (archived : remainingArchived)
    (seeds : SeedsOK finishingSeedIds) : ExtendedComputeOK := by
  refine ⟨original_of_checked_rectangles rectangles original, ?_, seeds⟩
  intro key
  cases h : (ArchivedMatrices.archivedSpec key).spec.isDirect
  · exact archived key h
  · exact ArchivedMatrices.checkDirectArchive_sound direct key h

/-- Classification using the two verified numerical checkers for their
respective families and explicit rank premises for the remaining families. -/
theorem classification_of_checked_rectangles_and_direct (K : Type*) [Field K] [CharZero K]
    (rectangles : checkCubicRectangles = true)
    (direct : ArchivedMatrices.checkDirectArchive = true)
    (original : remainingOriginal) (archived : remainingArchived) (seeds : SeedsOK finishingSeedIds)
    {plans : Array PacketData.PlanLiteral} {routes : List FiniteRoute}
    (replay : checkFiniteArchiveWithQuarticPilot plans routes = true)
    (k d r : ℕ) (hk : 3 ≤ k) (hd : 3 ≤ d) :
    fullGenericRank K (k-1) (k+d) r = expectedRank k d r :=
  classification_of_checked_final_archive K
    (extended_of_checked_rectangles_and_direct rectangles direct original archived seeds)
    replay k d r hk hd

/-- The original rank assertions left after checking the rectangles and ordinary cubics. -/
def remainingOriginalAfterOrdinary : Prop :=
  ∀ key : BDD.Computations.ComputationKey,
    (match key with
    | .inl .rectangleFour | .inl .rectangleFive
    | .inl (.ordinaryLower _) | .inl (.ordinaryUpper _) => False
    | _ => True) → BDD.Computations.rankOK key

/-- Assemble the numerical boundary from 81 checked assertions and 306 explicit rank premises. -/
theorem extended_of_checked_binary_families
    (rectangles : checkCubicRectangles = true)
    (direct : ArchivedMatrices.checkDirectArchive = true)
    (ordinary : BDD.NumericalReplay.checkOrdinaryArchive = true)
    (original : remainingOriginalAfterOrdinary) (archived : remainingArchived)
    (seeds : SeedsOK finishingSeedIds) : ExtendedComputeOK := by
  apply extended_of_checked_rectangles_and_direct rectangles direct _ archived seeds
  intro key pending
  rcases key with key | key
  · cases key with
    | rectangleFour | rectangleFive => exact False.elim pending
    | ordinaryLower i => exact ArchivedMatrices.checkOrdinaryArchive_sound ordinary (.ordinaryLower i) rfl
    | ordinaryUpper i => exact ArchivedMatrices.checkOrdinaryArchive_sound ordinary (.ordinaryUpper i) rfl
    | _ => exact original _ trivial
  · exact original _ trivial

/-- All 116 original cubic assertions and the 20 direct archive assertions
are provided by Boolean checks. The remaining 251 are explicit. -/
theorem extended_of_checked_cubic_and_direct
    (rectangles : checkCubicRectangles = true)
    (direct : ArchivedMatrices.checkDirectArchive = true)
    (ordinary : BDD.NumericalReplay.checkOrdinaryArchive = true)
    (mixed : ArchivedMatrices.checkMixedArchive = true)
    (cones : PureCone.Archived.FiniteMatrixRanks) (archived : remainingArchived)
    (seeds : SeedsOK finishingSeedIds) : ExtendedComputeOK := by
  apply extended_of_checked_binary_families rectangles direct ordinary _ archived seeds
  intro key pending
  rcases key with key | key
  · cases key with
    | monitored => exact ArchivedMatrices.checkMixedArchive_sound mixed .monitored rfl
    | mixed i e => exact ArchivedMatrices.checkMixedArchive_sound mixed (.mixed i e) rfl
    | _ => exact False.elim pending
  · exact cones key

/-- The four binary families and two rectangles supply 159 of the 387 rank
inequalities. The archived cyclic and nested cases and the cubic seeds remain. -/
theorem extended_of_checked_cones_and_cubic_and_direct
    (rectangles : checkCubicRectangles = true)
    (direct : ArchivedMatrices.checkDirectArchive = true)
    (ordinary : BDD.NumericalReplay.checkOrdinaryArchive = true)
    (mixed : ArchivedMatrices.checkMixedArchive = true)
    (cones : ArchivedMatrices.checkConeArchive = true)
    (archived : remainingArchived) (seeds : SeedsOK finishingSeedIds) : ExtendedComputeOK :=
  extended_of_checked_cubic_and_direct rectangles direct ordinary mixed
    (ArchivedMatrices.checkConeArchive_sound cones) archived seeds

/-- All 207 rectangle and binary rank premises follow from the corresponding
checks. Only the cyclic and nested archived rank propositions remain. -/
theorem extended_of_checked_binary_and_rectangles
    (rectangles : checkCubicRectangles = true)
    (direct : ArchivedMatrices.checkDirectArchive = true)
    (ordinary : BDD.NumericalReplay.checkOrdinaryArchive = true)
    (mixed : ArchivedMatrices.checkMixedArchive = true)
    (cones : ArchivedMatrices.checkConeArchive = true)
    (seeds : ArchivedMatrices.checkSeedArchive = true)
    (archived : remainingArchived) : ExtendedComputeOK :=
  extended_of_checked_cones_and_cubic_and_direct rectangles direct ordinary mixed cones archived
    (ArchivedMatrices.checkSeedArchive_sound seeds)


open ArchivedMatrices

/-- Only the 121 nested sign-orbit assertions remain as matrix inequalities. -/
def remainingNested : Prop :=
  ∀ key : ArchivedMatrixKey, (archivedSpec key).spec.isDirect = false →
    (archivedSpec key).spec.isCyclic = false → archivedRankOK key

theorem nested_count :
    ((List.finRange 200).filter (fun key =>
      !(archivedSpec key).spec.isDirect && !(archivedSpec key).spec.isCyclic)).length = 121 := by
  decide +kernel

/-- Acceptance supplies 266 matrix inequalities, including all cyclic cases. -/
theorem extended_of_checked_binary_rectangles_and_cyclic
    (rectangles : checkCubicRectangles = true)
    (direct : checkDirectArchive = true)
    (ordinary : BDD.NumericalReplay.checkOrdinaryArchive = true)
    (mixed : checkMixedArchive = true)
    (cones : checkConeArchive = true)
    (seeds : checkSeedArchive = true)
    {w : ArchivedMatrixKey → CyclicWitness} (cyclic : checkCyclicArchive w = true)
    (nested : remainingNested) : ExtendedComputeOK := by
  apply extended_of_checked_binary_and_rectangles rectangles direct ordinary mixed cones seeds
  intro key other
  cases h : (archivedSpec key).spec.isCyclic
  · exact nested key other h
  · exact checkCyclicArchive_sound cyclic key h

/-- One acceptance predicate for the complete 387-inequality registry.
The cyclic input and both exterior tables are untrusted witnesses. -/
def checkAllRanks (cw : ArchivedMatrixKey → CyclicWitness)
    (nw : ArchivedMatrixKey → NestedWitness) : Bool :=
  checkCubicRectangles && checkDirectArchive && BDD.NumericalReplay.checkOrdinaryArchive &&
    checkMixedArchive && checkConeArchive && checkSeedArchive &&
    checkCyclicArchive cw && checkNestedArchive nw

variable {cw : ArchivedMatrixKey → CyclicWitness} {nw : ArchivedMatrixKey → NestedWitness}

theorem checkAllRanks_sound (accepted : checkAllRanks cw nw = true) : ExtendedComputeOK := by
  simp only [checkAllRanks, Bool.and_eq_true] at accepted
  obtain ⟨⟨⟨⟨⟨⟨⟨rectangles, direct⟩, ordinary⟩, mixed⟩, cones⟩, seeds⟩, cyclic⟩, nested⟩ := accepted
  exact extended_of_checked_binary_rectangles_and_cyclic rectangles direct ordinary mixed cones seeds
    cyclic (checkNestedArchive_sound nested)

variable (K : Type*) [Field K] [CharZero K]
    {plans : Array PacketData.PlanLiteral} {routes : List FiniteRoute}

theorem classification_of_checked_archives (ranks : checkAllRanks cw nw = true)
    (replay : checkFiniteArchiveWithQuarticPilot plans routes = true)
    (k d r : ℕ) (hk : 3 ≤ k) (hd : 3 ≤ d) :
    fullGenericRank K (k-1) (k+d) r = expectedRank k d r :=
  classification_of_checked_final_archive K (checkAllRanks_sound ranks) replay k d r hk hd

theorem secant_cone_of_checked_archives (ranks : checkAllRanks cw nw = true)
    (replay : checkFiniteArchiveWithQuarticPilot plans routes = true)
    (k d r : ℕ) (hk : 3 ≤ k) (hd : 3 ≤ d) :
    ringKrullDim (BDD.Geometry.secantConeCoordinateRing K (k-1) (k+d) r) = expectedRank k d r :=
  secant_cone_of_checked_final_archive K (checkAllRanks_sound ranks) replay k d r hk hd

open BDD.Geometry in
theorem projective_chart_of_checked_archives (ranks : checkAllRanks cw nw = true)
    (replay : checkFiniteArchiveWithQuarticPilot plans routes = true)
    {k d r : ℕ} (hk : 3 ≤ k) (hd : 3 ≤ d) (hr : 0 < r)
    (t : Set.powersetCard (Fin (k+d)) (k-1+1)) :
    ringKrullDim (MvPolynomial (Set.powersetCard (Fin (k+d)) (k-1+1)) K ⧸
      pointIdeal (projectiveChartImage
        (projectiveClosure (projectivize (affineSecantPoints K (k-1) (k+d) r))) t)) + 1 =
      expectedRank k d r :=
  projective_chart_of_checked_final_archive K (checkAllRanks_sound ranks) replay hk hd hr t

/- The release stream supplies a separate plan array for each route. -/
variable {records : List (Array PacketData.PlanLiteral × FiniteRoute)}

theorem classification_of_checked_release (ranks : checkAllRanks cw nw = true)
    (replay : checkFinalReplay records = true)
    (k d r : ℕ) (hk : 3 ≤ k) (hd : 3 ≤ d) :
    fullGenericRank K (k-1) (k+d) r = expectedRank k d r :=
  classification_of_checked_final_replay K (checkAllRanks_sound ranks) replay k d r hk hd

theorem secant_cone_of_checked_release (ranks : checkAllRanks cw nw = true)
    (replay : checkFinalReplay records = true)
    (k d r : ℕ) (hk : 3 ≤ k) (hd : 3 ≤ d) :
    ringKrullDim (BDD.Geometry.secantConeCoordinateRing K (k-1) (k+d) r) = expectedRank k d r :=
  secant_cone_of_checked_final_replay K (checkAllRanks_sound ranks) replay k d r hk hd

open BDD.Geometry in
theorem projective_chart_of_checked_release (ranks : checkAllRanks cw nw = true)
    (replay : checkFinalReplay records = true)
    {k d r : ℕ} (hk : 3 ≤ k) (hd : 3 ≤ d) (hr : 0 < r)
    (t : Set.powersetCard (Fin (k+d)) (k-1+1)) :
    ringKrullDim (MvPolynomial (Set.powersetCard (Fin (k+d)) (k-1+1)) K ⧸
      pointIdeal (projectiveChartImage
        (projectiveClosure (projectivize (affineSecantPoints K (k-1) (k+d) r))) t)) + 1 =
      expectedRank k d r :=
  projective_chart_of_checked_final_replay K (checkAllRanks_sound ranks) replay hk hd hr t

end
end BDD.GeneralDegree.MatrixCheckIntegration
