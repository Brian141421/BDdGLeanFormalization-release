module

public import BDdGLeanFormalization.GeneralDegree.FiniteCompletion
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.ForwardPeelDispatch
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.FourTangentPeel
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.SingleCommonReplay
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.InternalOrbitPlan
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.RadialPeelChain
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.SupportedLocalPeel
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.QuarticRightReplay
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.ForwardFamilyPeelChain
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.OrdinaryRadialFamily
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.TangentCommonChain
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.VirtualRetainedCommon
public import BDdGLeanFormalization.Geometry.ChartCoordinateRing
import all Mathlib.Data.List.Sort

/-! Executable finite-band acceptance and its computationally conditional
classification. Individual archive evaluations may be deferred. -/

namespace BDD.GeneralDegree

open CubicAlternative PacketData

@[expose] public section

/-- Archive routes with a proved geometric interpretation. Ordinary annotations
refer to the accompanying array of literal cubic plans. -/
inductive FiniteRoute
  | strict (record : RootRecord)
  | ordinary (record : RootLiteral)

def FiniteRoute.key : FiniteRoute → RootKey
  | .strict z => z.key
  | .ordinary z => z.key

def finiteOrdinaryEligible (plans : Array PlanLiteral) (i : ℕ) : Bool :=
  OrdinaryArchive.ordinaryChainCheck plans finishingSeedIds (i+1) i

def finiteMarkedOverride (plans : Array PlanLiteral) : OrdinaryArchive.ExtraOverride :=
  fun s step right link =>
    allMarkedOverride plans s step right link ||
    (forwardPeelOverride plans s step right link ||
    (fourTangentPeelOverride plans s step right link ||
    (singleCommonOverride plans (finiteOrdinaryEligible plans) s step right link ||
    (internalOrbitOverride plans s step right link ||
    (linkedFrozenOverride plans (finiteOrdinaryEligible plans) s step right link ||
      (forwardChainOverride plans (finiteOrdinaryEligible plans) s step right link ||
        (radialChainOverride plans (finiteOrdinaryEligible plans) s step right link ||
          (supportedLocalOverride plans s step right link ||
            (unmarkedQuarticOverride plans s step right link ||
              (forwardFamilyChainOverride plans (finiteOrdinaryEligible plans) s step right link ||
                (ordinaryRadialCopiesOverride plans s step right link ||
                  (retainedTangentCommonOverride plans (finiteOrdinaryEligible plans) s step right link ||
                    (complementaryRetainedCommonOverride plans (finiteOrdinaryEligible plans) s step right link ||
                      (tangentCommonArchiveOverride plans (finiteOrdinaryEligible plans) s step right link ||
                        virtualForwardOverride plans (finiteOrdinaryEligible plans) s step right link))))))))))))))

theorem finite_marked_override_sound {K : Type*} [Field K] [CharZero K]
    (h : ExtendedComputeOK) (plans : Array PlanLiteral)
    {s child : MixedState} {step : InternalStep} {right : RightSystem} {link : PlanLink}
    (hs : s.correlatedSupported = true) (core : step.checkCore s = some (child,right))
    (ok : finiteMarkedOverride plans s step right link = true)
    (left : Multiway.CorrelatedAchieves K child) : Multiway.CorrelatedAchieves K s := by
  have ordinary := fun i hi => OrdinaryArchive.ordinary_chain_sound (K := K) plans
    h.original h.cubicSeeds (show finiteOrdinaryEligible plans i = true from hi)
  simp only [finiteMarkedOverride,Bool.or_eq_true_iff] at ok
  rcases ok with marked | peel | four | common | orbit | frozen | chain | radial | localCube | quartic | family | copies | retainedCommon | complementaryCommon | commonChain | virtualForward
  · exact all_marked_override_sound h.original plans hs core marked left
  · exact forward_peel_override_sound h.original plans hs core peel left
  · exact four_tangent_peel_override_sound h.original plans hs core four left
  · exact single_common_override_sound plans ordinary hs core common left
  · exact internal_orbit_override_sound h.original plans hs core orbit left
  · exact linked_frozen_override_sound plans ordinary hs core frozen left
  · exact forward_chain_override_sound plans ordinary hs core chain left
  · exact radial_chain_override_sound plans ordinary hs core radial left
  · exact supported_local_override_sound h.original plans hs core localCube left
  · exact unmarked_quartic_override_sound h plans hs core quartic left
  · exact forward_family_chain_override_sound plans ordinary hs core family left
  · exact ordinary_radial_copies_override_sound h.original plans hs core copies left
  · exact retained_tangent_common_override_sound plans ordinary hs core retainedCommon left
  · exact complementary_retained_common_override_sound plans ordinary hs core complementaryCommon left
  · exact tangent_common_archive_override_sound plans ordinary hs core commonChain left
  · exact virtual_forward_override_sound plans ordinary hs core virtualForward left

def FiniteRoute.check (plans : Array PlanLiteral) : FiniteRoute → Bool
  | .strict z => z.checkCorrelatedClosed
  | .ordinary z =>
      z.quarticNodes.isEmpty &&
        OrdinaryArchive.annotatedRootCheck plans (finiteMarkedOverride plans)
          (finiteOrdinaryEligible plans) z

theorem FiniteRoute.sound {K : Type*} [Field K] [CharZero K]
    (h : ExtendedComputeOK) {plans : Array PlanLiteral} {route : FiniteRoute}
    (checked : route.check plans = true) : AchievesRoot K route.key := by
  cases route with
  | strict z => exact RootRecord.sound_correlated_closed h.original checked
  | ordinary z =>
    exact OrdinaryArchive.annotated_root_sound plans h.original
      (finite_marked_override_sound h plans)
      (fun _ hi => OrdinaryArchive.ordinary_chain_sound plans h.original h.cubicSeeds hi)
      (Bool.and_eq_true_iff.mp checked).2

/-- A quartic predecessor must certify an independent order by the existing
route checker, with enough tangents in an ambient space that fits. -/
def quarticDependencyCheck (plans : Array PacketData.PlanLiteral) (route : FiniteRoute)
    (n count : ℕ) : Bool :=
  let key := route.key
  decide (key.degree = 4 ∧ 4+key.height ≤ n ∧ count ≤ key.order ∧
    key.order*tangentSize 4 key.height ≤ replayCapacity 4 key.height) && route.check plans

theorem quartic_prefix_of_checked_route {K : Type u} [Field K] [CharZero K]
    (h : ExtendedComputeOK) {plans : Array PacketData.PlanLiteral} {route : FiniteRoute}
    {n count : ℕ} (ok : quarticDependencyCheck plans route n count = true) :
    ∃ T : Fin count → Submodule K (Fin n → K), (∀ i, Module.finrank K (T i) = 4) ∧
      iSupIndep (fun i => exteriorPower.wedgePiece (T i) 3) := by
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  simp only [quarticDependencyCheck,Bool.and_eq_true,decide_eq_true_eq,replayCapacity_eq] at ok
  obtain ⟨⟨degree,room,count_le,independent⟩,checked⟩ := ok
  have rank := FiniteRoute.sound (K := K) h checked
  have hk : route.key = ⟨4,route.key.height,route.key.order⟩ := by
    generalize hkey : route.key = key at degree ⊢
    cases key
    cases degree
    rfl
  exact quartic_prefix_of_achieves room count_le independent (hk ▸ rank)

/-- Runtime version of the critical orders, using the multiplicative binomial formula. -/
def fastCriticalKeys (k d : ℕ) : List RootKey :=
  let n := replayCapacity k d
  let t := tangentSize k d
  let lo := n/t
  let hi := (n+t-1)/t
  ⟨k,d,lo⟩ :: if lo = hi then [] else [⟨k,d,hi⟩]

theorem fastCriticalKeys_eq (k d : ℕ) : fastCriticalKeys k d = criticalKeys k d := by
  unfold fastCriticalKeys criticalKeys
  dsimp only [floorOrder, ceilOrder]
  rw [replayCapacity_eq]

/-- Every required ordinary key, computed from the proved finite-band bounds. -/
def fastOrdinaryFiniteKeys : List RootKey :=
  (((List.range 260).filter (4 ≤ ·)).flatMap fun k =>
    ((List.range (finiteCutoff k)).filter (k ≤ ·)).flatMap (fastCriticalKeys k)).filter
      fun key => decide ((key.degree,key.height) ≠ (4,4))

theorem fastOrdinaryFiniteKeys_eq : fastOrdinaryFiniteKeys = ordinaryFiniteKeys := by
  unfold fastOrdinaryFiniteKeys ordinaryFiniteKeys finiteKeys
  rw [show fastCriticalKeys = criticalKeys from funext fun k => funext (fastCriticalKeys_eq k)]

local instance : BEq RootKey := ⟨fun a b => decide (a = b)⟩
local instance : LawfulBEq RootKey where
  eq_of_beq := of_decide_eq_true
  rfl := decide_eq_true rfl

def replayKeyLE (a b : RootKey) : Bool :=
  decide (a.degree < b.degree ∨ a.degree = b.degree ∧
    (a.height < b.height ∨ a.height = b.height ∧ a.order ≤ b.order))

/-- Exact coverage via a sublist check on sorted key lists. The supplied
routes can be in any order, and duplicates cannot hide a missing key. -/
def checkReplayCoverage (available : List RootKey) : Bool :=
  (fastOrdinaryFiniteKeys.mergeSort replayKeyLE).isSublist (available.mergeSort replayKeyLE)

theorem checkReplayCoverage_sound {available : List RootKey}
    (h : checkReplayCoverage available = true) : ordinaryFiniteKeys ⊆ available := by
  intro key hk
  have hs := (List.isSublist_iff_sublist.mp h).subset
  apply (List.mergeSort_perm available replayKeyLE).mem_iff.mp
  apply hs
  exact (List.mergeSort_perm fastOrdinaryFiniteKeys replayKeyLE).mem_iff.mpr (fastOrdinaryFiniteKeys_eq ▸ hk)

/-- The finite premise checks each route and coverage including existing chunks. -/
def checkFiniteArchive (plans : Array PlanLiteral) (routes : List FiniteRoute) : Bool :=
  routes.all (FiniteRoute.check plans) && checkReplayCoverage (finishingKeys ++ routes.map FiniteRoute.key)

theorem finite_achieves_of_checked_archive (K : Type*) [Field K] [CharZero K]
    (h : ExtendedComputeOK) {plans : Array PlanLiteral} {routes : List FiniteRoute}
    (checked : checkFiniteArchive plans routes = true) :
    ∀ key ∈ finiteKeys, (key.degree,key.height) ≠ (4,4) → AchievesRoot K key := by
  obtain ⟨passes, coverage⟩ := Bool.and_eq_true_iff.mp checked
  intro key hk he
  have hm := checkReplayCoverage_sound coverage (mem_ordinaryFiniteKeys.mpr ⟨hk,he⟩)
  rcases List.mem_append.mp hm with earlier | fresh
  · rw [← finishingChunks_keys K h] at earlier
    obtain ⟨chunk,_,inChunk⟩ := List.mem_flatMap.mp earlier
    exact chunk.sound key inChunk
  · obtain ⟨route,hr,rfl⟩ := List.mem_map.mp fresh
    exact FiniteRoute.sound h (List.all_eq_true.mp passes route hr)

theorem classification_of_checked_archive (K : Type*) [Field K] [CharZero K]
    (h : ExtendedComputeOK) {plans : Array PlanLiteral} {routes : List FiniteRoute}
    (checked : checkFiniteArchive plans routes = true)
    (k d r : ℕ) (hk : 3 ≤ k) (hd : 3 ≤ d) :
    fullGenericRank K (k-1) (k+d) r = expectedRank k d r :=
  classification_of_finite_achieves K h.original (finite_achieves_of_checked_archive K h checked)
    k d r hk hd

theorem secant_cone_of_checked_archive (K : Type*) [Field K] [CharZero K]
    (h : ExtendedComputeOK) {plans : Array PlanLiteral} {routes : List FiniteRoute}
    (checked : checkFiniteArchive plans routes = true)
    (k d r : ℕ) (hk : 3 ≤ k) (hd : 3 ≤ d) :
    ringKrullDim (BDD.Geometry.secantConeCoordinateRing K (k-1) (k+d) r) = expectedRank k d r :=
  secant_cone_of_finite_achieves K h.original (finite_achieves_of_checked_archive K h checked)
    k d r hk hd

open BDD.Geometry in
/-- The classification on every normalized basic chart of the projective secant closure. -/
theorem projective_chart_of_checked_archive (K : Type*) [Field K] [CharZero K]
    (h : ExtendedComputeOK) {plans : Array PlanLiteral} {routes : List FiniteRoute}
    (checked : checkFiniteArchive plans routes = true)
    {k d r : ℕ} (hk : 3 ≤ k) (hd : 3 ≤ d) (hr : 0 < r)
    (t : Set.powersetCard (Fin (k+d)) (k-1+1)) :
    ringKrullDim (MvPolynomial (Set.powersetCard (Fin (k+d)) (k-1+1)) K ⧸
      pointIdeal (projectiveChartImage
        (projectiveClosure (projectivize (affineSecantPoints K (k-1) (k+d) r))) t)) + 1 =
      expectedRank k d r := by
  rw [projectiveSecant_chart_dimension_add_one K (by omega) hr,
    classification_of_checked_archive K h checked k d r hk hd]

end
end BDD.GeneralDegree
