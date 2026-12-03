module

public import BDdGLeanFormalization.GeneralDegree.ArchivedMatrices.Registry
public import BDdGLeanFormalization.GeneralDegree.FinalAssembly
public import BDdGLeanFormalization.GeneralDegree.FixedRectangular.FixedPilots
public import BDdGLeanFormalization.GeneralDegree.HistoricalOrdinary04
public import BDdGLeanFormalization.GeneralDegree.HistoricalFunnel05
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.Gr57Floor
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.Gr43ReverseReplay
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.Gr40Replay
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.Gr253Replay
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.EnhancedReplay
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.Frozen332Replay
public import BDdGLeanFormalization.GeneralDegree.StrictHistorical.Batch00
public import BDdGLeanFormalization.GeneralDegree.StrictHistorical.Batch01
public import BDdGLeanFormalization.GeneralDegree.StrictHistorical.Batch02
public import BDdGLeanFormalization.GeneralDegree.StrictHistorical.Batch03
public import BDdGLeanFormalization.GeneralDegree.StrictHistorical.Batch04
import Mathlib.Tactic

/-! # Consolidated numerical boundary and currently proved finite chunks -/

namespace BDD.GeneralDegree

open ArchivedMatrices CubicAlternative StrictHistorical

@[expose] public section

/-- Seed IDs used by the selected cubic archive. The other seed assertions
remain available in the original registry for other routes. -/
def finishingSeedIds : List ℕ :=
  [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,
    25,26,27,28,29,30,31,32,33,35,37,38,41,42,43,44,45,46,48,49,51,52,53]

/-- The fixed extended numerical boundary. Each field refers only to
explicit matrix ranks already defined by the indicated literal registry. -/
structure ExtendedComputeOK : Prop where
  original : BDD.Computations.ComputeOK
  archived : ArchivedRanksOK
  cubicSeeds : SeedsOK finishingSeedIds

/-- Earlier finite rank proofs included in this assembly. -/
def earlierFiniteKeys : List RootKey := [
  ⟨4,36,630⟩, ⟨4,36,631⟩, ⟨4,249,167197⟩, ⟨4,376,568209⟩,
  ⟨4,376,568210⟩, ⟨4,378,577247⟩, ⟨4,381,590981⟩, ⟨4,386,614352⟩,
  ⟨4,412,745864⟩, ⟨4,412,745865⟩, ⟨4,433,864842⟩, ⟨4,433,864843⟩,
  ⟨4,651,2917164⟩, ⟨4,651,2917165⟩, ⟨5,44,8628⟩, ⟨5,44,8629⟩,
  ⟨6,23,3417⟩, ⟨9,12,2696⟩, ⟨9,12,2697⟩, ⟨10,16,32992⟩,
  ⟨10,16,32993⟩, ⟨11,11,5782⟩, ⟨11,11,5783⟩, ⟨11,12,10166⟩,
  ⟨12,12,18649⟩, ⟨12,12,18650⟩, ⟨13,14,109608⟩, ⟨13,14,109609⟩,
  ⟨14,16,646323⟩, ⟨19,21,328206021⟩, ⟨29,39,12147518832856376⟩, ⟨29,39,12147518832856377⟩,
  ⟨32,68,65692467317029975911909⟩, ⟨32,68,65692467317029975911910⟩]

theorem earlierFiniteKeys_sound (K : Type*) [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) (hs : SeedsOK finishingSeedIds) {key : RootKey}
    (hk : key ∈ earlierFiniteKeys) : AchievesRoot K key := by
  have hs40 : SeedsOK gr4_40SeedIds := fun i hi => hs i
    ((show gr4_40SeedIds ⊆ finishingSeedIds by decide +kernel) hi)
  simp only [earlierFiniteKeys, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gr4_40_floor hc hs40
  · exact gr4_40_ceil hc hs40
  · exact gr4_253_167197 hc
  · exact achieves_pilot376 K hc
  · exact achieves_pilot376Ceil K hc
  · exact achieves_record378 K hc
  · exact gr4_385_590981 hc
  · exact gr4_390_614352 hc
  · exact FixedRectangular.Pilots.root_4_412_745864_fixed_achieves hc
  · exact FixedRectangular.Pilots.root_4_412_745865_fixed_achieves hc
  · exact FixedRectangular.Pilots.root_4_433_864842_fixed_achieves hc
  · exact FixedRectangular.Pilots.root_4_433_864843_fixed_achieves hc
  · exact FixedRectangular.Pilots.root_4_651_2917164_fixed_achieves hc
  · exact FixedRectangular.Pilots.root_4_651_2917165_fixed_achieves hc
  · exact gr5_49_floor hc
  · exact gr5_49_ceil hc
  · exact gr6_29_floor hc
  · exact achieves_pilot_9_12_2696 K hc
  · exact achieves_pilot_9_12_2697 K hc
  · exact FixedRectangular.Pilots.root_10_16_32992_fixed_achieves hc
  · exact FixedRectangular.Pilots.root_10_16_32993_fixed_achieves hc
  · exact FixedRectangular.Pilots.root_11_11_5782_fixed_achieves hc
  · exact FixedRectangular.Pilots.root_11_11_5783_fixed_achieves hc
  · exact achieves_pilot_11_12_10166 K hc
  · exact FixedRectangular.Pilots.root_12_12_18649_fixed_achieves hc
  · exact FixedRectangular.Pilots.root_12_12_18650_fixed_achieves hc
  · exact FixedRectangular.Pilots.root_13_14_109608_fixed_achieves hc
  · exact FixedRectangular.Pilots.root_13_14_109609_fixed_achieves hc
  · exact FixedRectangular.Pilots.root_14_16_646323_fixed_achieves hc
  · exact FixedRectangular.Pilots.root_19_21_328206021_fixed_achieves hc
  · exact FixedRectangular.Pilots.root_29_39_12147518832856376_fixed_achieves hc
  · exact FixedRectangular.Pilots.root_29_39_12147518832856377_fixed_achieves hc
  · exact FixedRectangular.Pilots.root_32_68_65692467317029975911909_fixed_achieves hc
  · exact FixedRectangular.Pilots.root_32_68_65692467317029975911910_fixed_achieves hc

def earlierFiniteChunk (K : Type*) [Field K] [CharZero K] (h : ExtendedComputeOK) :
    RankChunk (AchievesRoot K) :=
  ⟨earlierFiniteKeys, fun _ => earlierFiniteKeys_sound K h.original h.cubicSeeds⟩

def floor57RankChunk (K : Type*) [Field K] [CharZero K] (h : ExtendedComputeOK) :
    RankChunk (AchievesRoot K) where
  keys := [⟨4,53,1854⟩]
  sound := fun key hk => by
    obtain rfl : key = ⟨4,53,1854⟩ := List.mem_singleton.mp hk
    exact gr57_floor h.original fun i hi => h.cubicSeeds i
      ((show PacketData.Floor57.floorSeedIds ⊆ finishingSeedIds by decide +kernel) hi)

def gr43RankChunk (K : Type*) [Field K] [CharZero K] (h : ExtendedComputeOK) :
    RankChunk (AchievesRoot K) where
  keys := [⟨4,39,786⟩]
  sound := fun key hk => by
    obtain rfl : key = ⟨4,39,786⟩ := List.mem_singleton.mp hk
    exact gr43_786 h.original fun i hi => h.cubicSeeds i
      ((show gr4_43SeedIds ⊆ finishingSeedIds by decide +kernel) hi)

def frozen332RankChunk (K : Type*) [Field K] [CharZero K] (h : ExtendedComputeOK) :
    RankChunk (AchievesRoot K) where
  keys := [⟨4,332,392499⟩]
  sound := fun key hk => by
    obtain rfl : key = ⟨4,332,392499⟩ := List.mem_singleton.mp hk
    exact frozen_4_332_392499_root h.original

/-- The current ledger of proved rank chunks. Each list entry has a proof of
its exact key-level rank implication. -/
def finishingChunks (K : Type*) [Field K] [CharZero K] (h : ExtendedComputeOK) :
    List (RankChunk (AchievesRoot K)) :=
  [provedDirectRankChunk K, archivedRankChunk K h.archived, earlierFiniteChunk K h, floor57RankChunk K h, gr43RankChunk K h, frozen332RankChunk K h,
    Batch00Chunk K h.original, Batch01Chunk K h.original, Batch02Chunk K h.original,
    Batch03Chunk K h.original, Batch04Chunk K h.original]

/-- Covered keys so far, independently of the values of the rank premises. -/
def finishingKeys : List RootKey :=
  provedDirectKeys ++ archivedRootKeys ++ earlierFiniteKeys ++ [⟨4,53,1854⟩, ⟨4,39,786⟩, ⟨4,332,392499⟩] ++
    Batch00Records.map RootRecord.key ++ Batch01Records.map RootRecord.key ++
    Batch02Records.map RootRecord.key ++ Batch03Records.map RootRecord.key ++ Batch04Records.map RootRecord.key

theorem finishingChunks_keys (K : Type*) [Field K] [CharZero K] (h : ExtendedComputeOK) :
    (finishingChunks K h).flatMap RankChunk.keys = finishingKeys := by
  simp [finishingChunks, finishingKeys, provedDirectRankChunk, archivedRankChunk, earlierFiniteChunk,
    floor57RankChunk, Batch00Chunk, Batch01Chunk, Batch02Chunk, Batch03Chunk,
    Batch04Chunk, gr43RankChunk, frozen332RankChunk, strictRankChunk]

def finishingOpenKeys : List RootKey := missingFiniteKeys finishingKeys

/-- This assembly still requires a genuine proof chunk for all outstanding
finite keys. The numerical bundle alone has not yet been shown sufficient. -/
theorem classification_of_remaining_chunk (K : Type*) [Field K] [CharZero K] (h : ExtendedComputeOK)
    (remaining : RankChunk (AchievesRoot K)) (cover : finishingOpenKeys ⊆ remaining.keys)
    (k d r : ℕ) (hk : 3 ≤ k) (hd : 3 ≤ d) :
    fullGenericRank K (k-1) (k+d) r = expectedRank k d r :=
  classification_of_finite_achieves K h.original
    (finite_achieves_of_chunks (finishingChunks K h) remaining (by
      rwa [finishingChunks_keys])) k d r hk hd

theorem secant_cone_of_remaining_chunk (K : Type*) [Field K] [CharZero K] (h : ExtendedComputeOK)
    (remaining : RankChunk (AchievesRoot K)) (cover : finishingOpenKeys ⊆ remaining.keys)
    (k d r : ℕ) (hk : 3 ≤ k) (hd : 3 ≤ d) :
    ringKrullDim (BDD.Geometry.secantConeCoordinateRing K (k-1) (k+d) r) = expectedRank k d r := by
  rw [BDD.Geometry.secantCone_dimension, classification_of_remaining_chunk K h remaining cover k d r hk hd]

end
end BDD.GeneralDegree
