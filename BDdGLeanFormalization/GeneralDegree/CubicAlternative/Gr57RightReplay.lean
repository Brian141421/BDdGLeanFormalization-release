module

public import BDdGLeanFormalization.GeneralDegree.FiniteReplay
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.Gr57ReverseReplay
import Mathlib.Tactic

open Module exteriorPower exteriorPower.Hyperplane ExteriorSquare

namespace BDD.GeneralDegree.CubicAlternative

open Multiway Multiway.Pilots PacketData UnitTransfer FixedRectangular

@[expose] public section

universe u

set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

/-- The actual four-pair radial group in source 9108, obtained from the
archived ordinary prefix and a retained radial peel. -/
theorem gr57_radial_cubic {K : Type u} [Field K] [CharZero K]
    (hs : SeedRankOK (33 : Fin 54)) :
    CubicMixedRank (radialCubicSpace K (s := 4) (n := 54) (by decide) (by decide))
      103 49 1496 24602 := by
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hp : OrdinaryCubicIndependent K 53 107 49 0 :=
    ordinary_seed_cover_of_rank 33 hs (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have w := forward_radial_frozen_prefix (K := K) (s := 4) (m := 45) (a := 103) (c := 49)
    (b := 1158) (R := 18256) (by decide) (by decide) (by decide) hp (by decide +kernel)
    (by rw [Nat.choose_eq_fast_choose]; decide +kernel)
  obtain ⟨e,he⟩ := radialCubicSpace_related (K := K) (s := 4) (n := 53) (m := 45)
    (by decide) (by decide) (by decide)
  have h := w.map_equiv e
  rw [he] at h
  exact radial_peel_of_child (K := K) (s := 4) (n := 53) (a := 103) (c := 49) (b := 1158)
    (x := 338) (by decide) (by decide) h
    (by rw [Nat.choose_eq_fast_choose]; decide +kernel)
    (by rw [Nat.choose_eq_fast_choose]; decide +kernel)

private def gr57RightTail : MixedPath :=
  match PacketData.root_4_53_1855.rightPath with
  | .split _ _ (.split _ _ path) => path
  | path => path

private theorem gr57_right_tail {K : Type u} [Field K] [CharZero K]
    (hc : ExtendedComputeOK) : CorrelatedAchieves K gr57RightTail.state :=
  OrdinaryArchive.annotated_sound allPlans hc.original
    (extra := finiteMarkedOverride allPlans) (eligible := finiteOrdinaryEligible allPlans)
    (finite_marked_override_sound hc allPlans)
    (fun _ hi => OrdinaryArchive.ordinary_chain_sound allPlans hc.original hc.cubicSeeds hi)
    (p := gr57RightTail) (links := PacketData.root_4_53_1855.links.filter (!·.leftSide))
    (index := 2) (by decide +kernel)

private def gr57RadialStep : InternalStep := ⟨1496,202,0⟩
private def gr57RadialRight : RightSystem := ⟨24804,[(103,154),(1496,4),(49,52),(1,208)],202,0⟩

private abbrev gr57RadialProjections : List (BlockMultiplicity × Projection) :=
  [⟨⟨.reverseMulti 4,1⟩,⟨208,0,208,false⟩⟩]

private theorem gr57_single_cubic {K H : Type u} [Field K] [AddCommGroup H] [Module K H]
    {ps : List (BlockMultiplicity × Projection)} (i : Fin ps.length)
    (nonempty : 0 < (ps.get i).1.count) (unique : ∀ j : Fin ps.length, j = i)
    (Q : Fin ps.length → Submodule K (⋀[K]^3 H)) {a c b r : ℕ}
    (h : CubicMixedRank (Q i) a c b r) :
    CubicOrbitRank (fun z : ProjectionSlots ps => Q z.1) a c b r := by
  have w := (cubicOrbitRank_unit_iff _).mpr h
  have out := cubic_orbit_rank_pullback (fun _ : ProjectionSlots ps => ())
    (fun _ => ⟨⟨i,⟨0,nonempty⟩⟩,rfl⟩) _ w
  have eq : (fun z : ProjectionSlots ps => Q z.1) = fun _ => Q i :=
    funext fun z => congrArg Q (unique z.1)
  rw [eq]
  exact out

/-- The second marked right step of the Gr(4,57) record, with its actual
radial geometry and the accepted historical suffix. -/
theorem gr57_right_radial {K : Type u} [Field K] [CharZero K]
    (hc : ExtendedComputeOK) : CorrelatedAchieves K root_4_53_1855_right_child := by
  obtain ⟨M,model⟩ := directReverseRadial_model (K := K) (H := Coord K 54) (s := 4) (h := 51)
    (by decide) (by decide) (finrank_coord K 54)
  have rel := (radialCubicSpace_related (K := K) (s := 4) (n := 54) (m := 46)
    (by decide) (by decide) (by decide)).symm.trans (model 46 (by decide))
  obtain ⟨e,he⟩ := rel
  have w := (gr57_radial_cubic (K := K) (hc.cubicSeeds 33 (by decide +kernel))).map_equiv e
  rw [he] at w
  have checked : gr57RadialStep.checkCore root_4_53_1855_right_child =
      some (gr57RightTail.state,gr57RadialRight) := by decide +kernel
  have left := gr57_right_tail (K := K) hc
  change CorrelatedAchieves K (⟨4,51,1599,251,[⟨.reverseMulti 4,1⟩],.cone,true,0⟩ : MixedState)
  have hp : root_4_53_1855_right_child.projections = some gr57RadialProjections := rfl
  let N (i : Fin gr57RadialProjections.length) : SplitModel K (Coord K 54) _ _
      (correlatedTemplateAt K 4 51 .cone true (gr57RadialProjections.get i).1.block)
      (correlatedTemplateAt K 4 50 .cone true (gr57RadialProjections.get i).1.block)
      (gr57RadialProjections.get i).2.right (gr57RadialProjections.get i).2.continues := by
    have eq : i = (0 : Fin gr57RadialProjections.length) := Fin.eq_zero i
    subst i
    exact M
  have wr : CubicMixedRank (N 0).right 103 49 1496 24602 := w
  exact sound_direct_cubic_model (ps := gr57RadialProjections) (rank := 24602)
    (by decide +kernel) hp checked N (by decide +kernel)
    (gr57_single_cubic (ps := gr57RadialProjections) 0 (by decide)
      (fun j => Fin.eq_zero j) (fun i => (N i).right) wr) left


private noncomputable def gr57TangentPlacement (K : Type u) [Field K]
    (n : ℕ) (room : 8 ≤ n) : ((Ax 4 → K) × K) →ₗ[K] Coord K (n+1) :=
  (splitLast (K := K) n).toLinearMap.comp
    ((coordinatePairMap (s := 4) room).prodMap LinearMap.id)

private theorem gr57TangentPlacement_injective (K : Type u) [Field K]
    (n : ℕ) (room : 8 ≤ n) :
    Function.Injective (gr57TangentPlacement K n room) := by
  apply (splitLast (K := K) n).injective.comp
  intro x y h
  exact Prod.ext (coordinatePairMap_injective room (congrArg Prod.fst h))
    (show (((coordinatePairMap (K := K) room).prodMap LinearMap.id) x).2 =
      (((coordinatePairMap (K := K) room).prodMap LinearMap.id) y).2 from congrArg Prod.snd h)

private theorem gr57_tangent_initial {K : Type u} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) :
    CubicMixedRank (retainedCubic (multiGraph K 4).planes (gr57TangentPlacement K 48 (by decide)))
      122 1 0 17537 := by
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have prefixRank : OrdinaryCubicIndependent K 48 122 5 0 :=
    ordinary_cubic_prefix_of_computations hc (by decide)
      (by rw [Nat.choose_eq_fast_choose]; decide +kernel) (Or.inl rfl)
  let f : ((Ax 4 → K) × K) →ₗ[K] ((Fin 48 → K) × K) :=
    (coordinatePairMap (s := 4) (n := 48) (by decide)).prodMap LinearMap.id
  have he : retainedCubic (multiGraph K 4).planes f =
      transverseTangentGroup (coordinatePairPlanes K (s := 4) (n := 48) (by decide)) := by
    rw [retainedCubic,transverseTangentGroup]
    apply iSup_congr
    intro i
    have eq : (multiGraph K 4).planes i = outside (forwardPlanes K i) 0 := rfl
    rw [eq]
    change wedgePiece ((outside (forwardPlanes K i) 0).map
      ((coordinatePairMap (K := K) (s := 4) (n := 48) (by decide)).prodMap
        (LinearMap.id : K →ₗ[K] K))) 2 = _
    rw [outside_map_pairPlacement,coordinatePairMap_planes]
  have w : CubicMixedRank (retainedCubic (multiGraph K 4).planes f) 122 1 0 17537 := by
    rw [he]
    exact coordinate_common_line_of_child (m := 48) (s := 4) (a := 122) (c := 1) (b := 0)
      (x := 0) (by decide) (by decide) (by decide) (by decide)
      (by rw [Nat.choose_eq_fast_choose]; decide +kernel)
      (by rw [Nat.choose_eq_fast_choose]; decide +kernel) prefixRank
  simpa only [retainedCubic_map,gr57TangentPlacement,f] using w.map_equiv (splitLast (K := K) 48)

private theorem gr57_tangent_peel {K : Type u} [Field K] [Infinite K] {n b x r : ℕ}
    (room : 15 ≤ n)
    (square : 3*(122+x+4)+1 ≤ (n+1).choose 2)
    (cap : r+x ≤ (n+1).choose 3)
    (h : CubicMixedRank (retainedCubic (multiGraph K 4).planes
      (gr57TangentPlacement K n (by omega))) 122 1 b r) :
    CubicMixedRank (retainedCubic (multiGraph K 4).planes
      (gr57TangentPlacement K (n+1) (by omega))) 122 1 (b+x) (r+x+(3*(122+x+4)+1)) := by
  let f := gr57TangentPlacement K n (by omega)
  have fi := gr57TangentPlacement_injective K n (by omega)
  have hn : n-5+6 = n+1 := by omega
  have w := retained_tangent_peel (m := n-5) (by omega)
    ((finrank_coord K _).trans hn.symm) (by omega)
    (hn.symm ▸ square) f fi (hn.symm ▸ cap) h
  exact retainedCubic_transport (multiGraph K 4).planes _ _ (splitLast (K := K) (n+1))
    (LinearMap.inl_injective.comp fi) (gr57TangentPlacement_injective K (n+1) (by omega)) w

private theorem gr57_tangent_replay_49 {K : Type u} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) :
    CubicMixedRank (retainedCubic (multiGraph K 4).planes
      (gr57TangentPlacement K 49 (by decide))) 122 1 21 18000 := by
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  exact gr57_tangent_peel (n := 48) (b := 0) (x := 21) (r := 17537) (by decide)
    (by rw [Nat.choose_eq_fast_choose]; decide +kernel)
    (by rw [Nat.choose_eq_fast_choose]; decide +kernel) (gr57_tangent_initial hc)

private theorem gr57_tangent_replay_50 {K : Type u} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) :
    CubicMixedRank (retainedCubic (multiGraph K 4).planes
      (gr57TangentPlacement K 50 (by decide))) 122 1 303 19507 := by
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  exact gr57_tangent_peel (n := 49) (b := 21) (x := 282) (r := 18000) (by decide)
    (by rw [Nat.choose_eq_fast_choose]; decide +kernel)
    (by rw [Nat.choose_eq_fast_choose]; decide +kernel) (gr57_tangent_replay_49 hc)

private theorem gr57_tangent_replay_51 {K : Type u} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) :
    CubicMixedRank (retainedCubic (multiGraph K 4).planes
      (gr57TangentPlacement K 51 (by decide))) 122 1 601 21078 := by
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  exact gr57_tangent_peel (n := 50) (b := 303) (x := 298) (r := 19507) (by decide)
    (by rw [Nat.choose_eq_fast_choose]; decide +kernel)
    (by rw [Nat.choose_eq_fast_choose]; decide +kernel) (gr57_tangent_replay_50 hc)

private theorem gr57_tangent_replay_52 {K : Type u} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) :
    CubicMixedRank (retainedCubic (multiGraph K 4).planes
      (gr57TangentPlacement K 52 (by decide))) 122 1 916 22717 := by
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  exact gr57_tangent_peel (n := 51) (b := 601) (x := 315) (r := 21078) (by decide)
    (by rw [Nat.choose_eq_fast_choose]; decide +kernel)
    (by rw [Nat.choose_eq_fast_choose]; decide +kernel) (gr57_tangent_replay_51 hc)

private theorem gr57_tangent_replay_53 {K : Type u} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) :
    CubicMixedRank (retainedCubic (multiGraph K 4).planes
      (gr57TangentPlacement K 53 (by decide))) 122 1 1249 24428 := by
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  exact gr57_tangent_peel (n := 52) (b := 916) (x := 333) (r := 22717) (by decide)
    (by rw [Nat.choose_eq_fast_choose]; decide +kernel)
    (by rw [Nat.choose_eq_fast_choose]; decide +kernel) (gr57_tangent_replay_52 hc)

private theorem gr57_tangent_replay_54 {K : Type u} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) :
    CubicMixedRank (retainedCubic (multiGraph K 4).planes
      (gr57TangentPlacement K 54 (by decide))) 122 1 1599 26207 := by
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  exact gr57_tangent_peel (n := 53) (b := 1249) (x := 350) (r := 24428) (by decide)
    (by rw [Nat.choose_eq_fast_choose]; decide +kernel)
    (by rw [Nat.choose_eq_fast_choose]; decide +kernel) (gr57_tangent_replay_53 hc)

/-- The actual four-plane tangent background in source 9106. The six
literal cofactor allocations retain the whole tangent block. -/
theorem gr57_tangent_cubic {K : Type u} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) :
    CubicMixedRank
      (cubicGroup (H := Fin 46 → K) (markedTangentPlanes K (s := 4) (by decide)))
      122 1 1599 26207 := by
  let H := ((Ax 4 → K) × K) × (Fin 46 → K)
  let d : Coord K 55 ≃ₗ[K] H :=
    LinearEquiv.ofFinrankEq _ _ (by
      rw [finrank_coord]
      change _ = finrank K (((Ax 4 → K) × K) × (Fin 46 → K))
      rw [Module.finrank_prod,Module.finrank_prod,finrank_coord,finrank_coord,Module.finrank_self])
  let f := gr57TangentPlacement K 54 (by decide)
  let g := LinearMap.inl K ((Ax 4 → K) × K) (Fin 46 → K)
  have w : CubicMixedRank (retainedCubic (multiGraph K 4).planes g) 122 1 1599 26207 :=
    retainedCubic_transport (multiGraph K 4).planes f g d
      (gr57TangentPlacement_injective K 54 (by decide)) LinearMap.inl_injective
      (gr57_tangent_replay_54 hc)
  have eq : retainedCubic (multiGraph K 4).planes g =
      cubicGroup (H := Fin 46 → K) (markedTangentPlanes K (s := 4) (by decide)) := by
    rw [retainedCubic,cubicGroup]
    apply iSup_congr
    intro i
    rfl
  rwa [eq] at w

private abbrev gr57TangentProjections : List (BlockMultiplicity × Projection) :=
  [⟨⟨.reverseMulti 4,1⟩,⟨812,208,604,true⟩⟩]

/-- The first marked right step of the Gr(4,57) record, including the
signed positive offset of 101. -/
theorem gr57_right_tangent {K : Type u} [Field K] [CharZero K]
    (hc : ExtendedComputeOK) : CorrelatedAchieves K root_4_53_1855_right := by
  obtain ⟨M,model⟩ := directReverseTangent_model (K := K) (H := Coord K 55) (s := 4) (h := 52)
    (by decide) (by decide) (by decide) (finrank_coord K 55)
  obtain ⟨e,he⟩ := model 46 (by decide)
  have w := (gr57_tangent_cubic (K := K) hc.original).map_equiv e
  rw [he] at w
  have hp : root_4_53_1855_right.projections = some gr57TangentProjections := rfl
  let N (i : Fin gr57TangentProjections.length) : SplitModel K (Coord K 55) _ _
      (correlatedTemplateAt K 4 52 .tangent true (gr57TangentProjections.get i).1.block)
      (correlatedTemplateAt K 4 51 .cone true (gr57TangentProjections.get i).1.block)
      (gr57TangentProjections.get i).2.right (gr57TangentProjections.get i).2.continues := by
    have eq : i = (0 : Fin gr57TangentProjections.length) := Fin.eq_zero i
    subst i
    exact M
  have wr : CubicMixedRank (N 0).right 122 1 1599 26207 := w
  exact sound_direct_cubic_model (ps := gr57TangentProjections) (rank := 26207)
    (by decide +kernel) hp root_4_53_1855_right_core N (by decide +kernel)
    (gr57_single_cubic (ps := gr57TangentProjections) 0 (by decide)
      (fun j => Fin.eq_zero j) (fun i => (N i).right) wr) (gr57_right_radial hc)

/-- The final historical ordinary key, proved under the existing finite
rank registry with no additional rank inputs. -/
theorem historical_root_4_53_1855 (K : Type u) [Field K] [CharZero K]
    (hc : ExtendedComputeOK) : AchievesRoot K ⟨4,53,1855⟩ :=
  RootStep.sound_correlated root_4_53_1855_checked
    (gr57_left_internal hc.original (hc.cubicSeeds 53 (by decide +kernel))) (gr57_right_tangent hc)

end
end BDD.GeneralDegree.CubicAlternative
