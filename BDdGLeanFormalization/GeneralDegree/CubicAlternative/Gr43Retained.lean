module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.RetainedGeometry
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.RadialSeedPrefix
import Mathlib.Tactic

open Module Set exteriorPower exteriorPower.Hyperplane ExteriorSquare

namespace BDD.GeneralDegree.CubicAlternative

open Multiway PacketData

@[expose] public section

set_option maxRecDepth 65536

universe u
variable {K : Type u} [Field K]

/-- Place the forward axes on the first ordered coordinate pairs. -/
noncomputable def coordinatePairMap {s n : ℕ} (hs : 2*s ≤ n) : (Ax s → K) →ₗ[K] (Fin n → K) :=
  forwardRowsMap (fun i j => Pi.basisFun K (Fin n) (coordinatePairRows hs ⟨i,j⟩))

theorem coordinatePairMap_planes {s n : ℕ} (hs : 2*s ≤ n) (i : Fin s) :
    (forwardPlanes K i).map (coordinatePairMap hs) = coordinatePairPlanes K hs i :=
  forwardRowsMap_planes _ _

theorem coordinatePairMap_injective {s n : ℕ} (hs : 2*s ≤ n) :
    Function.Injective (coordinatePairMap (K := K) hs) := by
  apply forwardRowsMap_injective
  let e := (Equiv.sigmaEquivProd (Fin s) (Fin 2)).symm.toEmbedding.trans (coordinatePairRows hs)
  exact (Pi.basisFun K (Fin n)).linearIndependent.comp e e.injective

variable {A H : Type u} [AddCommGroup A] [Module K A] [AddCommGroup H] [Module K H]

/-- The common line is unchanged by an ordered map of its pair coordinates. -/
theorem outside_map_pairPlacement (P : Submodule K A) (f : A →ₗ[K] H) :
    (outside P 0).map (f.prodMap (LinearMap.id : K →ₗ[K] K)) = outside (P.map f) 0 := by
  simp only [outside,Submodule.map_sup,Submodule.map_span,Set.image_singleton,← Submodule.map_comp]
  congr 1
  · congr 1
    ext x
    simp

abbrev Gr43TangentAmbient (K : Type u) := (Fin 37 → K) × K
abbrev Gr43RadialAmbient (K : Type u) := (Ax 3 → K) × (Fin 32 → K)

noncomputable def gr43TangentPlacement (K : Type u) [Field K] :
    ((Ax 3 → K)×K) →ₗ[K] Gr43TangentAmbient K :=
  (coordinatePairMap (K := K) (s := 3) (n := 37) (by decide)).prodMap LinearMap.id

theorem gr43TangentPlacement_injective (K : Type u) [Field K] :
    Function.Injective (gr43TangentPlacement K) := by
  intro x y h
  exact Prod.ext (coordinatePairMap_injective (by decide) (congrArg Prod.fst h))
    (show (gr43TangentPlacement K x).2 = (gr43TangentPlacement K y).2 from congrArg Prod.snd h)

def gr43RadialPlacement (K : Type u) [Field K] : (Ax 3 → K) →ₗ[K] Gr43RadialAmbient K :=
  LinearMap.inl K _ _

theorem gr43TangentInitial (hc : BDD.Computations.ComputeOK) [CharZero K] :
    CubicMixedRank (retainedCubic (multiGraph K 3).planes (gr43TangentPlacement K)) 64 8 115 7838 := by
  have he : retainedCubic (multiGraph K 3).planes (gr43TangentPlacement K) = transverseTangentGroup
      (coordinatePairPlanes K (s := 3) (n := 37) (by decide)) := by
    rw [retainedCubic,transverseTangentGroup]
    apply iSup_congr
    intro i
    change wedgePiece ((outside (forwardPlanes K i) 0).map
      ((coordinatePairMap (by decide : 2*3 ≤ 37)).prodMap LinearMap.id)) 2 = _
    rw [outside_map_pairPlacement,coordinatePairMap_planes]
  rw [he]
  exact plan8712 hc

theorem gr43RadialInitial [CharZero K] (hs : SeedRankOK (22 : Fin 54)) :
    CubicMixedRank (retainedCubic (forwardPlanes K) (gr43RadialPlacement K)) 54 33 243 7992 := by
  have he : retainedCubic (forwardPlanes K) (gr43RadialPlacement K) =
      forwardRadialGroup K (s := 3) (by decide) 32 := by
    rw [retainedCubic,forwardRadialGroup]
    exact iSup_congr fun i => congrArg (fun U => wedgePiece U 2)
      (((forwardTuple K (s := 3) (by decide)).withComplement_planes 32 i)).symm
  rw [he]
  exact plan8716 hs

private theorem retainInl_injective (f : A →ₗ[K] H) (hf : Function.Injective f) :
    Function.Injective (retainInl f) := LinearMap.inl_injective.comp hf

set_option maxHeartbeats 600000

theorem plan8713 [CharZero K] (hc : BDD.Computations.ComputeOK) :
    CubicMixedRank (retainedCubic (multiGraph K 3).planes (retainInl (gr43TangentPlacement K)))
      allPlans[84]!.spec.a allPlans[84]!.spec.c allPlans[84]!.spec.b allPlans[84]!.spec.nominal := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  change CubicMixedRank _ 64 8 (115+164) (7838+164+(3*(64+164+3)+8))
  exact retained_tangent_peel (m := 32) (by decide)
    (by simp [Gr43TangentAmbient,Module.finrank_prod]) (by decide)
    (by rw [Nat.choose_eq_fast_choose]; decide +kernel)
    _ (gr43TangentPlacement_injective K) (by rw [Nat.choose_eq_fast_choose]; decide +kernel)
    (gr43TangentInitial hc)

theorem plan8714 [CharZero K] (hc : BDD.Computations.ComputeOK) :
    CubicMixedRank (retainedCubic (multiGraph K 3).planes (retainInl (retainInl (gr43TangentPlacement K))))
      allPlans[85]!.spec.a allPlans[85]!.spec.c allPlans[85]!.spec.b allPlans[85]!.spec.nominal := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  change CubicMixedRank _ 64 8 (279+177) (8703+177+(3*(64+177+3)+8))
  exact retained_tangent_peel (m := 33) (by decide)
    (by simp [Gr43TangentAmbient,Module.finrank_prod]) (by decide)
    (by rw [Nat.choose_eq_fast_choose]; decide +kernel)
    _ (retainInl_injective _ (gr43TangentPlacement_injective K))
    (by rw [Nat.choose_eq_fast_choose]; decide +kernel) (plan8713 hc)

theorem plan8715 [CharZero K] (hc : BDD.Computations.ComputeOK) :
    CubicMixedRank (retainedCubic (multiGraph K 3).planes
      (retainInl (retainInl (retainInl (gr43TangentPlacement K)))))
      allPlans[86]!.spec.a allPlans[86]!.spec.c allPlans[86]!.spec.b allPlans[86]!.spec.nominal := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  change CubicMixedRank _ 64 8 (456+190) (9620+190+(3*(64+190+3)+8))
  exact retained_tangent_peel (m := 34) (by decide)
    (by simp [Gr43TangentAmbient,Module.finrank_prod]) (by decide)
    (by rw [Nat.choose_eq_fast_choose]; decide +kernel)
    _ (retainInl_injective _ (retainInl_injective _ (gr43TangentPlacement_injective K)))
    (by rw [Nat.choose_eq_fast_choose]; decide +kernel) (plan8714 hc)

theorem plan8717 [CharZero K] (hs : SeedRankOK (22 : Fin 54)) :
    CubicMixedRank (retainedCubic (forwardPlanes K) (retainInl (gr43RadialPlacement K)))
      allPlans[88]!.spec.a allPlans[88]!.spec.c allPlans[88]!.spec.b allPlans[88]!.spec.nominal := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  change CubicMixedRank _ 54 33 (243+168) (7992+168+(3*(54+168)+33+3))
  exact retained_radial_peel (n := 38) (by decide)
    (by simp [Gr43RadialAmbient,Ax,Module.finrank_prod])
    (by rw [Nat.choose_eq_fast_choose]; decide +kernel)
    _ LinearMap.inl_injective (by rw [Nat.choose_eq_fast_choose]; decide +kernel) (gr43RadialInitial hs)

theorem plan8718 [CharZero K] (hs : SeedRankOK (22 : Fin 54)) :
    CubicMixedRank (retainedCubic (forwardPlanes K) (retainInl (retainInl (gr43RadialPlacement K))))
      allPlans[89]!.spec.a allPlans[89]!.spec.c allPlans[89]!.spec.b allPlans[89]!.spec.nominal := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  change CubicMixedRank _ 54 33 (411+181) (8862+181+(3*(54+181)+33+3))
  exact retained_radial_peel (n := 39) (by decide)
    (by simp [Gr43RadialAmbient,Ax,Module.finrank_prod])
    (by rw [Nat.choose_eq_fast_choose]; decide +kernel)
    _ (retainInl_injective _ LinearMap.inl_injective)
    (by rw [Nat.choose_eq_fast_choose]; decide +kernel) (plan8717 hs)

/-- The actual cubic background of the degree-four marked cone split. -/
theorem gr43_cone_split_cubic [CharZero K] (hs : SeedRankOK (22 : Fin 54)) :
    CubicMixedRank
      (⨆ i, wedgePiece (((forwardTuple K (s := 3) (by decide)).withComplement 34).planes i) 2)
      54 33 592 9784 := by
  let f := retainInl (retainInl (gr43RadialPlacement K))
  let g := LinearMap.inl K (Ax 3 → K) (Fin 34 → K)
  have hf : Function.Injective f := retainInl_injective _ (retainInl_injective _ LinearMap.inl_injective)
  let d := LinearEquiv.ofFinrankEq (R := K) (M := _) (M' := _) (by
    show finrank K (((Gr43RadialAmbient K × K) × K)) = finrank K ((Ax 3 → K) × (Fin 34 → K))
    simp [Gr43RadialAmbient,Ax,Module.finrank_prod])
  have h := retainedCubic_transport (forwardPlanes K) f g d hf LinearMap.inl_injective (plan8718 hs)
  have he : retainedCubic (forwardPlanes K) g =
      ⨆ i, wedgePiece (((forwardTuple K (s := 3) (by decide)).withComplement 34).planes i) 2 := by
    rw [retainedCubic]
    exact iSup_congr fun i => congrArg (fun U => wedgePiece U 2)
      (((forwardTuple K (s := 3) (by decide)).withComplement_planes 34 i)).symm
  rw [← he]
  exact h

/-- The actual cubic background of the degree-four marked tangent split. -/
theorem gr43_tangent_split_cubic [CharZero K] (hc : BDD.Computations.ComputeOK) :
    CubicMixedRank
      (⨆ i, wedgePiece ((((forwardTuple K (s := 3) (by decide)).common 1).withComplement 34).planes i) 2)
      64 8 646 10589 := by
  let f := retainInl (retainInl (retainInl (gr43TangentPlacement K)))
  let g := LinearMap.inl K ((Ax 3 → K)×K) (Fin 34 → K)
  have hf : Function.Injective f :=
    retainInl_injective _ (retainInl_injective _ (retainInl_injective _ (gr43TangentPlacement_injective K)))
  let d := LinearEquiv.ofFinrankEq (R := K) (M := _) (M' := _) (by
    show finrank K (((Gr43TangentAmbient K × K) × K) × K) =
      finrank K (((Ax 3 → K)×K) × (Fin 34 → K))
    simp [Gr43TangentAmbient,Ax,Module.finrank_prod])
  have h := retainedCubic_transport (multiGraph K 3).planes f g d hf LinearMap.inl_injective (plan8715 hc)
  have he : retainedCubic (multiGraph K 3).planes g =
      ⨆ i, wedgePiece ((((forwardTuple K (s := 3) (by decide)).common 1).withComplement 34).planes i) 2 := by
    rw [retainedCubic]
    exact iSup_congr fun i => congrArg (fun U => wedgePiece U 2)
      ((((forwardTuple K (s := 3) (by decide)).common 1).withComplement_planes 34 i)).symm
  rw [← he]
  exact h

end
end BDD.GeneralDegree.CubicAlternative
