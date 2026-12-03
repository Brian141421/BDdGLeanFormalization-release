module

public import BDdGLeanFormalization.InvariantQuotient
public import BDdGLeanFormalization.Stabilizer

/-!
# Exterior detectors for the quotient pointwise stabilizer
-/

open Module

namespace exteriorPower

public section

variable {K B H : Type*} [Field K] [AddCommGroup B] [Module K B]
  [AddCommGroup H] [Module K H] {q : ℕ}

/-- In positive degrees at most the dimension of the domain, an injective exterior map
reflects injectivity of the underlying map. -/
theorem injective_of_exterior_map_injective {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K V]
    (f : V →ₗ[K] W) (hq : 0 < q) (hqr : q ≤ finrank K V)
    (hf : Function.Injective (map q f)) : Function.Injective f := by
  by_contra h
  have hk : LinearMap.ker f ≠ ⊥ := fun he => h (LinearMap.ker_eq_bot.mp he)
  have hp : 0 < finrank K (LinearMap.ker f) := by
    by_contra! hz
    exact hk (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hz))
  have hrank := LinearMap.finrank_range_add_finrank_ker f
  have hlt : finrank K (LinearMap.range f) < finrank K V := by omega
  have hcomp : f.range.subtype.comp f.rangeRestrict = f := rfl
  have hi : Function.Injective (map q f.rangeRestrict) := by
    intro x y he
    apply hf
    rw [← hcomp, map_comp, LinearMap.comp_apply, LinearMap.comp_apply, he]
  have hd := LinearMap.finrank_le_finrank_of_injective hi
  have hdim : (finrank K V).choose q ≤ (finrank K (LinearMap.range f)).choose q := by
    simpa only [finrank_eq] using hd
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (show finrank K V ≠ 0 by omega)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  have hle : finrank K (LinearMap.range f) ≤ r := by omega
  have hmono := Nat.choose_le_choose j.succ hle
  have hpos : 0 < r.choose j := Nat.choose_pos (by omega)
  rw [hr, Nat.choose_succ_succ] at hdim
  omega

/-- A transverse subspace supplies an exterior detector of the expected binomial dimension. -/
theorem exterior_range_detector [FiniteDimensional K B] [FiniteDimensional K H]
    (Z : Submodule K (B × H)) (hZ : Disjoint Z (LinearMap.ker (LinearMap.snd K B H))) :
    Disjoint (LinearMap.range (map q Z.subtype)) (stabilizerKernel K B H q) ∧
      finrank K (LinearMap.range (map q Z.subtype)) = (finrank K Z).choose q := by
  let incl := map q Z.subtype
  let proj := map q (LinearMap.snd K B H)
  have hzi : Function.Injective ((LinearMap.snd K B H).comp Z.subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_comp, eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    apply Subtype.ext
    simpa using hZ.le_bot ⟨x.property, hx⟩
  have hi : Function.Injective (proj.comp incl) := by
    rw [← map_comp]
    exact map_injective_field hzi
  constructor
  · rw [disjoint_iff, eq_bot_iff]
    rintro _ ⟨⟨u, rfl⟩, hu⟩
    have hzero : proj (incl u) = 0 := LinearMap.mem_ker.mp hu
    have hz : u = 0 := hi (by rw [map_zero, LinearMap.comp_apply, hzero])
    simp [hz]
  · have hincl : Function.Injective incl := fun _ _ he => hi (congrArg proj he)
    exact ((LinearEquiv.ofInjective incl hincl).finrank_eq.symm).trans (finrank_eq _ _ _)

/-- The exterior detector is transverse precisely when its underlying positive-degree
subspace is transverse. -/
theorem exterior_range_detector_iff [FiniteDimensional K B] [FiniteDimensional K H]
    (Z : Submodule K (B × H)) (hq : 0 < q) (hZ : q ≤ finrank K Z) :
    Disjoint (LinearMap.range (map q Z.subtype)) (stabilizerKernel K B H q) ↔
      Disjoint Z (LinearMap.ker (LinearMap.snd K B H)) := by
  refine ⟨fun h => ?_, fun h => (exterior_range_detector (q := q) Z h).1⟩
  let π := LinearMap.snd K B H
  have hi : Function.Injective (map q (π.comp Z.subtype)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot', map_comp]
    intro u hu
    have hz : map q Z.subtype u = 0 := by
      simpa using h.le_bot ⟨LinearMap.mem_range_self _ _, LinearMap.mem_ker.mpr hu⟩
    exact map_injective_field Subtype.val_injective (by rwa [map_zero])
  have hf := injective_of_exterior_map_injective (π.comp Z.subtype) hq hZ hi
  rwa [Submodule.disjoint_iff_comap_eq_bot, ← LinearMap.ker_comp, LinearMap.ker_eq_bot]

/-- Exterior operators indexed by automorphisms fixing the first summand. -/
@[expose] noncomputable def pointwiseAction (K B H : Type*) [Field K] [AddCommGroup B] [Module K B]
    [AddCommGroup H] [Module K H] (q : ℕ) :
    {g : (B × H) ≃ₗ[K] (B × H) // ∀ b : B, g (b, 0) = (b, 0)} →
      (⋀[K]^q (B × H)) →ₗ[K] (⋀[K]^q (B × H)) := fun g => map q g.val.toLinearMap

theorem stable_pointwiseAction_iff (W : Submodule K (⋀[K]^q (B × H))) :
    InvariantSubmodule.Stable (pointwiseAction K B H q) W ↔ IsPointwiseStabilizerInvariant W :=
  ⟨fun h g hg => h ⟨g, hg⟩, fun h g => h g.val g.property⟩

/-- A transverse exterior image retains its binomial dimension modulo any proper invariant
background and detects every proper invariant submodule of the quotient. -/
theorem exterior_quotient_detector [FiniteDimensional K B] [FiniteDimensional K H]
    (hq : q ≤ finrank K H) (Z : Submodule K (B × H))
    (hZ : Disjoint Z (LinearMap.ker (LinearMap.snd K B H)))
    (Q : Submodule K (⋀[K]^q (B × H)))
    (hQ : InvariantSubmodule.Stable (pointwiseAction K B H q) Q) (hQt : Q ≠ ⊤) :
    let C := (LinearMap.range (map q Z.subtype)).map Q.mkQ
    finrank K C = (finrank K Z).choose q ∧
      ∀ W, InvariantSubmodule.Stable (InvariantSubmodule.quotientAction
        (pointwiseAction K B H q) Q hQ) W → W ≠ ⊤ → Disjoint C W := by
  obtain ⟨hZdis, hZdim⟩ := exterior_range_detector (q := q) Z hZ
  have hF (W) (hW : InvariantSubmodule.Stable (pointwiseAction K B H q) W) (hWt : W ≠ ⊤) :
      W ≤ stabilizerKernel K B H q :=
    (isGreatest_proper_stabilizerInvariant (B := B) hq).2
      ⟨(stable_pointwiseAction_iff W).mp hW, hWt⟩
  obtain ⟨hdim, hdis⟩ := InvariantSubmodule.quotient_detector hF hQ hQt hZdis
  exact ⟨hdim.trans hZdim, hdis⟩

/-- The exterior operator associated to an equivalence is invertible, with the induced inverse. -/
@[expose] noncomputable def mapEquiv {V : Type*} [AddCommGroup V] [Module K V] (q : ℕ)
    (g : V ≃ₗ[K] V) : (⋀[K]^q V) ≃ₗ[K] (⋀[K]^q V) :=
  LinearEquiv.ofLinearMap (f := map q g.toLinearMap) (g := map q g.symm.toLinearMap)
    (by rw [← map_comp, LinearEquiv.comp_symm, map_id])
    (by rw [← map_comp, LinearEquiv.symm_comp, map_id])

/-- The pointwise stabilizer acts by linear equivalences on the exterior quotient. -/
@[expose] noncomputable def quotientPointwiseEquiv (Q : Submodule K (⋀[K]^q (B × H)))
    (hQ : InvariantSubmodule.Stable (pointwiseAction K B H q) Q)
    (g : {g : (B × H) ≃ₗ[K] (B × H) // ∀ b : B, g (b, 0) = (b, 0)}) :
    ((⋀[K]^q (B × H)) ⧸ Q) ≃ₗ[K] ((⋀[K]^q (B × H)) ⧸ Q) :=
  InvariantSubmodule.quotientEquiv Q (mapEquiv q g.val) (by
    apply le_antisymm (Submodule.map_le_iff_le_comap.mpr (hQ g))
    intro x hx
    have hgs (b : B) : g.val.symm (b, 0) = (b, 0) := by
      apply g.val.injective
      rw [LinearEquiv.apply_symm_apply, g.property]
    refine ⟨map q g.val.symm.toLinearMap x, hQ ⟨g.val.symm, hgs⟩ hx, ?_⟩
    change map q g.val.toLinearMap (map q g.val.symm.toLinearMap x) = x
    rw [← LinearMap.comp_apply, ← map_comp, LinearEquiv.comp_symm, map_id, LinearMap.id_apply])

theorem quotientPointwiseEquiv_toLinearMap (Q : Submodule K (⋀[K]^q (B × H)))
    (hQ : InvariantSubmodule.Stable (pointwiseAction K B H q) Q)
    (g : {g : (B × H) ≃ₗ[K] (B × H) // ∀ b : B, g (b, 0) = (b, 0)}) :
    (quotientPointwiseEquiv Q hQ g).toLinearMap =
      InvariantSubmodule.quotientAction (pointwiseAction K B H q) Q hQ g := rfl

end

end exteriorPower
