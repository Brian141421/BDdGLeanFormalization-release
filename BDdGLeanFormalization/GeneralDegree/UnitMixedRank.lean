module

public import BDdGLeanFormalization.GeneralDegree.UnitConfiguration
public import BDdGLeanFormalization.GeneralDegree.UnitChecks
public import BDdGLeanFormalization.GeneralDegree.ExteriorOrbitFamilies
public import BDdGLeanFormalization.GeneralDegree.OrdinaryMixedRank
import Mathlib.Tactic

/-! # Rank semantics of unit-only mixed states -/

open Module exteriorPower

namespace BDD.GeneralDegree.UnitTransfer

@[expose] public section

/-- The three shapes have different ambient availability requirements. -/
def Available (q h : ℕ) : GroupTag → Prop
  | .tangent => 4 ≤ q ∧ 4 ≤ h
  | .cone => 5 ≤ q ∧ 3 ≤ h
  | .enhanced => 5 ≤ q ∧ 4 ≤ h

instance (q h : ℕ) (t : GroupTag) : Decidable (Available q h t) := by
  cases t <;> unfold Available <;> infer_instance

noncomputable def place {K H : Type*} [Field K] [AddCommGroup H] [Module K H]
    [FiniteDimensional K H] {q h : ℕ} (hd : finrank K H = q+h)
    (Q : Submodule K (⋀[K]^q H)) : Submodule K (⋀[K]^q (ExteriorSquare.Coord K (q+h))) :=
  Q.map (exteriorPower.map q (LinearEquiv.ofFinrankEq H (ExteriorSquare.Coord K (q+h))
    (hd.trans (ExteriorSquare.finrank_coord K (q+h)).symm)).toLinearMap)

theorem place_finrank {K H : Type*} [Field K] [AddCommGroup H] [Module K H]
    [FiniteDimensional K H] {q h : ℕ} (hd : finrank K H = q+h)
    (Q : Submodule K (⋀[K]^q H)) : finrank K (place hd Q) = finrank K Q := by
  let e := LinearEquiv.ofFinrankEq H (ExteriorSquare.Coord K (q+h))
    (hd.trans (ExteriorSquare.finrank_coord K (q+h)).symm)
  exact (Submodule.equivMapOfInjective (exteriorPower.map q e.toLinearMap)
    (map_injective_field e.injective) Q).finrank_eq.symm

/-- A fixed plane configuration determines one exterior subspace of the
checked dimension. The choice of ambient coordinates is absorbed by its orbit. -/
noncomputable def template (K : Type*) [Field K] [CharZero K]
    {q h : ℕ} {tag : GroupTag} (ha : Available q h tag) :
    {Q : Submodule K (⋀[K]^q (ExteriorSquare.Coord K (q+h))) //
      finrank K Q = (removalProjection q h tag).nominal} := by
  cases tag
  · have ⟨hq, hh⟩ := ha
    generalize hl : q-4 = l
    have hq' : q = l+4 := by omega
    generalize hj : h-4 = j
    have hh' : h = j+4 := by omega
    subst q
    subst h
    let S := extendedConfiguration K l j
    refine ⟨place S.ambient (⨆ i, wedgePiece (S.planes i) (l+3)), ?_⟩
    rw [place_finrank]
    change finrank K ↥(⨆ i, wedgePiece (S.planes i) (l+3)) = _
    rw [S.tangent]
    simp only [removalProjection,tangentSize]
    rw [Nat.mul_assoc, show l+3+1 = l+4 from rfl]
    omega
  · have ⟨hq, hh⟩ := ha
    generalize hl : q-5 = l
    have hq' : q = l+5 := by omega
    generalize hj : h-3 = j
    have hh' : h = j+3 := by omega
    subst q
    subst h
    let S := extendedConfiguration K l j
    have hd : finrank K (Coordinates K (Fin 8 → K) (l+j)) = (l+5)+(j+3) :=
      S.ambient.trans (by omega)
    refine ⟨place hd (⨆ i, wedgePiece (S.planes i) (l+4)), ?_⟩
    rw [place_finrank]
    exact S.cone
  · have ⟨hq, hh⟩ := ha
    generalize hl : q-5 = l
    have hq' : q = l+5 := by omega
    generalize hj : h-4 = j
    have hh' : h = j+4 := by omega
    subst q
    subst h
    let S := extendedConfiguration K l j
    have hd : finrank K (Coordinates K (Fin 8 → K) (l+j) × K) = (l+5)+(j+4) := by
      rw [Module.finrank_prod, Module.finrank_self, S.ambient]
      omega
    refine ⟨place hd S.enhanced, ?_⟩
    rw [place_finrank]
    exact S.enhanced_finrank

/-- The actual exterior seed on the coordinate space. A nonempty unit
configuration requires `Available`, so the default value has no geometric use. -/
noncomputable def templateAt (K : Type*) [Field K] [CharZero K] (q h : ℕ) (tag : GroupTag) :
    Submodule K (⋀[K]^q (ExteriorSquare.Coord K (q+h))) :=
  if ha : Available q h tag then (template K ha).val else ⊥

theorem templateAt_finrank (K : Type*) [Field K] [CharZero K]
    {q h : ℕ} {tag : GroupTag} (ha : Available q h tag) :
    finrank K (templateAt K q h tag) = (removalProjection q h tag).nominal := by
  unfold templateAt
  rw [dite_eq_left ha]
  exact (template K ha).property

/-- The three planes of a unit slot move by a single ambient automorphism.
The ordinary tangent and cone slots remain freely variable. -/
def UnitMixedRank (K : Type*) [Field K] [CharZero K] (q h a b m : ℕ)
    (tag : GroupTag) (target : ℕ) : Prop :=
  (m = 0 ∨ Available q h tag) ∧
  ∃ (T : Fin a → Submodule K (ExteriorSquare.Coord K (q+h)))
    (C : Fin b → Submodule K (ExteriorSquare.Coord K (q+h)))
    (g : Fin m → ExteriorSquare.Coord K (q+h) ≃ₗ[K] ExteriorSquare.Coord K (q+h)),
    (∀ i, finrank K (T i) = q) ∧ (∀ j, finrank K (C j) = q-1) ∧
      target ≤ finrank K ↥(((⨆ i, PureCone.cone q (T i)) ⊔ ⨆ j, PureCone.cone q (C j)) ⊔
        ExteriorOrbit.orbitSum (fun _ => templateAt K q h tag) g)

def UnitAchieves (K : Type*) [Field K] [CharZero K] (s : MixedState) : Prop :=
  ∃ (m : ℕ) (ps : List (BlockMultiplicity × Projection)), s.blocks = unitBlocks m ∧
    s.projections = some ps ∧ s.validBudget ps = true ∧
    UnitMixedRank K s.degree s.height s.tangents s.cones m s.tag
      (min (capacity s.degree s.height)
        (s.tangents*tangentSize s.degree s.height+s.cones*(s.height+1)+
          m*(removalProjection s.degree s.height s.tag).nominal))

theorem unitMixedRank_zero_iff (K : Type*) [Field K] [CharZero K] {q h a b R : ℕ}
    {tag : GroupTag} :
    UnitMixedRank K q h a b 0 tag R ↔ OrdinaryMixedRank K (ExteriorSquare.Coord K (q+h)) q a b R := by
  have ho (g : Fin 0 → ExteriorSquare.Coord K (q+h) ≃ₗ[K] ExteriorSquare.Coord K (q+h)) :
      ExteriorOrbit.orbitSum (fun _ => templateAt K q h tag) g = ⊥ := by
    apply iSup_eq_bot.mpr
    intro i
    exact Fin.elim0 i
  constructor
  · rintro ⟨_, T, C, g, hT, hC, hr⟩
    rw [ho, sup_bot_eq] at hr
    exact ⟨T, C, hT, hC, hr⟩
  · rintro ⟨T, C, hT, hC, hr⟩
    refine ⟨Or.inl rfl, T, C, Fin.elim0, hT, hC, ?_⟩
    rwa [ho, sup_bot_eq]

/-- On a checked block-free state the new and existing rank semantics agree. -/
theorem unitAchieves_iff_ordinary (K : Type*) [Field K] [CharZero K]
    {s : MixedState} (hb : s.blocks = []) (hv : s.validBudget [] = true) :
    UnitAchieves K s ↔ OrdinaryAchieves K s := by
  have hp : s.projections = some [] := by simp [MixedState.projections,hb]
  constructor
  · rintro ⟨m, ps, hm, _, _, hr⟩
    have hz : m = 0 := by
      by_contra hn
      simp [unitBlocks,hn,hb] at hm
    subst m
    exact ⟨hb, (unitMixedRank_zero_iff K).mp (by simpa using hr)⟩
  · rintro ⟨_, hr⟩
    exact ⟨0, [], hb, hp, hv, by simpa using (unitMixedRank_zero_iff K (tag := s.tag)).mpr hr⟩

end

end BDD.GeneralDegree.UnitTransfer
