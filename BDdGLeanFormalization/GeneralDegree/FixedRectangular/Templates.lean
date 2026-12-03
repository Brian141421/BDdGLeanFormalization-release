module

public import BDdGLeanFormalization.GeneralDegree.FixedRectangular.Configuration
public import BDdGLeanFormalization.GeneralDegree.FixedRectangular.Scope
public import BDdGLeanFormalization.GeneralDegree.SmallBlocks.Witness
import Mathlib.Tactic

/-! Actual marked subspaces for the fixed rectangular fragment. -/

open Module exteriorPower ExteriorSquare

namespace BDD.GeneralDegree.FixedRectangular

@[expose] public section

universe u

variable {K H : Type u} [Field K] [AddCommGroup H] [Module K H] [FiniteDimensional K H]

/-- Exterior degree transport leaves the ambient coordinates fixed. -/
def changeDegree {n p q : ℕ} (h : p = q)
    (W : Submodule K (⋀[K]^p (Coord K n))) : Submodule K (⋀[K]^q (Coord K n)) :=
  h ▸ W

private theorem finrank_changeDegree {n p q : ℕ} (h : p = q)
    (W : Submodule K (⋀[K]^p (Coord K n))) : finrank K (changeDegree h W) = finrank K W := by
  subst q
  rfl

private theorem finrank_placePiece {p n : ℕ} (W : Submodule K (⋀[K]^p H))
    (h : finrank K H = n) : finrank K (SmallBlocks.placePiece W h) = finrank K W :=
  (Submodule.equivMapOfInjective _ (map_injective_field
    (LinearEquiv.ofFinrankEq H (Coord K n) (h.trans (finrank_coord K n).symm)).injective) _).finrank_eq.symm

namespace Configuration

variable {k s c l : ℕ} (S : Configuration K H (k+1) s c l)

noncomputable def tangentTemplate {q h : ℕ} (hd : k+2 ≤ q) (hc : c ≤ h) :
    Submodule K (⋀[K]^q (Coord K (q+h))) := by
  let E := S.extended (q-(k+2)) (h-c)
  have eq : k+(q-(k+2))+1+1 = q := by omega
  have hn : finrank K (UnitTransfer.Coordinates K H ((q-(k+2))+(h-c))) = q+h := by
    rw [E.ambient]
    omega
  exact changeDegree eq (SmallBlocks.placePiece (⨆ i, wedgePiece (E.planes i) _) hn)

noncomputable def coneTemplate {q h : ℕ} (hd : k+3 ≤ q) (hc : c ≤ h+1) :
    Submodule K (⋀[K]^q (Coord K (q+h))) := by
  let E := S.extended (q-(k+3)) (h+1-c)
  have eq : k+(q-(k+3))+1+1+1 = q := by omega
  have hn : finrank K (UnitTransfer.Coordinates K H ((q-(k+3))+(h+1-c))) = q+h := by
    rw [E.ambient]
    omega
  exact changeDegree eq (SmallBlocks.placePiece (⨆ i, wedgePiece (E.planes i) _) hn)

noncomputable def enhancedTemplate {q h : ℕ} (hd : k+3 ≤ q) (hc : c ≤ h) :
    Submodule K (⋀[K]^q (Coord K (q+h))) := by
  let E := S.extended (q-(k+3)) (h-c)
  have eq : k+(q-(k+3))+3 = q := by omega
  have hn : finrank K (UnitTransfer.Coordinates K H ((q-(k+3))+(h-c)) × K) = q+h := by
    rw [Module.finrank_prod, Module.finrank_self, E.ambient]
    omega
  exact changeDegree eq (SmallBlocks.placePiece E.enhanced hn)

theorem tangentTemplate_rank {q h : ℕ} (hd : k+2 ≤ q) (hc : c ≤ h) :
    finrank K (S.tangentTemplate hd hc)+l = (s+1)*(q*h+1) := by
  rw [tangentTemplate, finrank_changeDegree, finrank_placePiece, Configuration.tangent]
  rw [show k+(q-(k+2))+1+1 = q by omega, show c+(h-c) = h by omega]

theorem coneTemplate_rank {q h : ℕ} (hd : k+3 ≤ q) (hc : c ≤ h+1) :
    finrank K (S.coneTemplate hd hc) = (s+1)*(h+1) := by
  rw [coneTemplate, finrank_changeDegree, finrank_placePiece, Configuration.cone]
  rw [show c+(h+1-c) = h+1 by omega]

theorem enhancedTemplate_rank {q h : ℕ} (hd : k+3 ≤ q) (hc : c ≤ h) :
    finrank K (S.enhancedTemplate hd hc) = (s+1)*(h+1)+l := by
  rw [enhancedTemplate, finrank_changeDegree, finrank_placePiece, Configuration.enhanced_rank]
  rw [show c+(h-c) = h by omega]

/-- In the dual orientation the two extension counts exchange roles.
Take the annihilator after extending the primal tuple. -/
noncomputable def dualTangentTemplate {q h : ℕ} (hd : c+1 ≤ q) (hc : k+2 ≤ h) :
    Submodule K (⋀[K]^q (Coord K (q+h))) := by
  let E := S.extended (h-(k+2)) (q-c)
  let X := UnitTransfer.Coordinates K H ((h-(k+2))+(q-c))
  have hn : finrank K X = q+h := by
    rw [E.ambient]
    omega
  exact changeDegree (show (q-1)+1 = q by omega)
    (SmallBlocks.placePiece (⨆ i, wedgePiece (E.planes i).dualAnnihilator (q-1))
      ((Subspace.dual_finrank_eq (K := K) (V := X)).trans hn))

noncomputable def dualConeTemplate {q h : ℕ} (hd : c+2 ≤ q) (hc : k+2 ≤ h+1) :
    Submodule K (⋀[K]^q (Coord K (q+h))) := by
  let E := S.extended (h+1-(k+2)) (q-1-c)
  let X := UnitTransfer.Coordinates K H ((h+1-(k+2))+(q-1-c))
  have hn : finrank K X = q+h := by
    rw [E.ambient]
    omega
  exact changeDegree (show (q-1)+1 = q by omega)
    (SmallBlocks.placePiece (⨆ i, wedgePiece (E.planes i).dualAnnihilator (q-1))
      ((Subspace.dual_finrank_eq (K := K) (V := X)).trans hn))

theorem dualTangentTemplate_rank {q h : ℕ} (hd : c+1 ≤ q) (hc : k+2 ≤ h) :
    finrank K (S.dualTangentTemplate hd hc)+l = (s+1)*(q*h+1) := by
  rw [dualTangentTemplate, finrank_changeDegree, finrank_placePiece]
  let E := S.extended (h-(k+2)) (q-c)
  let X := UnitTransfer.Coordinates K H ((h-(k+2))+(q-c))
  let vol : (⋀[K]^(finrank K X) X) ≃ₗ[K] K :=
    LinearEquiv.ofFinrankEq _ _ (by rw [exteriorPower.finrank_eq, Nat.choose_self, Module.finrank_self])
  have he : (k+(h-(k+2))+1+1)+((q-1)+1) = finrank K X := by rw [E.ambient]; omega
  let e := complementDuality vol he
  have hm : (⨆ i, wedgePiece (E.planes i) (k+(h-(k+2))+1)).map e.toLinearMap =
      ⨆ i, wedgePiece (E.planes i).dualAnnihilator (q-1) := by
    rw [Submodule.map_iSup]
    exact iSup_congr fun i => map_tangent_complementDuality vol he _ (E.plane_dim i)
  rw [← hm, e.finrank_map_eq, E.tangent]
  rw [show k+(h-(k+2))+1+1 = h by omega, show c+(q-c) = q by omega, mul_comm h q]

theorem dualConeTemplate_rank {q h : ℕ} (hd : c+2 ≤ q) (hc : k+2 ≤ h+1) :
    finrank K (S.dualConeTemplate hd hc) = (s+1)*(h+1) := by
  rw [dualConeTemplate, finrank_changeDegree, finrank_placePiece]
  let E := S.extended (h+1-(k+2)) (q-1-c)
  let X := UnitTransfer.Coordinates K H ((h+1-(k+2))+(q-1-c))
  let vol : (⋀[K]^(finrank K X) X) ≃ₗ[K] K :=
    LinearEquiv.ofFinrankEq _ _ (by rw [exteriorPower.finrank_eq, Nat.choose_self, Module.finrank_self])
  have he : (k+(h+1-(k+2))+1)+((q-1)+1) = finrank K X := by rw [E.ambient]; omega
  let e := complementDuality vol he
  have hm : (⨆ i, powerPiece (E.planes i) (k+(h+1-(k+2))+1)).map e.toLinearMap =
      ⨆ i, wedgePiece (E.planes i).dualAnnihilator (q-1) := by
    rw [Submodule.map_iSup]
    exact iSup_congr fun i => map_cofactor_complementDuality vol he _ (E.plane_dim i)
  rw [← hm, e.finrank_map_eq, E.cofactor]
  rw [show k+(h+1-(k+2))+1+1 = h+1 by omega, mul_comm]

noncomputable def template (q h : ℕ) (tag : GroupTag) (dual : Bool) :
    Submodule K (⋀[K]^q (Coord K (q+h))) :=
  match tag, dual with
  | .tangent, false => if hd : k+2 ≤ q then if hc : c ≤ h then S.tangentTemplate hd hc else ⊥ else ⊥
  | .cone, false => if hd : k+3 ≤ q then if hc : c ≤ h+1 then S.coneTemplate hd hc else ⊥ else ⊥
  | .enhanced, false => if hd : k+3 ≤ q then if hc : c ≤ h then S.enhancedTemplate hd hc else ⊥ else ⊥
  | .tangent, true => if hd : c+1 ≤ q then if hc : k+2 ≤ h then S.dualTangentTemplate hd hc else ⊥ else ⊥
  | .cone, true => if hd : c+2 ≤ q then if hc : k+2 ≤ h+1 then S.dualConeTemplate hd hc else ⊥ else ⊥
  | .enhanced, true => ⊥

end Configuration

/-- Templates are fixed by the specified ordered seeds and one placement in
the ambient coordinates. The group action moves each entire slot together. -/
noncomputable def fixedTemplateAt (K : Type*) [Field K] [CharZero K]
    (q h : ℕ) (tag : GroupTag) (dual : Bool) :
    LocalBlock → Submodule K (⋀[K]^q (Coord K (q+h)))
  | .unit => (ofUnit (UnitTransfer.seedConfiguration K)).template q h tag dual
  | .five =>
      if he : q = 4 ∧ 5 ≤ h ∧ tag = .cone ∧ dual = false then
        he.1.symm ▸ SmallBlocks.coneTemplate K h .five
      else (ofThree (SmallBlocks.Five.configuration K)).template q h tag dual
  | .two => (ofThree (SmallBlocks.Two.configuration K)).template q h tag dual
  | .four => (four K).template q h tag dual
  | _ => ⊥

abbrev BlockSlots (bs : List BlockMultiplicity) := Σ i : Fin bs.length, Fin (bs.get i).count

/-- The rank target is realized by actual planes and one automorphism per
marked slot. The projections and support guard contain only scalar data. -/
def FixedAchieves (K : Type*) [Field K] [CharZero K] (s : MixedState) : Prop :=
  ∃ (ps : List (BlockMultiplicity × Projection)) (_hp : s.projections = some ps) (hv : s.validBudget ps = true), s.fixedSupported = true ∧
    SmallBlocks.MixedOrbitWitness (s.degree-1) s.tangents s.cones
      (min (capacity s.degree s.height) (SmallBlocks.nominal s ps))
      (fun z : BlockSlots s.blocks =>
        changeDegree (show s.degree = (s.degree-1)+1 by
          have hq : 2 ≤ s.degree := by
            have hh := (Bool.and_eq_true_iff.mp hv).2
            exact (of_decide_eq_true hh).1
          omega) (fixedTemplateAt K s.degree s.height s.tag s.dual (s.blocks.get z.1).block))


theorem fixedAchieves_iff_ordinary (K : Type*) [Field K] [CharZero K]
    {s : MixedState} (hb : s.blocks = []) (hv : s.validBudget [] = true) :
    FixedAchieves K s ↔ OrdinaryAchieves K s := by
  have hp : s.projections = some [] := by simp [MixedState.projections, hb]
  have hd : s.degree-1+1 = s.degree :=
    Nat.sub_add_cancel (by have hh := (of_decide_eq_true (Bool.and_eq_true_iff.mp hv).2).1; omega)
  let X := Coord K (s.degree+s.height)
  let target := min (capacity s.degree s.height)
    (s.tangents*tangentSize s.degree s.height+s.cones*(s.height+1))
  have he := congrArg (fun q => OrdinaryMixedRank K X q s.tangents s.cones target) hd.symm
  have hr := ordinaryMixedRank_succ_iff (K := K) (H := X) (k := s.degree-1)
    (a := s.tangents) (b := s.cones) (R := target)
  change FixedAchieves K s ↔ s.blocks = [] ∧ OrdinaryMixedRank K X s.degree s.tangents s.cones target
  rw [he, hr, hb]
  simp only [true_and, eq_self]
  have emptySlots : IsEmpty (BlockSlots s.blocks) := by
    rw [hb]
    exact ⟨fun z => Fin.elim0 z.1⟩
  have emptyOrbit (Q : BlockSlots s.blocks → Submodule K (⋀[K]^(s.degree-1+1) X))
      (g : BlockSlots s.blocks → X ≃ₗ[K] X) : ExteriorOrbit.orbitSum Q g = ⊥ :=
    iSup_of_empty _
  constructor
  · rintro ⟨ps, hp', _, _, T, C, g, hT, hC, hw⟩
    have hps : ps = [] := Option.some.inj (hp'.symm.trans hp)
    subst ps
    rw [emptyOrbit, sup_bot_eq] at hw
    exact ⟨T, C, hT, hC, by simpa [target, SmallBlocks.nominal] using hw⟩
  · rintro ⟨T, C, hT, hC, hw⟩
    refine ⟨[], hp, hv, by simp [MixedState.fixedSupported, hb],
      T, C, fun _ => LinearEquiv.refl K X, hT, hC, ?_⟩
    rw [emptyOrbit, sup_bot_eq]
    simpa [target, SmallBlocks.nominal] using hw

end
end BDD.GeneralDegree.FixedRectangular
