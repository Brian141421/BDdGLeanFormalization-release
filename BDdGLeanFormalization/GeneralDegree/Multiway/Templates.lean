module

public import BDdGLeanFormalization.GeneralDegree.Multiway.TiltExact
public import BDdGLeanFormalization.GeneralDegree.Multiway.Scope
public import BDdGLeanFormalization.GeneralDegree.FixedRectangular.Templates
import Mathlib.Tactic

/-! Actual multiway templates and the one-automorphism-per-slot witness. -/

open Module exteriorPower ExteriorSquare

namespace BDD.GeneralDegree.Multiway

open UnitTransfer FixedRectangular

@[expose] public section

universe u
variable {K H : Type u} [Field K] [AddCommGroup H] [Module K H] [FiniteDimensional K H]

noncomputable def placeDegree {q p n : ℕ}
    (W : Submodule K (⋀[K]^p H)) (hp : p = q) (hn : finrank K H = n) :
    Submodule K (⋀[K]^q (Coord K n)) :=
  changeDegree hp (SmallBlocks.placePiece W hn)

theorem finrank_placeDegree {q p n : ℕ} (W : Submodule K (⋀[K]^p H))
    (hp : p = q) (hn : finrank K H = n) :
    finrank K (placeDegree W hp hn) = finrank K W := by
  subst q
  exact (extEquiv p (LinearEquiv.ofFinrankEq H (Coord K n)
    (hn.trans (finrank_coord K n).symm))).finrank_map_eq W

namespace RankedTuple

variable {s k c : ℕ} (S : RankedTuple K H s k c)

noncomputable def tangentTemplate {q h : ℕ} (hd : k+1 ≤ q) (hc : c ≤ h) :
    Submodule K (⋀[K]^q (Coord K (q+h))) :=
  let E := (S.common (q-(k+1))).withComplement (h-c)
  placeDegree (⨆ i, wedgePiece (E.planes i) (k+(q-(k+1)))) (by omega) (by rw [E.ambient]; omega)

noncomputable def coneTemplate {q h : ℕ} (hd : k+2 ≤ q) (hc : c ≤ h+1) :
    Submodule K (⋀[K]^q (Coord K (q+h))) :=
  let E := (S.common (q-(k+2))).withComplement (h+1-c)
  placeDegree (⨆ i, wedgePiece (E.planes i) (k+(q-(k+2))+1)) (by omega) (by rw [E.ambient]; omega)

theorem tangentTemplate_rank {q h : ℕ} (hd : k+1 ≤ q) (hc : c ≤ h) :
    finrank K (S.tangentTemplate hd hc)+loss s = s*(q*h+1) := by
  rw [tangentTemplate,finrank_placeDegree,RankedTuple.tangent]
  rw [show k+(q-(k+1))+1 = q by omega, show c+(h-c)=h by omega]

theorem coneTemplate_rank {q h : ℕ} (hd : k+2 ≤ q) (hc : c ≤ h+1) :
    finrank K (S.coneTemplate hd hc) = s*(h+1) := by
  rw [coneTemplate,finrank_placeDegree,RankedTuple.cone]
  rw [show c+(h+1-c)=h+1 by omega]

end RankedTuple

namespace PairFamily

variable {s k c : ℕ} {S : RankedTuple K H s k c} (P : PairFamily S)

noncomputable def enhancedTemplate {q h : ℕ} (hd : k+2 ≤ q) (hc : c ≤ h+1)
    (v : Fin s → Fin (h+1-c) → K) : Submodule K (⋀[K]^q (Coord K (q+h))) := by
  let E := S.common (q-(k+2))
  let Q := P.common (q-(k+2))
  exact placeDegree (Q.enhancement v) (by omega) (by
    rw [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin, E.ambient]
    omega)

theorem enhancedTemplate_rank {q h : ℕ} (hd : k+2 ≤ q) (hc : c ≤ h+1)
    (v : Fin s → Fin (h+1-c) → K) (hv : Function.Injective v) :
    finrank K (P.enhancedTemplate hd hc v) = s*(h+1)+loss s := by
  rw [enhancedTemplate,finrank_placeDegree,PairFamily.enhancement_rank _ _ hv]
  rw [show c+(h+1-c)=h+1 by omega]

end PairFamily

noncomputable def forwardTemplateAt (K : Type*) [Field K] (q h : ℕ) (tag : GroupTag)
    (s : ℕ) : Submodule K (⋀[K]^q (Coord K (q+h))) :=
  if hs : 3 ≤ s then
    let F := forwardTuple K (show 1 ≤ s by omega)
    match tag with
    | .tangent => if hd : 2 ≤ q then
        if hc : s*2-2 ≤ h then F.tangentTemplate hd hc else ⊥
      else ⊥
    | .cone => if hd : 3 ≤ q then
        if hc : s*2-2 ≤ h+1 then F.coneTemplate hd hc else ⊥
      else ⊥
    | .enhanced => if hd : 3 ≤ q then
        if hc : s ≤ h+1-(s*2-2) then
          (PairFamily.forward (by omega : 1 ≤ s)).enhancedTemplate hd (by omega)
            (forwardDirections hc)
        else ⊥
      else ⊥
  else ⊥

noncomputable def reverseTemplateAt (K : Type*) [Field K] (q h : ℕ) (tag : GroupTag)
    (s : ℕ) : Submodule K (⋀[K]^q (Coord K (q+h))) :=
  if hs : 3 ≤ s then
    let R := reverseTuple K (show 2 ≤ s by omega)
    match tag with
    | .tangent => if hd : (s*2-3)+1 ≤ q then
        if hc : 2 ≤ h then R.tangentTemplate hd hc else ⊥
      else ⊥
    | .cone => if hd : (s*2-3)+2 ≤ q then
        if hc : 2 ≤ h+1 then R.coneTemplate hd hc else ⊥
      else ⊥
    | .enhanced => if hd : (s*2-3)+2 ≤ q then
        if hc : 0 < h+1-2 then
          (PairFamily.reverse (by omega : 2 ≤ s)).enhancedTemplate hd (by omega)
            (reverseDirections hc)
        else ⊥
      else ⊥
  else ⊥

/-- Dual orientation exchanges the two ordered polarities for ordinary
templates. Enhanced templates use the indicated primal motion family. -/
noncomputable def correlatedTemplateAt (K : Type*) [Field K] [CharZero K]
    (q h : ℕ) (tag : GroupTag) (dual : Bool) (label : LocalBlock) :
    Submodule K (⋀[K]^q (Coord K (q+h))) :=
  match label with
  | .multi s => if dual then
      if tag = .enhanced then ⊥ else reverseTemplateAt K q h tag s
    else forwardTemplateAt K q h tag s
  | .reverseMulti s => if dual then
      if tag = .enhanced then ⊥ else forwardTemplateAt K q h tag s
    else reverseTemplateAt K q h tag s
  | b => fixedTemplateAt K q h tag dual b

theorem correlatedTemplateAt_eq_fixed (K : Type*) [Field K] [CharZero K]
    (q h : ℕ) (tag : GroupTag) (dual : Bool) {b : LocalBlock} (hb : b.fixed = true) :
    correlatedTemplateAt K q h tag dual b = fixedTemplateAt K q h tag dual b := by
  cases b <;> first | rfl | contradiction

/-- An actual mixed rank target using the canonical correlated subspace
in each labelled copy, moved by one shared ambient automorphism. -/
def CorrelatedAchieves (K : Type*) [Field K] [CharZero K] (s : MixedState) : Prop :=
  ∃ (ps : List (BlockMultiplicity × Projection)) (_ : s.projections = some ps)
      (hv : s.validBudget ps = true), s.correlatedSupported = true ∧
    SmallBlocks.MixedOrbitWitness (s.degree-1) s.tangents s.cones
      (min (capacity s.degree s.height) (SmallBlocks.nominal s ps))
      (fun z : BlockSlots s.blocks =>
        changeDegree (show s.degree = (s.degree-1)+1 by
          have hh := (of_decide_eq_true (Bool.and_eq_true_iff.mp hv).2).1
          omega) (correlatedTemplateAt K s.degree s.height s.tag s.dual (s.blocks.get z.1).block))

theorem correlatedAchieves_iff_fixed (K : Type*) [Field K] [CharZero K] {s : MixedState}
    (hb : s.blocks.all (fun b => b.block.fixed) = true) :
    CorrelatedAchieves K s ↔ FixedAchieves K s := by
  have hx (z : BlockSlots s.blocks) : (s.blocks.get z.1).block.fixed = true :=
    List.all_eq_true.mp hb _ (List.get_mem _ _)
  simp only [CorrelatedAchieves,FixedAchieves,MixedState.correlatedSupported_eq_fixed hb,
    correlatedTemplateAt_eq_fixed K _ _ _ _ (hx _)]

end
end BDD.GeneralDegree.Multiway
