module

public import BDdGLeanFormalization.GeneralDegree.SquareReplay
public import BDdGLeanFormalization.GeneralDegree.HistoricalPilot
public import BDdGLeanFormalization.PureConeInterpolation
import Mathlib.Tactic

/-! # Concrete ordinary cone terminals -/

open Module exteriorPower ExteriorSquare

namespace BDD.GeneralDegree

@[expose] public section

/-- A checked cone terminal is filled by the pure-cone interpolation theorem
at precisely its stored degree and height. -/
theorem Terminal.cone_fills_of_interpolates {K : Type*} [Field K] (s : MixedState)
    (h : Terminal.check s .cone = true) (hi : PureCone.Interpolates K s.degree s.height) :
    OrdinaryMixedFills K (Coord K (s.degree+s.height)) s.degree s.tangents s.cones := by
  have hs : s.tangents = 0 ∧ s.blocks = [] ∧ 4 ≤ s.degree ∧
      s.cones*(s.height+1) = (s.degree+s.height).choose s.degree := by
    cases hp : s.projections with
    | none => simp [Terminal.check, hp, pure, Id.run] at h
    | some ps =>
      simp only [Terminal.check, hp, pure, Id.run] at h
      split at h
      · simp at h
      · rename_i hg
        have hv : s.validBudget ps = true ∧ s.offset = 0 := by simpa using hg
        have hdata : s.blocks.isEmpty = true ∧ s.tangents = 0 ∧ 4 ≤ s.degree :=
          by simpa only [Bool.and_eq_true, decide_eq_true_eq] using h
        have hb : s.blocks = [] := List.isEmpty_iff.mp hdata.1
        have hps : ps = [] := by
          have hh := hp
          simp [MixedState.projections, hb] at hh
          exact hh
        have hnum := hv.1
        rw [hps] at hnum
        simp [MixedState.validBudget, replayCapacity_eq, capacity, hdata.2.1, hv.2] at hnum
        exact ⟨hdata.2.1,hb,hdata.2.2,by exact_mod_cast hnum.2.2.2⟩
  obtain ⟨W,hW,hr⟩ := hi s.cones
  rw [finrank_coord, show s.degree+s.height-(s.degree-1) = s.height+1 by omega,
    hs.2.2.2, min_self] at hr
  rw [hs.1]
  refine ⟨Fin.elim0, W, fun i => i.elim0, hW, ?_⟩
  rw [iSup_of_empty, bot_sup_eq]
  apply Submodule.eq_top_of_finrank_eq
  rw [exteriorPower.finrank_eq, finrank_coord]
  exact hr

/-- Every checked cone terminal of height two is sound over any field. -/
theorem Terminal.cone_height_two_fills {K : Type*} [Field K] (s : MixedState)
    (height : s.height = 2) (degree : 4 ≤ s.degree)
    (h : Terminal.check s .cone = true) :
    OrdinaryMixedFills K (Coord K (s.degree+s.height)) s.degree s.tangents s.cones := by
  apply Terminal.cone_fills_of_interpolates s h
  unfold PureCone.Interpolates
  rw [height]
  exact PureCone.interpolates_height_two degree (finrank_coord _ _)

def cone376 : MixedState := ⟨376,2,0,23751,[],.cone,true,0⟩

theorem cone376_checked : Terminal.check cone376 .cone = true :=
  MixedPath.lastTerminal_check (RootRecord.check_branches checked_pilot376).2
    (show pilot376.right.lastTerminal = some (cone376,.cone) from rfl)

/-- Filling for the genuine cone leaf of the Gr(4,380) historical record.
This uses the previously checked record and the proved height-two rule. -/
theorem cone376_fills (K : Type*) [Field K] :
    OrdinaryMixedFills K (Coord K 378) 376 0 23751 :=
  Terminal.cone_height_two_fills cone376 rfl (by decide) cone376_checked

end

end BDD.GeneralDegree
