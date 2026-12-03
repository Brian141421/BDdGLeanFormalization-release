module

public import BDdGLeanFormalization.GeneralDegree.PairedTerminal
public import BDdGLeanFormalization.GeneralDegree.SmallBlocks.Projections
import Mathlib.Tactic

/-! Exact scalar routing for paired terminals before the rank test. -/

namespace BDD.GeneralDegree

@[expose] public section

/-- The paired arithmetic of the original checker, separated from the
rectangular rank criterion. -/
def Terminal.pairedCore (s : MixedState) (beta m c : ℕ) : Bool :=
  match s.projections with
  | none => false
  | some ps =>
    (s.validBudget ps && decide (s.offset = 0)) &&
      (s.blocks.isEmpty && decide (4 ≤ s.degree ∧ beta+2*m+c = s.cones ∧
        (s.tangents+beta)*s.height+m = replayCapacity s.degree (s.height-1)))

theorem Terminal.check_eq_pairedCore (s : MixedState) (beta m c : ℕ) :
    Terminal.check s (.paired beta m c) =
      (Terminal.pairedCore s beta m c && (Terminal.pairedRight s beta m c).rect) := by
  unfold Terminal.check Terminal.pairedCore
  cases hp : s.projections with
  | none => rfl
  | some ps =>
    simp only [pure,Id.run]
    cases h : s.validBudget ps && decide (s.offset = 0) <;>
      simp [Terminal.pairedRight,Bool.and_assoc]

theorem Terminal.pairedCore_facts {s : MixedState} {beta m c : ℕ}
    (hc : Terminal.pairedCore s beta m c = true) :
    s.blocks = [] ∧ s.offset = 0 ∧ s.validBudget [] = true ∧
      4 ≤ s.degree ∧ 2 ≤ s.height ∧ beta+2*m+c = s.cones ∧
      (s.tangents+beta)*s.height+m = capacity s.degree (s.height-1) := by
  unfold Terminal.pairedCore at hc
  cases hp : s.projections with
  | none => simp [hp] at hc
  | some ps =>
    simp only [hp,Bool.and_eq_true,decide_eq_true_eq,replayCapacity_eq] at hc
    have hb := List.isEmpty_iff.mp hc.2.1
    have hs : s.projections = some [] := by simp [MixedState.projections,hb]
    have hps := Option.some.inj (hp.symm.trans hs)
    subst ps
    exact ⟨hb,hc.1.2,hc.1.1,hc.2.2.1,(SmallBlocks.budget_facts hc.1.1).2.1,
      hc.2.2.2.1,hc.2.2.2.2⟩

theorem Terminal.pairedCore_right_budget {s : MixedState} {beta m c : ℕ}
    (hc : Terminal.pairedCore s beta m c = true) :
    (Terminal.pairedRight s beta m c).nominal = capacity (s.degree-1) s.height := by
  obtain ⟨hb,h0,hvalid,hq,hh,hcount,hleft⟩ := Terminal.pairedCore_facts hc
  have htotal := (SmallBlocks.budget_facts hvalid).2.2
  have he : tangentSize s.degree s.height =
      tangentSize (s.degree-1) s.height + s.height := by
    unfold tangentSize
    calc
      s.degree*s.height+1 = (s.degree-1+1)*s.height+1 := by
        rw [Nat.sub_add_cancel (by omega : 1 ≤ s.degree)]
      _ = _ := by ring
  have hs : capacity s.degree (s.height-1) + capacity (s.degree-1) s.height =
      capacity s.degree s.height := by
    unfold capacity
    let n := s.degree+s.height-1
    rw [show s.degree+(s.height-1) = n by dsimp [n]; omega,
      show s.degree-1+s.height = n by dsimp [n]; omega]
    have h := Nat.choose_succ_succ n (s.degree-1)
    rw [show (s.degree-1).succ = s.degree by omega,
      show n.succ = s.degree+s.height by dsimp [n]; omega] at h
    omega
  simp only [SmallBlocks.nominal,List.map_nil,List.sum_nil,add_zero,h0] at htotal
  have htotal' := Int.ofNat_inj.mp htotal
  rw [← hs,← hleft,← hcount,he] at htotal'
  unfold Terminal.pairedRight RightSystem.nominal
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  have hsplit :
    s.tangents*(tangentSize (s.degree-1) s.height+s.height)+(beta+2*m+c)*(s.height+1) =
      (s.tangents+beta)*s.height+m+
        (s.tangents*tangentSize (s.degree-1) s.height+(m*(2*s.height+1)+c*(s.height+1))+beta) := by ring
  rw [hsplit] at htotal'
  omega

/-- Assemble the original paired geometry from its scalar core and the
right-hand rank of the actual paired shared frames. -/
theorem Terminal.pairedCore_fills_of_actual_right {K : Type*} [Field K] [Infinite K]
    {s : MixedState} {beta m c : ℕ}
    (hc : Terminal.pairedCore s beta m c = true)
    (ih : PureCone.Interpolates K s.degree (s.height-1))
    (hright : ∃ f : PairedMixed.Frames (ExteriorSquare.Coord K (s.degree+s.height-1))
      (s.degree-3) s.tangents beta c m,
      capacity (s.degree-1) s.height ≤ Module.finrank K (PairedMixed.right (K := K) f)) :
    OrdinaryMixedFills K (ExteriorSquare.Coord K (s.degree+s.height)) s.degree s.tangents s.cones := by
  obtain ⟨_,_,_,hq,hh,hcount,hleft⟩ := Terminal.pairedCore_facts hc
  exact Terminal.paired_fills_of_actual_right hq hh hcount hleft ih hright

end
end BDD.GeneralDegree
