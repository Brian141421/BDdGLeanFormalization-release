module

public import BDdGLeanFormalization.GeneralDegree.FunnelArithmetic
public import BDdGLeanFormalization.GeneralDegree.PairedTerminal

/-! # Actual arithmetic checks for balanced degree-four configurations -/

namespace BDD.GeneralDegree.Funnel4

@[expose] public section

theorem rect_three {u v w d e f r B : ℕ} (hde : e < d) (hef : f < e) (hf : 0 < f)
    (hbudget : u*d+v*e+w*f+B = r)
    (h1 : u*d+d*(d-1) < r)
    (h2 : u*d+v*e+d*(e-1) < r)
    (h3 : u*d+v*e+w*f+d*(f-1) < r)
    (rev : Bool) :
    (RightSystem.mk r (if rev then [(u,d),(w,f),(v,e)] else [(u,d),(v,e),(w,f)]) B 0).rect = true := by
  have hfd : f ≤ d := by omega
  have hed : e ≤ d := hde.le
  have hfe : f ≤ e := hef.le
  have hdf : ¬d ≤ f := by omega
  have hde' : ¬d ≤ e := by omega
  have hef' : ¬e ≤ f := by omega
  have hposD : 0 < d := by omega
  have hposE : 0 < e := by omega
  have hee := Nat.mul_le_mul_right (e-1) hed
  have hef'' := Nat.mul_le_mul_right (f-1) hed
  have hff := Nat.mul_le_mul_right (f-1) hfd
  have hb' : ((u*d+v*e+w*f+B : ℕ) : ℤ) = r := by exact_mod_cast hbudget
  cases rev <;> by_cases hu : u = 0 <;> by_cases hv : v = 0 <;> by_cases hw : w = 0 <;>
    simp [RightSystem.rect,RightSystem.nominal,prefixMargins,List.insertionSort_cons,List.insertionSort_nil,List.orderedInsert_cons,List.orderedInsert_nil,
      hu,hv,hw,hdf,hde',hef',hed,hfe,hfd,hf,hposD,hposE, add_assoc] at * <;> omega

def state (h a b : ℕ) (tag : GroupTag) (dual : Bool) : MixedState :=
  ⟨4,h,a,b,[],tag,dual,0⟩

private theorem balanced_nat {h a b : ℕ} (bal : Balanced h a b) :
    a*tangentSize 4 h+b*(h+1) = capacity 4 h := by
  unfold Balanced at bal
  unfold tangentSize
  exact_mod_cast bal

private theorem valid_state {h a b : ℕ} {tag : GroupTag} {dual : Bool}
    (hh : 2 ≤ h) (bal : Balanced h a b) :
    (state h a b tag dual).validBudget [] = true := by
  have hb := balanced_nat bal
  simp only [MixedState.validBudget,state,List.map_nil,List.sum_nil,add_zero,replayCapacity_eq,
    Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨rfl,by decide,hh,by exact_mod_cast hb⟩

theorem check_internal {h a b α β : ℕ} {tag : GroupTag} {dual : Bool} (hh : 4 ≤ h)
    (ha : α ≤ a) (hb : β ≤ b) (parent : Balanced h a b) (child : Balanced (h-1) α (a-α+β))
    (h1 : (a-α)*(3*h+1)+(3*h+1)*(3*h) < capacity 3 h)
    (h2 : (a-α)*(3*h+1)+(b-β)*(h+1)+(3*h+1)*h < capacity 3 h)
    (h3 : (a-α)*(3*h+1)+(b-β)*(h+1)+α*4+(3*h+1)*3 < capacity 3 h) :
    let step : InternalStep := ⟨α,β,0⟩
    step.check (state h a b tag dual) = some (state (h-1) α (a-α+β) .cone dual,
      step.ordinaryRight (state h a b tag dual)) := by
  intro step
  have hL : HyperplaneBudgets.leftBudget 4 h a α β = capacity 4 (h-1) := by
    have he : h-1+1 = h := by omega
    simpa only [HyperplaneBudgets.leftBudget,tangentSize,he] using balanced_nat child
  have hR : HyperplaneBudgets.rightBudget 4 h a b α β = capacity 3 h := by
    have H := HyperplaneBudgets.budget_sum 4 h a b α β (by decide) (by omega) ha hb
    change _ + _ = a*tangentSize 4 h+b*(h+1) at H
    rw [balanced_nat parent,hL] at H
    have he : capacity 4 h = capacity 4 (h-1)+capacity 3 h := by
      have := (capacities (by omega : 1 ≤ h)).1
      exact_mod_cast this
    omega
  have hrect : (step.ordinaryRight (state h a b tag dual)).rect = true := by
    have hd : 4 < h+1 := by omega
    have hbudget : (a-α)*(3*h+1)+(b-β)*(h+1)+α*4+β = capacity 3 h := by
      unfold HyperplaneBudgets.rightBudget at hR
      linarith only [hR]
    have hm1 : (a-α)*(3*h+1)+(3*h+1)*((3*h+1)-1) < capacity 3 h := by simpa using h1
    have hm2 : (a-α)*(3*h+1)+(b-β)*(h+1)+(3*h+1)*((h+1)-1) < capacity 3 h := by simpa using h2
    simpa only [InternalStep.ordinaryRight,state,step,show 4-1=3 by decide,tangentSize,sub_zero,
      replayCapacity_eq,ite_true] using rect_three (show h+1 < 3*h+1 by omega) hd (by decide)
        hbudget hm1 hm2 h3 true
  have hv : (state h a b tag dual).validBudget [] = true := valid_state (by omega) parent
  have hw : (state (h-1) α (a-α+β) .cone dual).validBudget [] = true := valid_state (by omega) child
  have hcomp : Compatible 0 0 0 := by decide
  have hc : (decide (3 ≤ h ∧ α ≤ a ∧ β ≤ b ∧ Compatible 0 0 0)) = true :=
    decide_eq_true ⟨by omega,ha,hb,hcomp⟩
  have hl : ((HyperplaneBudgets.leftBudget 4 h a α β : ℕ) : ℤ) = replayCapacity 4 (h-1) := by
    rw [hL,replayCapacity_eq]
  unfold InternalStep.check
  dsimp only [InternalStep.ordinaryRight,step]
  simp only [MixedState.projections,state,List.mapM_nil,pure,bind,Option.bind_some,
    List.filter_nil,List.map_nil,List.sum_nil,Nat.add_zero,List.append_nil,sub_zero]
  change (if !((state h a b tag dual).validBudget [] && decide (3 ≤ h ∧ α ≤ a ∧ β ≤ b ∧
      Compatible 0 0 0)) then none else
      if decide (((HyperplaneBudgets.leftBudget 4 h a α β : ℕ) : ℤ) = replayCapacity 4 (h-1)) &&
        (state (h-1) α (a-α+β) .cone dual).validBudget [] &&
        (step.ordinaryRight (state h a b tag dual)).rect then
        some (state (h-1) α (a-α+β) .cone dual,step.ordinaryRight (state h a b tag dual))
      else none) = _
  simp [hv,hw,hc,hl,hrect]
  exact ⟨rfl,rfl⟩

theorem check_paired_state {h a b β m c : ℕ} {tag : GroupTag} {dual : Bool}
    (hh : 2 ≤ h) (bal : Balanced h a b) (hb : β+2*m+c=b)
    (hl : (a+β)*h+m=capacity 4 (h-1)) (hr : (Terminal.pairedRight (state h a b tag dual) β m c).rect = true) :
    Terminal.check (state h a b tag dual) (.paired β m c) = true := by
  have hv : (state h a b tag dual).validBudget [] = true := valid_state hh bal
  unfold Terminal.check
  simp only [MixedState.projections,state,List.mapM_nil,pure,Id.run]
  change (if !((state h a b tag dual).validBudget [] && decide ((0 : ℤ) = 0)) then false
      else true && decide (4 ≤ (4 : ℕ) ∧ β+2*m+c=b ∧
        (a+β)*h+m=replayCapacity 4 (h-1)) &&
        (Terminal.pairedRight (state h a b tag dual) β m c).rect) = true
  simp [hv,hb,hl,hr,replayCapacity_eq]

end
end BDD.GeneralDegree.Funnel4
