module

public import BDdGLeanFormalization.GeneralDegree.FunnelChecks
public import BDdGLeanFormalization.GeneralDegree.BalancedResidue

/-! # Checked balanced ordinary steps in arbitrary degree -/

namespace BDD.GeneralDegree.UniformMixed

@[expose] public section

def state (q h a b : ℕ) (tag : GroupTag) (dual : Bool) : MixedState :=
  ⟨q,h,a,b,[],tag,dual,0⟩

def Balanced (q h a b : ℕ) : Prop :=
  a*tangentSize q h+b*(h+1) = capacity q h

def Reserve (q h b : ℕ) : Prop :=
  7*capacity q h ≤ 8*b*(h+1)^2

set_option maxHeartbeats 500000 in
theorem rect_three_of_margins {u v w d e f r B : ℕ} (rev : Bool) (hde : e < d) (hef : f ≤ e) (hstrict : rev = true → f < e) (hf : 0 < f)
    (hbudget : u*d+v*e+w*f+B = r)
    (h1 : u*d+d*(d-1) < r)
    (h2 : u*d+v*e+d*(e-1) < r)
    (h3 : u*d+v*e+w*f+d*(f-1) < r)
    :
    (RightSystem.mk r (if rev then [(u,d),(w,f),(v,e)] else [(u,d),(v,e),(w,f)]) B 0).rect = true := by
  by_cases he : f = e
  · subst f
    cases rev
    · have hnd : ¬d ≤ e := by omega
      have hposD : 0 < d := by omega
      have hm := Nat.mul_le_mul_right (e-1) hde.le
      have hb' : ((u*d+v*e+w*e+B : ℕ) : ℤ) = r := by exact_mod_cast hbudget
      by_cases hu : u = 0 <;> by_cases hv : v = 0 <;> by_cases hw : w = 0 <;>
        simp [RightSystem.rect,RightSystem.nominal,prefixMargins,List.insertionSort_cons,
          List.insertionSort_nil,List.orderedInsert_cons,List.orderedInsert_nil,
          hu,hv,hw,hnd,hde.le,hf,hposD, add_assoc] at * <;> omega
    · exact (lt_irrefl _ (hstrict rfl)).elim
  · exact Funnel4.rect_three hde (lt_of_le_of_ne hef he) hf hbudget h1 h2 h3 rev

theorem valid_state {q h a b : ℕ} {tag : GroupTag} {dual : Bool}
    (hq : 2 ≤ q) (hh : 2 ≤ h) (bal : Balanced q h a b) :
    (state q h a b tag dual).validBudget [] = true := by
  have hb := bal
  simp only [MixedState.validBudget,state,List.map_nil,List.sum_nil,add_zero,replayCapacity_eq,
    Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨rfl,hq,hh,by exact_mod_cast hb⟩

theorem check_internal_of_rect {q h a b α β : ℕ} {tag : GroupTag} {dual : Bool} (hq : 2 ≤ q) (hh : 3 ≤ h)
    (ha : α ≤ a) (hb : β ≤ b) (parent : Balanced q h a b) (child : Balanced q (h-1) α (a-α+β))
    (hrect : (InternalStep.ordinaryRight ⟨α,β,0⟩ (state q h a b tag dual)).rect = true) :
    let step : InternalStep := ⟨α,β,0⟩
    step.check (state q h a b tag dual) = some (state q (h-1) α (a-α+β) .cone dual,
      step.ordinaryRight (state q h a b tag dual)) := by
  intro step
  have hL : HyperplaneBudgets.leftBudget q h a α β = capacity q (h-1) := by
    have he : h-1+1 = h := by omega
    simpa only [Balanced,HyperplaneBudgets.leftBudget,tangentSize,he] using child
  have hv : (state q h a b tag dual).validBudget [] = true := valid_state hq (by omega) parent
  have hw : (state q (h-1) α (a-α+β) .cone dual).validBudget [] = true := valid_state hq (by omega) child
  have hcomp : Compatible 0 0 0 := by decide
  have hc : (decide (3 ≤ h ∧ α ≤ a ∧ β ≤ b ∧ Compatible 0 0 0)) = true :=
    decide_eq_true ⟨hh,ha,hb,hcomp⟩
  have hl : ((HyperplaneBudgets.leftBudget q h a α β : ℕ) : ℤ) = replayCapacity q (h-1) := by
    rw [hL,replayCapacity_eq]
  unfold InternalStep.check
  dsimp only [InternalStep.ordinaryRight,step]
  simp only [MixedState.projections,state,List.mapM_nil,pure,bind,Option.bind_some,
    List.filter_nil,List.map_nil,List.sum_nil,Nat.add_zero,List.append_nil,sub_zero]
  change (if !((state q h a b tag dual).validBudget [] && decide (3 ≤ h ∧ α ≤ a ∧ β ≤ b ∧
      Compatible 0 0 0)) then none else
      if decide (((HyperplaneBudgets.leftBudget q h a α β : ℕ) : ℤ) = replayCapacity q (h-1)) &&
        (state q (h-1) α (a-α+β) .cone dual).validBudget [] &&
        (step.ordinaryRight (state q h a b tag dual)).rect then
        some (state q (h-1) α (a-α+β) .cone dual,step.ordinaryRight (state q h a b tag dual))
      else none) = _
  simp [hv,hw,hc,hl]
  exact ⟨hrect,rfl,rfl⟩

theorem check_paired_state {q h a b β m c : ℕ} {tag : GroupTag} {dual : Bool}
    (hq : 4 ≤ q) (hh : 2 ≤ h) (bal : Balanced q h a b) (hb : β+2*m+c=b)
    (hl : (a+β)*h+m=capacity q (h-1)) (hr : (Terminal.pairedRight (state q h a b tag dual) β m c).rect = true) :
    Terminal.check (state q h a b tag dual) (.paired β m c) = true := by
  have hv : (state q h a b tag dual).validBudget [] = true := valid_state (by omega) hh bal
  unfold Terminal.check
  simp only [MixedState.projections,state,List.mapM_nil,pure,Id.run]
  change (if !((state q h a b tag dual).validBudget [] && decide ((0 : ℤ) = 0)) then false
      else true && decide (4 ≤ q ∧ β+2*m+c=b ∧
        (a+β)*h+m=replayCapacity q (h-1)) &&
        (Terminal.pairedRight (state q h a b tag dual) β m c).rect) = true
  simp [hv,hb,hl,hr,hq,replayCapacity_eq]


theorem capacity_split {q h : ℕ} (hq : 1 ≤ q) (hh : 1 ≤ h) :
    capacity q (h-1)+capacity (q-1) h = capacity q h := by
  unfold capacity
  rw [show q+(h-1)=q+h-1 by omega,show q-1+h=q+h-1 by omega]
  exact HyperplaneBudgets.capacity_sum _ _ hq

theorem right_budget {q h a b α β : ℕ} (hq : 1 ≤ q) (hh : 1 ≤ h)
    (ha : α ≤ a) (hb : β ≤ b) (bal : Balanced q h a b)
    (child : Balanced q (h-1) α (a-α+β)) :
    (a-α)*tangentSize (q-1) h+α*q+(b-β)*(h+1)+β = capacity (q-1) h := by
  have hl : HyperplaneBudgets.leftBudget q h a α β = capacity q (h-1) := by
    simpa [Balanced,HyperplaneBudgets.leftBudget,tangentSize,Nat.sub_add_cancel hh] using child
  have hb := HyperplaneBudgets.budget_sum q h a b α β hq hh ha hb
  rw [hl,show a*(q*h+1)+b*(h+1)=capacity q h from bal,← capacity_split hq hh] at hb
  exact Nat.add_left_cancel hb

theorem ordinary_rect {q h a b α β : ℕ} {tag : GroupTag} {dual : Bool}
    (hq : 4 ≤ q) (hh : 3 ≤ h)
    (budget : (a-α)*tangentSize (q-1) h+α*q+(b-β)*(h+1)+β = capacity (q-1) h)
    (h1 : let T := tangentSize (q-1) h
          (a-α)*T+T*(T-1) < capacity (q-1) h)
    (h2 : q < h+1 → (a-α)*tangentSize (q-1) h+(b-β)*(h+1)+tangentSize (q-1) h*h <
      capacity (q-1) h)
    (h3 : h+1 ≤ q → (a-α)*tangentSize (q-1) h+α*q+tangentSize (q-1) h*(q-1) <
      capacity (q-1) h)
    (h4 : let T := tangentSize (q-1) h
          (a-α)*T+α*q+(b-β)*(h+1)+T*(min h (q-1)) < capacity (q-1) h) :
    (InternalStep.ordinaryRight ⟨α,β,0⟩ (state q h a b tag dual)).rect = true := by
  let T := tangentSize (q-1) h
  change (a-α)*T+α*q+(b-β)*(h+1)+β = capacity (q-1) h at budget
  change (a-α)*T+α*q+(b-β)*(h+1)+T*(min h (q-1)) < capacity (q-1) h at h4
  have hTh : h+1 < T := by
    unfold T tangentSize
    have hm := Nat.mul_le_mul_right h (show 2 ≤ q-1 by omega)
    omega
  have hTq : q < T := by
    unfold T tangentSize
    have hm := Nat.mul_le_mul_left (q-1) (show 2 ≤ h by omega)
    omega
  by_cases he : q < h+1
  · have hmax : min h (q-1) = q-1 := min_eq_right (by omega)
    have hl : (a-α)*T+(b-β)*(h+1)+α*q+T*(q-1) < capacity (q-1) h := by
      rw [hmax] at h4
      omega
    have heq : (a-α)*T+(b-β)*(h+1)+α*q+β=capacity (q-1) h := by omega
    simpa only [InternalStep.ordinaryRight,state,sub_zero,replayCapacity_eq,ite_true] using
      rect_three_of_margins true hTh he.le (fun _ => he) (by omega)
        heq h1 (by simpa using h2 he) hl
  · have he' : h+1 ≤ q := by omega
    have hm : min h (q-1) = h := min_eq_left (by omega)
    have hl : (a-α)*T+α*q+(b-β)*(h+1)+T*((h+1)-1) < capacity (q-1) h := by
      rw [hm] at h4
      simpa only [Nat.add_sub_cancel] using h4
    simpa only [InternalStep.ordinaryRight,state,sub_zero,replayCapacity_eq,Bool.false_eq_true,ite_false] using
      rect_three_of_margins false hTq he' (by simp) (by omega)
        budget h1 (h3 he') hl

end
end BDD.GeneralDegree.UniformMixed
