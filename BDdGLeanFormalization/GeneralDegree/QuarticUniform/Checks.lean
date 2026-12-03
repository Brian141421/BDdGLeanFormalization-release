module

public import BDdGLeanFormalization.GeneralDegree.QuarticUniform.Counts
import Mathlib.Tactic

/-! # Forward construction of checker equations from signed budgets -/

namespace BDD.GeneralDegree.QuarticUniform

open SmallBlocks UniformRoot
open UniformMixed (N L R)

@[expose] public section

theorem projection_sum (u v : ℕ) (P : Kind → Projection) (f : Projection → ℕ) :
    ((projectionList u v P).map fun (b,p) => b.count*f p).sum =
      u*f (P .five)+v*f (P .two) := by
  by_cases hu : u=0 <;> by_cases hv : v=0 <;> simp [projectionList,hu,hv]

theorem nominal_eq (s : MixedState) (u v : ℕ) (P : Kind → Projection) :
    nominal s (projectionList u v P) = s.tangents*tangentSize s.degree s.height+
      s.cones*(s.height+1)+u*(P .five).nominal+v*(P .two).nominal := by
  unfold nominal
  rw [projection_sum]
  omega

theorem routedRight_nominal (s : MixedState) (step : InternalStep) (u v : ℕ) (P : Kind → Projection) :
    (routedRight s step u v P).nominal =
      HyperplaneBudgets.rightBudget s.degree s.height s.tangents s.cones
        step.insideTangents step.insideCones + u*(P .five).right+v*(P .two).right := by
  by_cases hu : u=0 <;> by_cases hv : v=0 <;>
    simp [routedRight,RightSystem.nominal,HyperplaneBudgets.rightBudget,tangentSize,hu,hv] <;> omega

/-- The two nominal budgets sum to the parent nominal for the accepted local projections. -/
theorem split_budget {q h a b α β u v : ℕ} {e : ℤ} {tag : GroupTag} {dual : Bool}
    {P : Kind → Projection} (hq : 1 ≤ q) (hh : 1 ≤ h) (ha : α ≤ a) (hb : β ≤ b)
    (hp : ∀ j, localProjection q h tag dual j.block = some (P j))
    (hpar : (nominal ⟨q,h,a,b,blocks u v,tag,dual,e⟩ (projectionList u v P) : ℤ) = N q h+e)
    (hl : ((HyperplaneBudgets.leftBudget q h a α β +
      u*(P .five).left+v*(P .two).left : ℕ) : ℤ) = L q h) :
    ((HyperplaneBudgets.rightBudget q h a b α β+
      u*(P .five).right+v*(P .two).right : ℕ) : ℤ) = R q h+e := by
  have he := HyperplaneBudgets.budget_sum q h a b α β hq hh ha hb
  have h₁ := localProjection_budget hq (hp .five)
  have h₂ := localProjection_budget hq (hp .two)
  have hN := (UniformMixed.capacities hq hh).1
  rw [nominal_eq] at hpar
  change ((a*tangentSize q h+b*(h+1)+u*(P .five).nominal+v*(P .two).nominal : ℕ) : ℤ) = _ at hpar
  rw [h₁,h₂] at hpar
  have hes := congrArg (fun n : ℕ => (n : ℤ)) he
  push_cast at hpar hl hes ⊢
  unfold tangentSize at hpar
  push_cast at hpar
  linear_combination hpar-hl+hes+hN

/-- Build the exact original rectangular check from a sorted version of the five families. -/
theorem split_rect {q h a b α β u v : ℕ} {tag : GroupTag} {dual : Bool}
    {e : ℤ} {P : Kind → Projection} {pieces : List (ℕ×ℕ)} {p : ℕ}
    (hq : 1 ≤ q) (h₅ : 0 < (P .five).right) (h₂ : 0 < (P .two).right)
    (hbudget : ((HyperplaneBudgets.rightBudget q h a b α β+
      u*(P .five).right+v*(P .two).right : ℕ) : ℤ) = R q h+e)
    (hperm : [(a-α,tangentSize (q-1) h),(α,q),(b-β,h+1),(u,(P .five).right),(v,(P .two).right)].Perm pieces)
    (hs : pieces.Pairwise (fun x y => y.2 < x.2)) (hmax : ∀ x ∈ pieces, x.2 ≤ p)
    (hprefix : prefixMargins (capacity (q-1) h) p 0 pieces = true) :
    (routedRight ⟨q,h,a,b,blocks u v,tag,dual,e⟩ ⟨α,β,0⟩ u v P).rect = true := by
  let right := routedRight ⟨q,h,a,b,blocks u v,tag,dual,e⟩ ⟨α,β,0⟩ u v P
  have hamb : right.ambient = capacity (q-1) h := replayCapacity_eq _ _
  refine rect_of_sorted_prefixes (s := right) (u := p) (pieces := pieces) ?_ ?_ ?_ hs hmax ?_
  · have ht : 0 < tangentSize (q-1) h := Nat.succ_pos _
    by_cases hu : u=0 <;> by_cases hv : v=0 <;> simp [right,routedRight,hu,hv,h₅,h₂,ht,show 0 < q by omega]
  · rw [hamb]
    dsimp only [right]
    rw [routedRight_nominal]
    simpa [routedRight,UniformMixed.R] using hbudget
  · have he := hperm.filter (fun x : ℕ×ℕ => x.1 != 0)
    by_cases hu : u=0 <;> by_cases hv : v=0 <;>
      simpa [right,routedRight,hu,hv,List.filter_cons] using he
  · rwa [hamb]

theorem checked_split {q h a b α β u v : ℕ} {tag : GroupTag} {dual c : Bool}
    {e : ℤ} {P : Kind → Projection} {ps : List (BlockMultiplicity × Projection)}
    (hh : 3 ≤ h) (ha : α ≤ a) (hb : β ≤ b)
    (hp : ∀ j, localProjection q h tag dual j.block = some (P j))
    (hc : ∀ j, (P j).continues = c)
    (hpar : (⟨q,h,a,b,blocks u v,tag,dual,e⟩ : MixedState).validBudget (projectionList u v P) = true)
    (hL : ((HyperplaneBudgets.leftBudget q h a α β+
      u*(P .five).left+v*(P .two).left : ℕ) : ℤ) = L q h)
    (hps : (routedChild ⟨q,h,a,b,blocks u v,tag,dual,e⟩ ⟨α,β,0⟩ c).projections = some ps)
    (hcv : (routedChild ⟨q,h,a,b,blocks u v,tag,dual,e⟩ ⟨α,β,0⟩ c).validBudget ps = true)
    (hr : (routedRight ⟨q,h,a,b,blocks u v,tag,dual,e⟩ ⟨α,β,0⟩ u v P).rect = true) :
    (InternalStep.mk α β 0).check ⟨q,h,a,b,blocks u v,tag,dual,e⟩ =
      some (routedChild ⟨q,h,a,b,blocks u v,tag,dual,e⟩ ⟨α,β,0⟩ c,
        routedRight ⟨q,h,a,b,blocks u v,tag,dual,e⟩ ⟨α,β,0⟩ u v P) := by
  refine check_of_internalFacts rfl hp hc ⟨hpar,hh,ha,hb,?_,rfl,rfl,?_,⟨ps,hps,hcv⟩,hr⟩
  · simpa using compatible_right e
  · rw [projection_sum]
    simpa [UniformMixed.L,add_assoc] using hL

theorem blocks_loss (u v : ℕ) :
    ((blocks u v).map fun x => x.count*x.block.shape.loss).sum = 5*u+2*v := by
  by_cases hu : u=0 <;> by_cases hv : v=0 <;> simp [blocks,hu,hv,LocalBlock.shape,Nat.mul_comm]

def rootStep {d r : ℕ} (C : QuarticCounts d r) : RootStep :=
  ⟨false,C.a,C.b,blocks C.u C.v,rootOffset 4 d r,0⟩

def leftRoot {d r : ℕ} (C : QuarticCounts d r) : MixedState :=
  ⟨4,d-1,C.a,C.b-C.marked,blocks C.u C.v,.enhanced,false,rootOffset 4 d r⟩

def rightRoot {d r : ℕ} (C : QuarticCounts d r) : MixedState :=
  ⟨d,3,C.b-C.marked,C.a,blocks C.u C.v,.tangent,true,0⟩

theorem leftRoot_budget {d r : ℕ} (C : QuarticCounts d r) (hd : 5000 ≤ d) :
    (nominal (leftRoot C) (projectionList C.u C.v (fun j => enhancedProjection j (d-1))) : ℤ) =
      N 4 (d-1)+rootOffset 4 d r := by
  rw [nominal_eq]
  change ((C.a*tangentSize 4 (d-1)+(C.b-C.marked)*(d-1+1)+
    C.u*(3*(d-1+1)+5)+C.v*(4*(d-1+1)+2) : ℕ) : ℤ) = _
  simp only [Nat.sub_add_cancel (show 1 ≤ d by omega)]
  push_cast [Nat.cast_sub C.available,Nat.cast_sub (show 1 ≤ d by omega),tangentSize]
  unfold N
  have hb := C.left_balance
  push_cast at hb
  linear_combination hb

theorem rightRoot_budget {d r : ℕ} (C : QuarticCounts d r) (hd : 5000 ≤ d) :
    (nominal (rightRoot C) (projectionList C.u C.v (fun j => tangentProjection j d)) : ℤ) =
      N d 3 := by
  rw [nominal_eq]
  change (((C.b-C.marked)*tangentSize d 3+C.a*4+
    C.u*(3*tangentSize d 3-5)+C.v*(4*tangentSize d 3-2) : ℕ) : ℤ) = _
  have h₅ : 5 ≤ 3*tangentSize d 3 := by unfold tangentSize; omega
  have h₂ : 2 ≤ 4*tangentSize d 3 := by unfold tangentSize; omega
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub C.available,Nat.cast_sub h₅,Nat.cast_sub h₂]
  unfold tangentSize
  push_cast
  unfold N
  rw [capacity_swap d 3]
  have hb := C.right_balance
  push_cast at hb
  linear_combination hb

set_option maxHeartbeats 1000000 in
theorem root_checked {d r : ℕ} (C : QuarticCounts d r) (hd : 5000 ≤ d)
    (hr : (RootKey.mk 4 d r).critical) :
    (rootStep C).check ⟨4,d,r⟩ = some (leftRoot C,rightRoot C) := by
  have hw : (RootKey.mk 4 d r).wellFormed = true :=
    (RootKey.wellFormed_iff _).mpr ⟨show 4 ≤ 4 by decide,show 4 ≤ d by omega,hr,fun h => (show d ≠ 4 by omega) h.2.1⟩
  have hfit : (blocks C.u C.v).all (fun x => let u := x.block.shape
      decide (u.degree+1 ≤ 4 ∧ u.height+1 ≤ d ∧
        (u.degree = 2 ∧ 3 ≤ u.planes → 3*u.planes-2 ≤ d))) = true := by
    have h₁ : 4 < d := by omega
    have h₂ : 6 < d := by omega
    by_cases hu : C.u=0 <;> by_cases hv : C.v=0 <;>
      simp [blocks,hu,hv,LocalBlock.shape,h₁,h₂]
  let pl := projectionList C.u C.v (fun j => enhancedProjection j (d-1))
  let pr := projectionList C.u C.v (fun j => tangentProjection j d)
  have hl : (leftRoot C).projections = some pl :=
    projections_eq rfl (fun j => localProjection_enhanced j (show 6 ≤ d-1 by omega))
  have hR : (rightRoot C).projections = some pr :=
    projections_eq rfl (fun j => localProjection_dual_tangent j (show 8 ≤ d by omega))
  have vl : (leftRoot C).validBudget pl = true :=
    valid_of_budget rfl (show 2 ≤ 4 by decide) (show 2 ≤ d-1 by omega) (leftRoot_budget C hd)
  have vr : (rightRoot C).validBudget pr = true :=
    valid_of_budget rfl (show 2 ≤ d by omega) (show 2 ≤ 3 by decide) ((rightRoot_budget C hd).trans (add_zero _).symm)
  have hJ : ((blocks C.u C.v).map fun x => x.count*x.block.shape.planes).sum = C.marked := by
    have hh : (List.map (fun x : BlockMultiplicity => x.count*x.block.shape.planes) (blocks C.u C.v)) =
        List.map (fun x : BlockMultiplicity => x.block.shape.planes*x.count) (blocks C.u C.v) :=
      List.map_congr_left (fun x _ => Nat.mul_comm _ _)
    rw [hh]
    exact blocks_plane_count C.u C.v
  have he : (((r*tangentSize 4 d : ℕ) : ℤ)-replayCapacity 4 d) = rootOffset 4 d r := by
    rw [replayCapacity_eq,rootOffset,Nat.cast_mul]
  have hR' : (C.b : ℤ)*(3*d+1)+(C.a : ℤ)*4-(5*C.u+2*C.v : ℕ) =
      (capacity 3 d : ℤ) := by
    linear_combination C.right_balance
  have hL' := C.left_balance
  change (C.a : ℤ)*(4*((d : ℤ)-1)+1)+C.b*d+(5*C.u+2*C.v : ℕ) =
    (capacity 4 (d-1) : ℤ)+rootOffset 4 d r at hL'
  unfold RootStep.check
  dsimp only [rootStep]
  simp only [Bool.false_eq_true,ite_false,RootKey.nominal]
  simp only [hJ,blocks_loss,show (4-1 : ℕ) = 3 by decide]
  have hg : Compatible (((r*tangentSize 4 d : ℕ) : ℤ)-replayCapacity 4 d) (rootOffset 4 d r) 0 ∧
      (C.a : ℤ)*(((4 : ℕ) : ℤ)*((d : ℤ)-1)+1)+C.b*d+(5*C.u+2*C.v : ℕ) =
        (replayCapacity 4 (d-1) : ℤ)+rootOffset 4 d r ∧
      (C.b : ℤ)*((((4 : ℕ) : ℤ)-1)*d+1)+(C.a : ℤ)*((4 : ℕ) : ℤ)-(5*C.u+2*C.v : ℕ) =
        (replayCapacity 3 d : ℤ)+0 := by
    refine ⟨he.symm ▸ compatible_left _, ?_, ?_⟩
    · rw [replayCapacity_eq]; exact hL'
    · rw [replayCapacity_eq,add_zero]; exact hR'
  have hcounts : C.a+C.b=r ∧ C.marked ≤ C.b := ⟨C.total,C.available⟩
  simp only [hw,blocks_valid,hcounts,hfit,hg,Bool.and_true]
  change (do
    let ls ← (leftRoot C).projections
    let rs ← (rightRoot C).projections
    if (leftRoot C).validBudget ls && (rightRoot C).validBudget rs then some (leftRoot C,rightRoot C)
    else none) = _
  simp [hl,hR,vl,vr]

end
end BDD.GeneralDegree.QuarticUniform
