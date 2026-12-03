module

public import BDdGLeanFormalization.ExteriorSquareInterpolation
public import BDdGLeanFormalization.GeneralDegree.SmallBlocks.Packing
import Mathlib.Tactic

/-! # Explicit marked contraction blocks for the two square layers -/

open Module exteriorPower

namespace BDD.GeneralDegree.SmallBlocks

@[expose] public section

open ThreePlane

variable {K : Type*} [Field K]

/-- Block diagonal contraction with specified arrays on the diagonal. -/
def sumArray {I J : Type*} (U : I → I → Triple K) (V : J → J → Triple K) :
    (I ⊕ J) → (I ⊕ J) → Triple K :=
  Sum.elim (fun i => Sum.elim (U i) (fun _ => 0)) (fun j => Sum.elim (fun _ => 0) (V j))

@[simp] theorem contraction_zero_left (x : Triple K) : contraction 0 x = 0 := by
  funext i
  fin_cases i <;> simp [contraction]

theorem sumArray_kernel {I J : Type*} [Fintype I] [Fintype J]
    {U : I → I → Triple K} {V : J → J → Triple K}
    (hU : ∀ x, contractionSum U x = 0 → x = 0) (hV : ∀ x, contractionSum V x = 0 → x = 0)
    (x : (I ⊕ J) → Triple K) (hx : contractionSum (sumArray U V) x = 0) : x = 0 := by
  have hu : contractionSum U (x ∘ Sum.inl) = 0 := by
    funext i j
    simpa [contractionSum,sumArray,Fintype.sum_sum_type] using congrFun (congrFun hx (.inl i)) j
  have hv : contractionSum V (x ∘ Sum.inr) = 0 := by
    funext i j
    simpa [contractionSum,sumArray,Fintype.sum_sum_type] using congrFun (congrFun hx (.inr i)) j
  funext i
  cases i with
  | inl i => exact congrFun (hU _ hu) i
  | inr i => exact congrFun (hV _ hv) i

/-- A separate copy of the same array for each group label. -/
def repeatArray {G I : Type*} [DecidableEq G] (U : I → I → Triple K) :
    (G × I) → (G × I) → Triple K := fun i j => if i.1 = j.1 then U i.2 j.2 else 0

theorem repeatArray_kernel {G I : Type*} [DecidableEq G] [Fintype G] [Fintype I]
    {U : I → I → Triple K} (hU : ∀ x, contractionSum U x = 0 → x = 0)
    (x : (G × I) → Triple K) (hx : contractionSum (repeatArray U) x = 0) : x = 0 := by
  have hg (g : G) : contractionSum U (fun i => x (g,i)) = 0 := by
    funext i j
    have h := congrFun (congrFun hx (g,i)) j
    simp only [contractionSum,Fintype.sum_prod_type] at h
    rw [Finset.sum_eq_single g] at h
    · simpa [repeatArray,contractionSum] using h
    · intro g' _ he
      simp [repeatArray,Ne.symm he]
    · simp
  funext gi
  exact congrFun (hU _ (hg gi.1)) gi.2

/-- The ordered TWO group consists of two disjoint two-column blocks. -/
def blockFour (K : Type*) [Field K] : (Fin 2 ⊕ Fin 2) → (Fin 2 ⊕ Fin 2) → Triple K :=
  sumArray blockTwo blockTwo

theorem blockFour_kernel (x : (Fin 2 ⊕ Fin 2) → Triple K)
    (hx : contractionSum (blockFour K) x = 0) : x = 0 :=
  sumArray_kernel blockTwo_kernel blockTwo_kernel x hx

abbrev LayerIndex (u v z : ℕ) := ((Fin u × Fin 3) ⊕ (Fin v × (Fin 2 ⊕ Fin 2))) ⊕ Fin z

def layerArray {u v z : ℕ} (U : Fin z → Fin z → Triple K) :
    LayerIndex u v z → LayerIndex u v z → Triple K :=
  sumArray (sumArray (repeatArray blockThree) (repeatArray (blockFour K))) U

theorem layerArray_kernel {u v z : ℕ} {U : Fin z → Fin z → Triple K}
    (hU : ∀ x, contractionSum U x = 0 → x = 0) (x : LayerIndex u v z → Triple K)
    (hx : contractionSum (layerArray U) x = 0) : x = 0 :=
  sumArray_kernel (sumArray_kernel (repeatArray_kernel blockThree_kernel)
    (repeatArray_kernel blockFour_kernel)) hU x hx

theorem layerIndex_card (u v z : ℕ) : Fintype.card (LayerIndex u v z) = 3*u+4*v+z := by
  simp [Fintype.card_sum,Fintype.card_prod,Nat.mul_comm]

/-- With the old exterior square filled, the base plane and the specified
marked and unmarked graph planes fill the new exterior square. -/
theorem layer_fills {u v z : ℕ} {U : Fin z → Fin z → Triple K}
    (hU : ∀ x, contractionSum U x = 0 → x = 0) :
    oldPower (K := K) (I := LayerIndex u v z) ⊔ basePower ⊔
      (⨆ i, powerPiece (graphMap (layerArray U) i).range 2) = ⊤ := by
  let I := LayerIndex u v z
  let S := oldPower (K := K) (I := I)
  have hs : finrank K S = (Fintype.card I).choose 2 := by
    unfold S oldPower
    rw [LinearMap.finrank_range_of_inj (exteriorPower.map_injective_field LinearMap.inl_injective),
      exteriorPower.finrank_eq,Module.finrank_pi]
  have h := finrank_graph_extension_le (layerArray U) (layerArray_kernel hU) S le_rfl
  apply Submodule.eq_top_of_finrank_eq
  apply le_antisymm (Submodule.finrank_le _)
  rw [exteriorPower.finrank_eq,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi,Fintype.card_fin]
  rw [ExteriorSquare.choose_add_three]
  simpa only [hs] using h

end
end BDD.GeneralDegree.SmallBlocks
