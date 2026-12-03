module

public import BDdGLeanFormalization.GeneralDegree.Multiway.MarkedGraph
import Mathlib.Tactic

/-! A single contraction construction for independently sized graph blocks. -/

namespace BDD.GeneralDegree.CubicAlternative

open ThreePlane

@[expose] public section

variable {K G : Type*} [Field K] [DecidableEq G]
    {I : G → Type*}

/-- Each row and column belongs to one component. The equality transport
identifies the local column index when both components agree. -/
def diagonalArray (U : ∀ g, I g → I g → Triple K) :
    (Σ g, I g) → (Σ g, I g) → Triple K :=
  fun i j => if h : j.1 = i.1 then U i.1 i.2 (h ▸ j.2) else 0

@[simp] theorem diagonalArray_same (U : ∀ g, I g → I g → Triple K)
    (g : G) (i j : I g) :
    diagonalArray U ⟨g,i⟩ ⟨g,j⟩ = U g i j := by simp [diagonalArray]

@[simp] theorem diagonalArray_other (U : ∀ g, I g → I g → Triple K)
    {g h : G} (hne : h ≠ g) (i : I g) (j : I h) :
    diagonalArray U ⟨g,i⟩ ⟨h,j⟩ = 0 := by simp [diagonalArray,hne]

variable [Fintype G] [∀ g, Fintype (I g)]

/-- The contraction on a dependent block diagonal has trivial kernel
whenever each constituent contraction has trivial kernel. -/
theorem diagonalArray_kernel (U : ∀ g, I g → I g → Triple K)
    (hU : ∀ g x, contractionSum (U g) x = 0 → x = 0)
    (x : (Σ g, I g) → Triple K) (hx : contractionSum (diagonalArray U) x = 0) :
    x = 0 := by
  have h (g : G) : contractionSum (U g) (fun i => x ⟨g,i⟩) = 0 := by
    funext i t
    have hh := congrFun (congrFun hx ⟨g,i⟩) t
    simp only [contractionSum,Fintype.sum_sigma] at hh
    rw [Finset.sum_eq_single g] at hh
    · simpa [contractionSum] using hh
    · intro a _ ha
      fin_cases t <;> simp [diagonalArray,ha,contraction]
    · simp
  funext i
  exact congrFun (hU i.1 _ (h i.1)) i.2

end
end BDD.GeneralDegree.CubicAlternative
