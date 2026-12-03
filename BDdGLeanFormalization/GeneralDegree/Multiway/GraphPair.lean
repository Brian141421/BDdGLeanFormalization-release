module

public import BDdGLeanFormalization.ThreePlaneExtension
import Mathlib.Tactic

/-! The field-general two-slot array for a forward marked graph plane. -/

namespace BDD.GeneralDegree.Multiway
open ThreePlane
@[expose] public section

variable {K : Type*} [Field K]

/-- Two graph slots; mark column zero, leave column one ordinary.
Array rows are old coordinates, columns are graph maps. -/
def multiPairArray : Fin 2 → Fin 2 → Triple K :=
  ![![![1,0,0], ![1,0,1]], ![![0,1,0], ![0,0,1]]]

theorem multiPair_kernel (x : Fin 2 → Triple K)
    (h : contractionSum multiPairArray x = 0) : x = 0 := by
  have he (i : Fin 2) (j : Fin 3) := congrFun (congrFun h i) j
  have a := he 0 0
  have b := he 0 1
  have c := he 0 2
  have d := he 1 0
  have e := he 1 1
  have f := he 1 2
  simp [contractionSum, multiPairArray, contraction, Fin.sum_univ_two] at a b c d e f
  funext i j
  fin_cases i <;> fin_cases j <;> simp_all

end
end BDD.GeneralDegree.Multiway
