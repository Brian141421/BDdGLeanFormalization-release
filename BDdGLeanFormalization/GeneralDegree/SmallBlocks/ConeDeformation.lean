module

public import BDdGLeanFormalization.GeneralDegree.SmallBlocks.GraphMaps
public import BDdGLeanFormalization.GeneralDegree.SmallBlocks.Transfer
import Mathlib.Tactic

/-! # The explicit affine common-line deformations of the two local plane tuples -/

open Module Matrix Set exteriorPower

namespace BDD.GeneralDegree.SmallBlocks

@[expose] public section

variable (K : Type*) [Field K]

theorem fiveConfiguration_planes (i : Fin 3) : (Five.configuration K).planes i = fivePlane K i := by
  rw [fivePlane, frameMap_range]
  change Five.framesActual.plane K i = _
  unfold Frames.plane
  congr 1
  apply congrArg Set.range
  funext j k
  simp [Frames.frame, Five.framesActual, Frames.data]
  rw [finSumFinEquiv_symm_apply_castAdd]
  rfl

theorem twoConfiguration_planes (i : Fin 4) : (Two.configuration K).planes i = twoPlane K i := by
  rw [twoPlane, frameMap_range]
  change Two.framesActual.plane K i = _
  unfold Frames.plane
  congr 1
  apply congrArg Set.range
  funext j k
  simp [Frames.frame, Two.framesActual, Frames.data]
  rw [finSumFinEquiv_symm_apply_castAdd]
  rfl

def axis {n : ℕ} (i : Fin n) : Fin n → K := Pi.single i 1

def fiveAffine (t : K) : Fin 3 → Fin 3 → Fin 7 → K :=
  ![![axis K 0,axis K 1,axis K 2],
    ![axis K 0+t • axis K 5,axis K 3,axis K 4],
    ![axis K 0+t • (axis K 1+axis K 3),axis K 5,axis K 6]]

def twoAffine (t : K) : Fin 4 → Fin 3 → Fin 9 → K :=
  ![![axis K 0,axis K 1,axis K 2],
    ![axis K 0+t • axis K 7,axis K 3,axis K 4],
    ![axis K 0+t • axis K 8,axis K 5,axis K 6],
    ![axis K 0+t • (axis K 1+axis K 3+axis K 5),
      axis K 7+t • (axis K 2+axis K 4+axis K 6),axis K 8+t • axis K 4]]

theorem fiveAffine_eq (t : K) (i j : Fin 3) :
    fiveAffine K t i j = fiveAffine K 0 i j + t • (fiveAffine K 1 i j-fiveAffine K 0 i j) := by
  fin_cases i <;> fin_cases j <;> simp [fiveAffine]

theorem twoAffine_eq (t : K) (i : Fin 4) (j : Fin 3) :
    twoAffine K t i j = twoAffine K 0 i j + t • (twoAffine K 1 i j-twoAffine K 0 i j) := by
  fin_cases i <;> fin_cases j <;> simp [twoAffine]

/-- The FIVE specialization has one common axis and three complementary coordinate pairs. -/
theorem fiveAffine_zero (i j : Fin 3) :
    fiveAffine K 0 i j = ![axis K 0, axis K (Fin.ofNat _ (2*i.val+1)), axis K (Fin.ofNat _ (2*i.val+2))] j := by
  fin_cases i <;> fin_cases j <;> simp [fiveAffine]
  rfl

/-- The TWO specialization has one common axis and four complementary coordinate pairs. -/
theorem twoAffine_zero (i : Fin 4) (j : Fin 3) :
    twoAffine K 0 i j = ![axis K 0, axis K (Fin.ofNat _ (2*i.val+1)), axis K (Fin.ofNat _ (2*i.val+2))] j := by
  fin_cases i <;> fin_cases j <;> simp [twoAffine]
  rfl

abbrev projection {n : ℕ} (i : Fin n) : (Fin n → K) →ₗ[K] K :=
  LinearMap.proj i

def fiveChange (t : K) : (Fin 7 → K) →ₗ[K] (Fin 7 → K) := LinearMap.pi
  ![-projection K (n := 7) 0+projection K (n := 7) 1+projection K (n := 7) 3,
    t • projection K (n := 7) 1, projection K (n := 7) 2-projection K (n := 7) 6,
    t • projection K (n := 7) 4, projection K (n := 7) 5-projection K (n := 7) 6, t • projection K (n := 7) 3, projection K (n := 7) 6]

def fiveChangeInv (t : K) : (Fin 7 → K) →ₗ[K] (Fin 7 → K) := LinearMap.pi
  ![t⁻¹ • (projection K (n := 7) 1+projection K (n := 7) 5)-projection K (n := 7) 0,
    t⁻¹ • projection K (n := 7) 1,projection K (n := 7) 2+projection K (n := 7) 6,
    t⁻¹ • projection K (n := 7) 5,t⁻¹ • projection K (n := 7) 3,projection K (n := 7) 4+projection K (n := 7) 6,projection K (n := 7) 6]

def twoChange (t : K) : (Fin 9 → K) →ₗ[K] (Fin 9 → K) := LinearMap.pi
  ![t • projection K (n := 9) 0-projection K (n := 9) 1-projection K (n := 9) 2+projection K (n := 9) 4+projection K (n := 9) 8,
    t^2 • projection K (n := 9) 0,t^2 • projection K (n := 9) 1,t^2 • projection K (n := 9) 3,
    t^2 • (projection K (n := 9) 4+projection K (n := 9) 5), t^2 • projection K (n := 9) 6,t^2 • projection K (n := 9) 7,
    t • projection K (n := 9) 4,t • projection K (n := 9) 8]

def twoChangeInv (t : K) : (Fin 9 → K) →ₗ[K] (Fin 9 → K) := LinearMap.pi
  ![(t^2)⁻¹ • projection K (n := 9) 1,(t^2)⁻¹ • projection K (n := 9) 2,
    t⁻¹ • (projection K (n := 9) 1+projection K (n := 9) 7+projection K (n := 9) 8)-
      (t^2)⁻¹ • projection K (n := 9) 2-projection K (n := 9) 0,
    (t^2)⁻¹ • projection K (n := 9) 3,t⁻¹ • projection K (n := 9) 7,
    (t^2)⁻¹ • projection K (n := 9) 4-t⁻¹ • projection K (n := 9) 7,
    (t^2)⁻¹ • projection K (n := 9) 5,(t^2)⁻¹ • projection K (n := 9) 6,t⁻¹ • projection K (n := 9) 8]

theorem fiveChange_inv_right (t : K) (ht : t ≠ 0) :
    (fiveChange K t).comp (fiveChangeInv K t) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  funext i
  fin_cases i <;>
    simp [fiveChange,fiveChangeInv,smul_eq_mul] <;>
    field_simp [ht]; ring

theorem fiveChange_inv_left (t : K) (ht : t ≠ 0) :
    (fiveChangeInv K t).comp (fiveChange K t) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  funext i
  fin_cases i <;>
    simp [fiveChange,fiveChangeInv,smul_eq_mul] <;>
    field_simp [ht]; ring

def fiveEquiv (t : K) (ht : t ≠ 0) : (Fin 7 → K) ≃ₗ[K] (Fin 7 → K) :=
  LinearEquiv.ofLinearMap (fiveChange K t) (fiveChangeInv K t)
    (fiveChange_inv_right K t ht) (fiveChange_inv_left K t ht)

theorem twoChange_inv_right (t : K) (ht : t ≠ 0) :
    (twoChange K t).comp (twoChangeInv K t) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  funext i
  fin_cases i <;>
    simp [twoChange,twoChangeInv,smul_eq_mul] <;>
    field_simp [ht] <;> ring

theorem twoChange_inv_left (t : K) (ht : t ≠ 0) :
    (twoChangeInv K t).comp (twoChange K t) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  funext i
  fin_cases i <;>
    simp [twoChange,twoChangeInv,smul_eq_mul] <;>
    field_simp [ht] <;> ring

def twoEquiv (t : K) (ht : t ≠ 0) : (Fin 9 → K) ≃ₗ[K] (Fin 9 → K) :=
  LinearEquiv.ofLinearMap (twoChange K t) (twoChangeInv K t)
    (twoChange_inv_right K t ht) (twoChange_inv_left K t ht)

theorem fiveEquiv_linear (t : K) (ht : t ≠ 0) :
    (fiveEquiv K t ht).toLinearMap = fiveChange K t := rfl

theorem twoEquiv_linear (t : K) (ht : t ≠ 0) :
    (twoEquiv K t ht).toLinearMap = twoChange K t := rfl

def fiveFrameMix (t : K) : Fin 3 → Matrix (Fin 3) (Fin 3) K :=
  ![!![-1,1,0;0,t,0;0,0,1], !![1,0,0;0,t,0;0,0,1], !![0,1,0;t,0,0;0,0,1]]

def twoFrameMix (t : K) : Fin 4 → Matrix (Fin 3) (Fin 3) K :=
  ![!![t,-1,-1;t^2,0,0;0,t^2,0], !![0,1,0;t^2,0,0;0,t^2,t^2],
    !![0,0,1;t^2,0,0;0,t^2,0], !![t,0,0;0,t,0;0,0,t]]

theorem fiveFrameMix_det_ne_zero (t : K) (ht : t ≠ 0) (i : Fin 3) :
    (fiveFrameMix K t i).det ≠ 0 := by
  fin_cases i <;> simp [fiveFrameMix,Matrix.det_fin_three,ht]

theorem twoFrameMix_det_ne_zero (t : K) (ht : t ≠ 0) (i : Fin 4) :
    (twoFrameMix K t i).det ≠ 0 := by
  fin_cases i <;> simp [twoFrameMix,Matrix.det_fin_three,ht]

def frameMatrix {n : ℕ} (F : Fin 3 → Fin n → K) : Matrix (Fin n) (Fin 3) K :=
  Matrix.of fun i j => F j i

set_option maxHeartbeats 1000000 in
private theorem fiveChange_frame (t : K) (i : Fin 3) :
    (fiveChange K t).comp (frameMap K (SeedData.Five.frames.getD i.val [])) =
      (frameMatrix K (fiveAffine K t i) * fiveFrameMix K t i).mulVecLin := by
  apply (Pi.basisFun K (Fin 3)).ext
  intro j
  funext k
  simp only [LinearMap.comp_apply,Pi.basisFun_apply,frameMap, Matrix.mulVecLin_apply,
    Matrix.mulVec_single_one,Matrix.col_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [fiveChange,frameMatrix,fiveAffine,fiveFrameMix,axis,Matrix.mul_apply,Fin.sum_univ_three,
      SeedData.intEntry,SeedData.Five.frames,Pi.single_apply,Function.swap,smul_eq_mul]

set_option maxHeartbeats 1000000 in
private theorem twoChange_frame (t : K) (i : Fin 4) :
    (twoChange K t).comp (frameMap K (SeedData.Two.frames.getD i.val [])) =
      (frameMatrix K (twoAffine K t i) * twoFrameMix K t i).mulVecLin := by
  apply (Pi.basisFun K (Fin 3)).ext
  intro j
  funext k
  simp only [LinearMap.comp_apply,Pi.basisFun_apply,frameMap,Matrix.mulVecLin_apply,
    Matrix.mulVec_single_one,Matrix.col_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [twoChange,frameMatrix,twoAffine,twoFrameMix,axis,Matrix.mul_apply,Fin.sum_univ_three,
      SeedData.intEntry,SeedData.Two.frames,Pi.single_apply,Function.swap,smul_eq_mul] <;> ring

private theorem range_mul_of_det {n : ℕ} (F : Fin 3 → Fin n → K)
    (A : Matrix (Fin 3) (Fin 3) K) (ha : A.det ≠ 0) :
    (frameMatrix K F*A).mulVecLin.range = Submodule.span K (range F) := by
  rw [Matrix.mulVecLin_mul,LinearMap.range_comp,
    LinearMap.range_eq_top.2 (LinearMap.injective_iff_surjective.mp
      (Matrix.mulVec_injective_of_det_ne_zero ha)),Submodule.map_top,Matrix.range_mulVecLin]
  rfl

theorem fiveAffine_orbit (t : K) (ht : t ≠ 0) (i : Fin 3) :
    (fivePlane K i).map (fiveEquiv K t ht).toLinearMap =
      Submodule.span K (range (fiveAffine K t i)) := by
  rw [fivePlane,fiveEquiv_linear,← LinearMap.range_comp,fiveChange_frame]
  exact range_mul_of_det K _ _ (fiveFrameMix_det_ne_zero K t ht i)

theorem twoAffine_orbit (t : K) (ht : t ≠ 0) (i : Fin 4) :
    (twoPlane K i).map (twoEquiv K t ht).toLinearMap =
      Submodule.span K (range (twoAffine K t i)) := by
  rw [twoPlane,twoEquiv_linear,← LinearMap.range_comp,twoChange_frame]
  exact range_mul_of_det K _ _ (twoFrameMix_det_ne_zero K t ht i)

end
end BDD.GeneralDegree.SmallBlocks
