module

public import BDdGLeanFormalization.GeneralDegree.FixedRectangular.FourSeed
public import BDdGLeanFormalization.GeneralDegree.SmallBlocks.GraphMaps
public import BDdGLeanFormalization.ExteriorSquareInterpolation
public import BDdGLeanFormalization.HyperplaneExterior
import Mathlib.Tactic

/-! The FOUR block is a single linear image in a square graph layer. -/

open Module exteriorPower exteriorPower.Hyperplane ExteriorSquare ThreePlane

namespace BDD.GeneralDegree.FixedRectangular.Four

@[expose] public section

variable (K : Type*) [Field K]

/-- The two three-planes share the extra line and have complementary
coordinate pairs modulo that line. -/
noncomputable def squarePlanes (i : Fin 2) : Submodule K ((Ax → K) × K) :=
  outside (planes K i) 0

def leftParameters : ((Ax → K) × K) →ₗ[K] Triple K :=
  LinearMap.pi fun i : Fin 3 => ![
    (LinearMap.proj (0 : Ax)).comp (LinearMap.fst K _ _) + LinearMap.snd K _ _,
    (LinearMap.proj (1 : Ax)).comp (LinearMap.fst K _ _) + LinearMap.snd K _ _,
    LinearMap.snd K _ _] i

def rightParameters : ((Ax → K) × K) →ₗ[K] Triple K :=
  LinearMap.pi fun i : Fin 3 => ![
    (LinearMap.proj (2 : Ax)).comp (LinearMap.fst K _ _),
    (LinearMap.proj (3 : Ax)).comp (LinearMap.fst K _ _),
    0] i

/-- One map of the entire seed. The images of the common line in the
two graph parametrizations agree, so the shared coordinate is counted once. -/
def graphLinear : ((Ax → K) × K) →ₗ[K] Space K (Fin 2) :=
  (graphMap blockTwo 0).comp (leftParameters K) +
    (graphMap blockTwo 1).comp (rightParameters K)

private theorem graph_ones :
    graphMap (K := K) blockTwo 0 (fun _ => 1) = graphMap blockTwo 1 (fun _ => 1) := by
  apply Prod.ext
  · funext i
    fin_cases i <;> simp [graphMap, blockTwo, Fin.sum_univ_three]
  · rfl

private theorem mem_planes {x : Ax → K} {i : Fin 2} :
    x ∈ planes K i ↔ ∀ j, j ∉ axes i → x j = 0 := by
  rw [planes, coordinateSpan, Basis.mem_span_image]
  simp only [Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff, Pi.basisFun_repr]
  exact forall_congr' fun j => ⟨fun h hj => not_not.mp (mt h hj), fun h hj => by
    by_contra hn
    exact hj (h hn)⟩

private theorem squarePlanes_eq (i : Fin 2) :
    squarePlanes K i = (planes K i).prod (⊤ : Submodule K K) := by
  rw [squarePlanes, outside, LinearMap.prod_eq_sup_map, Submodule.map_inr]
  congr 1
  ext x
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨by simp, Submodule.mem_top⟩
  · rintro ⟨hx, _⟩
    refine ⟨x.2, ?_⟩
    exact Prod.ext (by simpa using hx.symm) (by simp)

private theorem left_apply (z : (Ax → K) × K) :
    leftParameters K z = ![z.1 0 + z.2, z.1 1 + z.2, z.2] := by
  funext i
  fin_cases i <;> rfl

private theorem right_apply (z : (Ax → K) × K) :
    rightParameters K z = ![z.1 2, z.1 3, 0] := by
  funext i
  fin_cases i <;> rfl

theorem squarePlanes_map_graphLinear (i : Fin 2) :
    (squarePlanes K i).map (graphLinear K) = (graphMap blockTwo i).range := by
  rw [squarePlanes_eq]
  ext z
  constructor
  · rintro ⟨⟨x,t⟩, hx, rfl⟩
    have h := (mem_planes K).mp hx.1
    fin_cases i
    · refine ⟨leftParameters K (x,t), ?_⟩
      have hr : rightParameters K (x,t) = 0 := by
        rw [right_apply, h 2 (by decide +kernel), h 3 (by decide +kernel)]
        funext j
        fin_cases j <;> rfl
      simp [graphLinear, hr]
    · refine ⟨(fun _ => t) + rightParameters K (x,t), ?_⟩
      have hl : leftParameters K (x,t) = fun _ => t := by
        rw [left_apply, h 0 (by decide +kernel), h 1 (by decide +kernel)]
        funext j
        fin_cases j <;> simp
      have hscalar : graphMap blockTwo 0 (fun _ => t) =
          graphMap blockTwo 1 (fun _ => t) := by
        have hc : (fun _ : Fin 3 => t) = t • (fun _ : Fin 3 => (1 : K)) := by
          funext j; simp
        rw [hc, map_smul, map_smul, graph_ones]
      simp [graphLinear, hl, hscalar]
  · rintro ⟨x,rfl⟩
    fin_cases i
    · refine ⟨(![x 0-x 2,x 1-x 2,0,0],x 2), ⟨(mem_planes K).mpr ?_, Submodule.mem_top⟩, ?_⟩
      · intro j hj
        fin_cases j <;> simp_all [axes]
      · have hl : leftParameters K (![x 0-x 2,x 1-x 2,0,0],x 2) = x := by
          rw [left_apply]
          funext j
          fin_cases j <;> simp
        have hr : rightParameters K (![x 0-x 2,x 1-x 2,0,0],x 2) = 0 := by
          rw [right_apply]
          funext j
          fin_cases j <;> rfl
        simp [graphLinear, hl, hr]
    · refine ⟨(![0,0,x 0-x 2,x 1-x 2],x 2), ⟨(mem_planes K).mpr ?_, Submodule.mem_top⟩, ?_⟩
      · intro j hj
        fin_cases j <;> simp_all [axes]
      · have hl : leftParameters K (![0,0,x 0-x 2,x 1-x 2],x 2) =
            (x 2) • (fun _ => 1) := by
          rw [left_apply]
          funext j
          fin_cases j <;> simp
        have hr : (x 2) • (fun _ : Fin 3 => (1 : K)) +
            rightParameters K (![0,0,x 0-x 2,x 1-x 2],x 2) = x := by
          rw [right_apply]
          funext j
          fin_cases j <;> simp
        simp only [graphLinear, LinearMap.add_apply, LinearMap.comp_apply, hl, map_smul, graph_ones]
        rw [← map_smul, ← map_add, hr]
        rfl

theorem squareTemplate_map_graphLinear :
    (⨆ i, powerPiece (squarePlanes K i) 2).map (exteriorPower.map 2 (graphLinear K)) =
      ⨆ i, powerPiece (graphMap (K := K) blockTwo i).range 2 := by
  rw [Submodule.map_iSup]
  exact iSup_congr fun i => by
    exact (powerPiece_map_linear (graphLinear K) (squarePlanes K i) 2).trans
      (congrArg (fun U => powerPiece U 2) (squarePlanes_map_graphLinear K i))

end
end BDD.GeneralDegree.FixedRectangular.Four
