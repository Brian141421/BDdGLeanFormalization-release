module

public import BDdGLeanFormalization.GeneralDegree.Multiway.GraphPrefix
public import BDdGLeanFormalization.GeneralDegree.Multiway.Coordinates
public import BDdGLeanFormalization.GeneralDegree.SmallBlocks.GraphLayers
import Mathlib.Tactic

/-! A single linear map realizes a whole forward marked tuple in one layer. -/

open Module exteriorPower exteriorPower.Hyperplane

namespace BDD.GeneralDegree.Multiway

open ThreePlane SmallBlocks

@[expose] public section

variable {K : Type*} [Field K] {s : ℕ}

def markedGraphMap : ((Ax s → K) × K) →ₗ[K] Space K (Fin s × Fin 2) :=
  (LinearMap.pi fun j => (LinearMap.proj (pairAxis j.1 j.2)).comp (LinearMap.fst K _ _)).prod
    (LinearMap.pi fun t : Fin 3 => ![
      ∑ i : Fin s, (LinearMap.proj (pairAxis i 0)).comp (LinearMap.fst K _ _),
      ∑ i : Fin s, (LinearMap.proj (pairAxis i 1)).comp (LinearMap.fst K _ _),
      LinearMap.snd K _ _] t)

private theorem markedGraphMap_apply (z : (Ax s → K) × K) :
    markedGraphMap z =
      (fun j => z.1 (pairAxis j.1 j.2),
        ![∑ i : Fin s, z.1 (pairAxis i 0), ∑ i : Fin s, z.1 (pairAxis i 1), z.2]) := by
  apply Prod.ext
  · rfl
  · funext t
    fin_cases t <;> simp [markedGraphMap, LinearMap.sum_apply]

/-- The old factors recover all moving coordinates, and the third new
axis recovers the common coordinate. -/
theorem markedGraphMap_injective : Function.Injective (markedGraphMap (K := K) (s := s)) := by
  intro z w h
  rw [markedGraphMap_apply,markedGraphMap_apply] at h
  apply Prod.ext
  · funext a
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective a
    exact congrFun (congrArg Prod.fst h) (i,j)
  · exact congrFun (congrArg Prod.snd h) 2

private theorem forwardPlanes_mem {i : Fin s} {x : Ax s → K} :
    x ∈ forwardPlanes K i ↔ ∀ j : Fin s × Fin 2, j.1 ≠ i → x (pairAxis j.1 j.2) = 0 := by
  rw [forwardPlanes,coordinateSpan,Basis.mem_span_image]
  simp only [Set.subset_def,Finset.mem_coe,Finsupp.mem_support_iff,Pi.basisFun_repr,mem_pairAxes]
  constructor
  · intro h j hj
    apply not_not.mp
    intro hn
    apply hj
    have he := h _ hn
    change (finProdFinEquiv.symm (finProdFinEquiv (j.1,j.2))).1 = i at he
    rwa [Equiv.symm_apply_apply] at he
  · intro h a ha
    obtain ⟨⟨j,t⟩,rfl⟩ := finProdFinEquiv.surjective a
    simp only [Equiv.symm_apply_apply]
    by_contra hn
    exact ha (h (j,t) hn)

private theorem forwardCommon_eq (i : Fin s) :
    outside (forwardPlanes K i) (0 : Ax s → K) = (forwardPlanes K i).prod ⊤ := by
  rw [outside,LinearMap.prod_eq_sup_map,Submodule.map_inr]
  congr 1
  ext x
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨by simp,Submodule.mem_top⟩
  · rintro ⟨hx,_⟩
    exact ⟨x.2,Prod.ext (by simpa using hx.symm) (by simp)⟩

private theorem markedGraph_column (i : Fin s) (x : Triple K) :
    graphMap (repeatArray multiPairArray) (i,0) x =
      (fun j : Fin s × Fin 2 => if j.1 = i then x j.2.castSucc else 0,x) := by
  apply Prod.ext
  swap
  · rfl
  funext j
  change (∑ t, repeatArray multiPairArray j (i,0) t * x t) = _
  by_cases h : j.1 = i
  · rcases j with ⟨j,bit⟩
    change j = i at h
    subst j
    fin_cases bit <;> simp [repeatArray, multiPairArray,Fin.sum_univ_three]
  · simp [repeatArray,h]

/-- The same map sends each common-line plane to its designated marked
column zero in a different two-slot pair. -/
theorem forwardCommon_map_markedGraph (i : Fin s) :
    (outside (forwardPlanes K i) 0).map markedGraphMap =
      (graphMap (K := K) (repeatArray multiPairArray) (i,0)).range := by
  rw [forwardCommon_eq]
  ext y
  constructor
  · rintro ⟨⟨z,t⟩,hz,rfl⟩
    have h := forwardPlanes_mem.mp hz.1
    have hsum (b : Fin 2) : (∑ j : Fin s, z (pairAxis j b)) = z (pairAxis i b) := by
      rw [Finset.sum_eq_single i]
      · intro j _ hj
        exact h (j,b) hj
      · exact fun hn => (hn (Finset.mem_univ i)).elim
    refine ⟨![z (pairAxis i 0),z (pairAxis i 1),t],?_⟩
    rw [markedGraph_column,markedGraphMap_apply,hsum 0,hsum 1]
    apply Prod.ext
    swap
    · rfl
    funext j
    change (if j.1 = i then ![z (pairAxis i 0),z (pairAxis i 1),t] j.2.castSucc else 0) =
      z (pairAxis j.1 j.2)
    by_cases hj : j.1 = i
    · rw [ite_eq_left hj,hj]
      obtain ⟨_,b⟩ := j
      fin_cases b <;> rfl
    · rw [ite_eq_right hj]
      exact (h j hj).symm
  · rintro ⟨x,rfl⟩
    let z : Ax s → K := fun a =>
      if (finProdFinEquiv.symm a).1 = i then x (finProdFinEquiv.symm a).2.castSucc else 0
    have hz (j : Fin s) (t : Fin 2) :
        z (pairAxis j t) = if j = i then x t.castSucc else 0 := by
      change (if (finProdFinEquiv.symm (finProdFinEquiv (j,t))).1 = i then
        x (finProdFinEquiv.symm (finProdFinEquiv (j,t))).2.castSucc else 0) = _
      rw [Equiv.symm_apply_apply]
    have hsum (b : Fin 2) : (∑ j : Fin s, z (pairAxis j b)) = x b.castSucc := by
      simp_rw [hz]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        exact ite_eq_right hj
      · exact fun hn => (hn (Finset.mem_univ i)).elim
    refine ⟨(z,x 2),⟨forwardPlanes_mem.mpr (fun j hj => (hz _ _).trans (ite_eq_right hj)),
      Submodule.mem_top⟩,?_⟩
    rw [markedGraphMap_apply,markedGraph_column,hsum 0,hsum 1]
    apply Prod.ext (funext fun j => hz _ _) _
    funext t
    fin_cases t <;> rfl

theorem markedGraph_square :
    (⨆ i : Fin s, powerPiece (outside (forwardPlanes K i) 0) 2).map
      (exteriorPower.map 2 markedGraphMap) =
      ⨆ i : Fin s, powerPiece ((graphMap (K := K) (repeatArray multiPairArray) (i,0)).range) 2 := by
  rw [Submodule.map_iSup]
  exact iSup_congr fun i => (ExteriorSquare.powerPiece_map_linear _ _ _).trans
    (congrArg (fun U => powerPiece U 2) (forwardCommon_map_markedGraph i))

end
end BDD.GeneralDegree.Multiway
