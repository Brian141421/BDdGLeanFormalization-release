module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.BlockDiagonal
public import BDdGLeanFormalization.GeneralDegree.FixedRectangular.FourGraph
public import BDdGLeanFormalization.GeneralDegree.SmallBlocks.GraphMaps
import Mathlib.Tactic

/-! Actual marked tuples in components of a heterogeneous graph layer. -/

open Module exteriorPower exteriorPower.Hyperplane ExteriorSquare

namespace BDD.GeneralDegree.CubicAlternative

open ThreePlane Multiway SmallBlocks FixedRectangular

@[expose] public section

variable {K : Type*} [Field K]

/-- One component of a graph layer. The marked planes share a single map
from their common seed. Unmarked columns remain available as ordinary planes. -/
structure GraphBlock (K E I M : Type*) [Field K] [AddCommGroup E] [Module K E]
    [Fintype I] where
  array : I → I → Triple K
  kernel : ∀ x, contractionSum array x = 0 → x = 0
  column : M ↪ I
  planes : M → Submodule K E
  realizes : E →ₗ[K] Space K I
  maps_plane : ∀ i, (planes i).map realizes = (graphMap array (column i)).range

noncomputable def fourGraph (K : Type*) [Field K] :
    GraphBlock K ((Fin 4 → K) × K) (Fin 2) (Fin 2) where
  array := blockTwo
  kernel := blockTwo_kernel
  column := Function.Embedding.refl _
  planes := Four.squarePlanes K
  realizes := Four.graphLinear K
  maps_plane := Four.squarePlanes_map_graphLinear K

noncomputable def fiveGraph (K : Type*) [Field K] :
    GraphBlock K (Fin 7 → K) (Fin 3) (Fin 3) where
  array := blockThree
  kernel := blockThree_kernel
  column := Function.Embedding.refl _
  planes := fivePlane K
  realizes := fiveGraphMap K
  maps_plane := five_graph_planes K

noncomputable def twoGraph (K : Type*) [Field K] :
    GraphBlock K (Fin 9 → K) (Fin 2 ⊕ Fin 2) (Fin 4) where
  array := blockFour K
  kernel := blockFour_kernel
  column := twoIndex.toEmbedding
  planes := twoPlane K
  realizes := twoGraphMap K
  maps_plane := two_graph_planes K

noncomputable def multiGraph (K : Type*) [Field K] (s : ℕ) :
    GraphBlock K ((Ax s → K) × K) (Fin s × Fin 2) (Fin s) where
  array := repeatArray multiPairArray
  kernel := repeatArray_kernel multiPair_kernel
  column := ⟨fun i => (i,0), fun _ _ h => congrArg Prod.fst h⟩
  planes := fun i => outside (forwardPlanes K i) 0
  realizes := markedGraphMap
  maps_plane := forwardCommon_map_markedGraph

variable {G : Type*} [DecidableEq G] {I : G → Type*} [∀ g, Fintype (I g)]

/-- Column range in a heterogeneous layer, under the single embedding
of the whole old component. -/
theorem diagonalArray_graph {E M : Type*} [AddCommGroup E] [Module K E]
    (U : ∀ g, I g → I g → Triple K) (g : G) (A : GraphBlock K E (I g) M)
    (hA : A.array = U g) (i : M) :
    (A.planes i).map ((graphEmbed K (Function.Embedding.sigmaMk g)).comp A.realizes) =
      (graphMap (diagonalArray U) ⟨g,A.column i⟩).range := by
  rw [Submodule.map_comp,A.maps_plane,← LinearMap.range_comp,hA]
  congr 1
  apply graphEmbed_comp
  · intro j
    exact diagonalArray_same U g j (A.column i)
  · rintro ⟨a,j⟩ hj
    have ha : g ≠ a := by
      intro h
      subst a
      exact hj ⟨j,rfl⟩
    exact diagonalArray_other U ha j (A.column i)

end
end BDD.GeneralDegree.CubicAlternative
