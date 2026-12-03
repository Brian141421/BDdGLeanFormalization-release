module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.GraphBlocks
import Mathlib.Tactic

/-! A heterogeneous marked graph layer with a specified ordinary remainder. -/

open Module exteriorPower

namespace BDD.GeneralDegree.CubicAlternative

open ThreePlane Multiway SmallBlocks

@[expose] public section

/-- The available marked square types. Distinct copies are external
indices, and their labels need not be distinct. -/
inductive SquareKind where
  | four | five | two | multi (s : ℕ)
  deriving DecidableEq

abbrev SquareKind.axis : SquareKind → Type
  | .four => Fin 2
  | .five => Fin 3
  | .two => Fin 2 ⊕ Fin 2
  | .multi s => Fin s × Fin 2

def SquareKind.cost : SquareKind → ℕ
  | .four => 2
  | .five => 3
  | .two => 4
  | .multi s => 2*s

def SquareKind.count : SquareKind → ℕ
  | .four => 2
  | .five => 3
  | .two => 4
  | .multi s => s

instance (g : SquareKind) : Fintype g.axis := by cases g <;> exact inferInstance
instance (g : SquareKind) : DecidableEq g.axis := by cases g <;> exact inferInstance

theorem SquareKind.card_axis (g : SquareKind) : Fintype.card g.axis = g.cost := by
  cases g
  all_goals simp [SquareKind.axis,SquareKind.cost,Nat.mul_comm]

abbrev SquareKind.seed (K : Type*) : SquareKind → Type _
  | .four => (Fin 4 → K) × K
  | .five => Fin 7 → K
  | .two => Fin 9 → K
  | .multi s => (Ax s → K) × K

instance (K : Type*) [Field K] (g : SquareKind) : AddCommGroup (g.seed K) := by
  cases g <;> exact inferInstance
instance (K : Type*) [Field K] (g : SquareKind) : Module K (g.seed K) := by
  cases g <;> exact inferInstance

noncomputable def SquareKind.graph (K : Type*) [Field K] (g : SquareKind) :
    GraphBlock K (g.seed K) g.axis (Fin g.count) :=
  match g with
  | .four => fourGraph K
  | .five => fiveGraph K
  | .two => twoGraph K
  | .multi s => multiGraph K s

variable {K G : Type*} [Field K] [Fintype G] [DecidableEq G]

abbrev PackedIndex (kind : G → SquareKind) (z : ℕ) :=
  (Σ g, (kind g).axis) ⊕ Fin z

noncomputable def packedArray (kind : G → SquareKind) {z : ℕ} (U : Fin z → Fin z → Triple K) :
    PackedIndex kind z → PackedIndex kind z → Triple K :=
  sumArray (diagonalArray (fun g => ((kind g).graph K).array)) U

theorem packedArray_kernel (kind : G → SquareKind) {z : ℕ} (U : Fin z → Fin z → Triple K)
    (hu : ∀ x, contractionSum U x = 0 → x = 0)
    (x : PackedIndex kind z → Triple K) (hx : contractionSum (packedArray kind U) x = 0) :
    x = 0 :=
  sumArray_kernel (diagonalArray_kernel _ (fun g => ((kind g).graph K).kernel)) hu x hx

omit [DecidableEq G] in
theorem packedIndex_card (kind : G → SquareKind) (z : ℕ) :
    Fintype.card (PackedIndex kind z) = (∑ g, (kind g).cost)+z := by
  rw [Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin]
  simp_rw [SquareKind.card_axis]

def component (kind : G → SquareKind) (z : ℕ) (g : G) :
    (kind g).axis ↪ PackedIndex kind z :=
  ⟨fun i => .inl ⟨g,i⟩, fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).2⟩

noncomputable def packedRealization (kind : G → SquareKind) (z : ℕ) (g : G) :
    (kind g).seed K →ₗ[K] Space K (PackedIndex kind z) :=
  (graphEmbed K (component kind z g)).comp ((kind g).graph K).realizes

omit [Fintype G] in
/-- One endomorphism of a whole seed realizes every designated column of
its block inside the heterogeneous layer. -/
theorem packedRealization_planes (kind : G → SquareKind) {z : ℕ}
    (U : Fin z → Fin z → Triple K) (g : G) (i : Fin (kind g).count) :
    (((kind g).graph K).planes i).map (packedRealization kind z g) =
      (graphMap (packedArray kind U) (component kind z g (((kind g).graph K).column i))).range := by
  let A := (kind g).graph K
  rw [packedRealization,Submodule.map_comp,A.maps_plane,← LinearMap.range_comp]
  congr 1
  apply graphEmbed_comp
  · intro j
    exact diagonalArray_same (fun a => ((kind a).graph K).array) g j _
  · rintro (⟨a,j⟩|j) hj
    · have ha : g ≠ a := by
        intro h
        subst a
        exact hj ⟨j,rfl⟩
      exact diagonalArray_other (fun a => ((kind a).graph K).array) ha j _
    · rfl

end
end BDD.GeneralDegree.CubicAlternative
