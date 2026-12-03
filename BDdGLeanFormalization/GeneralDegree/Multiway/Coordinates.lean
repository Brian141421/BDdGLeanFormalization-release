module

public import BDdGLeanFormalization.ExteriorIncidence
public import BDdGLeanFormalization.ExteriorDuality
public import BDdGLeanFormalization.GeneralDegree.UnitTransfer
import Mathlib.Tactic

/-! Ordered coordinate two-planes and exact exterior support counting. -/

open Module exteriorPower Set Function

namespace BDD.GeneralDegree.Multiway

@[expose] public section

abbrev Ax (s : ℕ) := Fin (s*2)

def pairAxis {s : ℕ} (i : Fin s) : Fin 2 ↪ Ax s :=
  ⟨fun j => finProdFinEquiv (i,j), fun _ _ h => (Prod.mk.inj (finProdFinEquiv.injective h)).2⟩

def pairAxes {s : ℕ} (i : Fin s) : Finset (Ax s) :=
  Finset.univ.map (pairAxis i)

@[simp] theorem card_pairAxes {s : ℕ} (i : Fin s) : (pairAxes i).card = 2 := by
  simp [pairAxes]

theorem mem_pairAxes {s : ℕ} (i : Fin s) (x : Ax s) :
    x ∈ pairAxes i ↔ (finProdFinEquiv.symm x).1 = i := by
  rw [pairAxes,Finset.mem_map]
  constructor
  · rintro ⟨j,_,rfl⟩
    exact congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i,j))
  · intro h
    refine ⟨(finProdFinEquiv.symm x).2,Finset.mem_univ _,?_⟩
    change finProdFinEquiv (i,(finProdFinEquiv.symm x).2) = x
    rw [← h]
    exact finProdFinEquiv.apply_symm_apply x

theorem pairAxes_disjoint {s : ℕ} : Pairwise (Disjoint on (pairAxes (s := s))) := by
  intro i j h
  apply Finset.disjoint_left.mpr
  intro x hi hj
  exact h ((mem_pairAxes i x).mp hi |>.symm.trans ((mem_pairAxes j x).mp hj))

variable (K : Type*) [Field K]

noncomputable def forwardPlanes {s : ℕ} (i : Fin s) : Submodule K (Ax s → K) :=
  coordinateSpan (Pi.basisFun K (Ax s)) (pairAxes i : Set (Ax s))

noncomputable def reversePlanes {s : ℕ} (i : Fin s) : Submodule K (Ax s → K) :=
  coordinateSpan (Pi.basisFun K (Ax s)) ((pairAxes i : Set (Ax s))ᶜ)

theorem forward_dim {s : ℕ} (i : Fin s) : finrank K (forwardPlanes K i) = 2 := by
  rw [forwardPlanes,finrank_coordinateSpan_finset,card_pairAxes]

/-- The reverse ordered tuple is the annihilator of the forward tuple
under the equivariance of the two coordinate bases. -/
noncomputable def dualCoordinates (s : ℕ) : Dual K (Ax s → K) ≃ₗ[K] (Ax s → K) :=
  (Pi.basisFun K (Ax s)).dualBasis.equiv (Pi.basisFun K (Ax s)) (Equiv.refl _)

/-- The dual coordinate equivalence maps the annihilator of every
coordinate span to the span of the complementary axes. -/
theorem coordinateAnnihilator_map {s : ℕ} (J : Set (Ax s)) :
    (coordinateSpan (Pi.basisFun K (Ax s)) J).dualAnnihilator.map
      (dualCoordinates K s).toLinearMap =
      coordinateSpan (Pi.basisFun K (Ax s)) Jᶜ := by
  rw [coordinateSpan_dualAnnihilator]
  unfold coordinateSpan
  rw [Submodule.map_span, Set.image_image]
  congr 1
  have he (j : Ax s) : dualCoordinates K s ((Pi.basisFun K (Ax s)).dualBasis j) =
      Pi.basisFun K (Ax s) j :=
    (Pi.basisFun K (Ax s)).dualBasis.equiv_apply _ _ _
  ext x
  simp only [Set.mem_image]
  exact exists_congr fun j => and_congr_right fun _ =>
    Iff.of_eq (congrArg (· = x) (show (dualCoordinates K s).toLinearMap
      ((Pi.basisFun K (Ax s)).dualBasis j) = _ from he j))

theorem reverse_eq_annihilator {s : ℕ} (i : Fin s) :
    (forwardPlanes K i).dualAnnihilator.map (dualCoordinates K s).toLinearMap =
      reversePlanes K i :=
  coordinateAnnihilator_map K _

theorem reverse_dim {s : ℕ} (i : Fin s) : finrank K (reversePlanes K i) = s*2-2 := by
  rw [← reverse_eq_annihilator K i, LinearEquiv.finrank_map_eq]
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq (forwardPlanes K i)
  rw [forward_dim,Module.finrank_pi,Fintype.card_fin] at h
  omega

section Support

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {V : Type*}
  [AddCommGroup V] [Module K V]

omit [Fintype ι] in
private theorem supportCount_finset (S P : Finset ι) :
    supportCount S (P : Set ι) = (S ∩ P).card := by
  classical
  unfold supportCount
  congr 1
  ext x
  simp

omit [Fintype ι] in
/-- The actual wedge piece in a coordinate basis, indexed by the overlap of
each exterior support with the plane's coordinate axes. -/
theorem wedge_coordinate (b : Basis ι K V) (P : Finset ι) (k : ℕ) :
    wedgePiece (coordinateSpan b (P : Set ι)) k =
      coordinateSpan (b.exteriorPower (k+1)) {S | k ≤ (S.val ∩ P).card} := by
  change gradedPart (k+1) (supportFiltration (coordinateSpan b (P : Set ι)) k 1) = _
  rw [graded_supportFiltration_coordinateSpan]
  simp_rw [supportCount_finset]

private theorem finrank_coordinate_disjoint {J A W : Type*}
    [Fintype J] [Fintype A] [DecidableEq A] [AddCommGroup W] [Module K W]
    (b : Basis A K W) (P : J → Finset A) (hp : Pairwise (Disjoint on P)) :
    finrank K ↥(⨆ j, coordinateSpan b (P j : Set A)) =
      ∑ j, finrank K (coordinateSpan b (P j : Set A)) := by
  classical
  rw [coordinateSpan_iSup]
  have he : (⋃ j, (P j : Set A)) = ((Finset.univ.biUnion P : Finset A) : Set A) := by
    ext x
    simp
  rw [he, finrank_coordinateSpan_finset, Finset.card_biUnion]
  · simp_rw [finrank_coordinateSpan_finset]
  · exact fun _ _ _ _ h => hp h

/-- Disjoint coordinate support gives exact addition of the ranks of a
family of exterior subspaces. -/
theorem finrank_coordinate_family {J A W : Type*} [Fintype J] [Fintype A]
    [AddCommGroup W] [Module K W]
    (b : Basis A K W) (P : J → Set A) (hp : Pairwise (Disjoint on P)) :
    finrank K ↥(⨆ j, coordinateSpan b (P j)) = ∑ j, finrank K (coordinateSpan b (P j)) := by
  classical
  let F (j : J) := (P j).toFinset
  have he (j) : (F j : Set A) = P j := Set.coe_toFinset _
  have hF : Pairwise (Disjoint on F) := by
    intro i j hij
    apply Finset.disjoint_coe.mp
    rw [he,he]
    exact hp hij
  have h := finrank_coordinate_disjoint K b F hF
  have eq (j : J) : coordinateSpan b (F j : Set A) = coordinateSpan b (P j) :=
    congrArg (coordinateSpan b) (he j)
  rw [iSup_congr eq, Finset.sum_congr rfl (fun j _ =>
    congrArg (fun S : Submodule K W => finrank K S) (eq j))] at h
  exact h

end Support

end
end BDD.GeneralDegree.Multiway
