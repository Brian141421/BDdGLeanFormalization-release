module

public import BDdGLeanFormalization.GeneralDegree.Multiway.Coordinates
public import BDdGLeanFormalization.GeneralDegree.UnitOrbitTransport
public import BDdGLeanFormalization.ExteriorSquareInterpolation
import Mathlib.Tactic

/-! The unbounded seed ranks, over any field. -/

open Module exteriorPower Set Function

namespace BDD.GeneralDegree.Multiway

open UnitTransfer

@[expose] public section

variable (K : Type*) [Field K]

/-- The tangent supports of the forward seed cover every exterior square. -/
theorem forward_tangent_top (s : ℕ) :
    (⨆ i : Fin s, wedgePiece (forwardPlanes K i) 1) = ⊤ := by
  simp_rw [forwardPlanes,wedge_coordinate,coordinateSpan_iSup]
  have he : (⋃ i : Fin s, {S : powersetCard (Ax s) 2 | 1 ≤ (S.val ∩ pairAxes i).card}) =
      Set.univ := by
    apply Set.eq_univ_of_forall
    intro S
    have hcard := Set.powersetCard.card_eq S
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0 < S.val.card)
    let i := (finProdFinEquiv.symm x).1
    exact Set.mem_iUnion.mpr ⟨i,Finset.card_pos.mpr
      ⟨x,Finset.mem_inter.mpr ⟨hx,(mem_pairAxes _ _).mpr rfl⟩⟩⟩
  rw [he,coordinateSpan,Set.image_univ,Basis.span_eq]

/-- Positive exterior powers of the distinct coordinate pairs have
pairwise disjoint supports. -/
theorem forward_power_rank (s q : ℕ) (hq : 0 < q) :
    finrank K ↥(⨆ i : Fin s, powerPiece (forwardPlanes K i) q) = s*((2 : ℕ).choose q) := by
  let P (i : Fin s) : Set (powersetCard (Ax s) q) :=
    {S | (S.val : Set (Ax s)) ⊆ (pairAxes i : Set (Ax s))}
  have hp : Pairwise (Disjoint on P) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro S hi hj
    have hc := Set.powersetCard.card_eq S
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0 < S.val.card)
    exact Finset.disjoint_left.mp (pairAxes_disjoint hij) (hi hx) (hj hx)
  have he (i : Fin s) : powerPiece (forwardPlanes K i) q =
      coordinateSpan ((Pi.basisFun K (Ax s)).exteriorPower q) (P i) :=
    powerPiece_coordinateSpan _ _ _
  rw [iSup_congr he,finrank_coordinate_family _ _ _ hp]
  have hr (i : Fin s) : finrank K (coordinateSpan ((Pi.basisFun K (Ax s)).exteriorPower q) (P i)) =
      (2 : ℕ).choose q := by rw [← he,finrank_powerPiece,forward_dim]
  rw [Finset.sum_congr rfl (fun i _ => hr i)]
  simp

/-- A cubic cone support contains an entire pair. Since two full pairs
would require four axes, the forward cone supports are disjoint. -/
theorem forward_cone_rank (s : ℕ) :
    finrank K ↥(⨆ i : Fin s, wedgePiece (forwardPlanes K i) 2) = s*(s*2-2) := by
  let P (i : Fin s) : Set (powersetCard (Ax s) 3) := {S | 2 ≤ (S.val ∩ pairAxes i).card}
  have hp : Pairwise (Disjoint on P) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro S hi hj
    have incl {z : Fin s} (hz : S ∈ P z) : pairAxes z ⊆ S.val := by
      have he := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right (s₁ := S.val) (s₂ := pairAxes z))
        ((card_pairAxes z).symm ▸ (show 2 ≤ (S.val ∩ pairAxes z).card from hz))
      exact Finset.inter_eq_right.mp he
    have hcard := Finset.card_le_card (Finset.union_subset (incl hi) (incl hj))
    rw [Finset.card_union_of_disjoint (pairAxes_disjoint hij),card_pairAxes,card_pairAxes,
      Set.powersetCard.card_eq] at hcard
    omega
  have he (i : Fin s) : wedgePiece (forwardPlanes K i) 2 =
      coordinateSpan ((Pi.basisFun K (Ax s)).exteriorPower 3) (P i) :=
    wedge_coordinate K _ _ _
  rw [iSup_congr he,finrank_coordinate_family _ _ _ hp]
  have hr (i : Fin s) : finrank K (coordinateSpan ((Pi.basisFun K (Ax s)).exteriorPower 3) (P i)) =
      s*2-2 := by rw [← he,finrank_cone _ (forward_dim K _),Module.finrank_pi,Fintype.card_fin]
  rw [Finset.sum_congr rfl (fun i _ => hr i)]
  simp

def loss (s : ℕ) : ℕ := 2*s*(s-1)

/-- The four support repetitions for each unordered pair give the closed
subtraction-free tangent budget. -/
theorem seed_budget (s : ℕ) : (s*2).choose 2+loss s = s*(2*(s*2-2)+1) := by
  cases s with
  | zero => rfl
  | succ n =>
    rw [Nat.choose_two_right, loss, show (n+1)*2-1 = 2*n+1 by omega,
      show (n+1)*2-2 = 2*n by omega]
    have h : (n+1)*2*(2*n+1)/2 = (n+1)*(2*n+1) := by
      rw [show (n+1)*2*(2*n+1) = ((n+1)*(2*n+1))*2 by ring, Nat.mul_div_cancel _ (by decide)]
    rw [h, Nat.add_sub_cancel]
    ring

theorem forward_tangent_rank (s : ℕ) :
    finrank K ↥(⨆ i : Fin s, wedgePiece (forwardPlanes K i) 1) + loss s =
      s*(2*(s*2-2)+1) := by
  rw [forward_tangent_top,finrank_top,exteriorPower.finrank_eq,Module.finrank_pi,Fintype.card_fin]
  exact seed_budget s

/-- An ordered tuple with its four exterior ranks. This structure makes no
assumption about where its tangent relations are supported. -/
structure RankedTuple (K H : Type*) [Field K] [AddCommGroup H] [Module K H]
    (s k c : ℕ) where
  planes : Fin s → Submodule K H
  plane_dim : ∀ i, finrank K (planes i) = k+1
  ambient : finrank K H = k+1+c
  tangent : finrank K ↥(⨆ i, wedgePiece (planes i) k) + loss s = s*((k+1)*c+1)
  cofactor : finrank K ↥(⨆ i, powerPiece (planes i) k) = s*(k+1)
  radial : finrank K ↥(⨆ i, powerPiece (planes i) (k+1)) = s
  cone : finrank K ↥(⨆ i, wedgePiece (planes i) (k+1)) = s*c

noncomputable def forwardTuple {s : ℕ} (hs : 1 ≤ s) :
    RankedTuple K (Ax s → K) s 1 (s*2-2) where
  planes := forwardPlanes K
  plane_dim := forward_dim K
  ambient := by rw [Module.finrank_pi,Fintype.card_fin]; omega
  tangent := forward_tangent_rank K s
  cofactor := by simpa using forward_power_rank K s 1 (by decide)
  radial := by simpa using forward_power_rank K s 2 (by decide)
  cone := forward_cone_rank K s


namespace RankedTuple

universe u
variable {F H V : Type u} [Field F] [AddCommGroup H] [Module F H] [FiniteDimensional F H]
  [AddCommGroup V] [Module F V]

/-- All four ranked pieces of the ordered annihilator tuple follow from
complement duality. -/
noncomputable def dual {s k c : ℕ} (S : RankedTuple F H s k (c+1)) :
    RankedTuple F (Dual F H) s c (k+1) where
  planes i := (S.planes i).dualAnnihilator
  plane_dim i := by
    have h := Subspace.finrank_add_finrank_dualAnnihilator_eq (S.planes i)
    rw [S.ambient,S.plane_dim] at h
    omega
  ambient := by rw [Subspace.dual_finrank_eq, S.ambient, Nat.add_comm]
  tangent := by
    let D := complementDuality
      (LinearEquiv.ofFinrankEq _ _ (by rw [exteriorPower.finrank_eq,Nat.choose_self,Module.finrank_self]))
      S.ambient.symm
    have hm : (⨆ i, wedgePiece (S.planes i) k).map D.toLinearMap =
        ⨆ i, wedgePiece (S.planes i).dualAnnihilator c := by
      rw [Submodule.map_iSup]
      exact iSup_congr fun i => map_tangent_complementDuality _ _ _ (S.plane_dim i)
    rw [← hm, D.finrank_map_eq, Nat.mul_comm (c+1)]
    exact S.tangent
  cofactor := by
    have hd : (k+1+1)+c = finrank F H := by rw [S.ambient]; omega
    let D := complementDuality
      (LinearEquiv.ofFinrankEq _ _ (by rw [exteriorPower.finrank_eq,Nat.choose_self,Module.finrank_self])) hd
    have hm : (⨆ i, wedgePiece (S.planes i) (k+1)).map D.toLinearMap =
        ⨆ i, powerPiece (S.planes i).dualAnnihilator c := by
      rw [Submodule.map_iSup]
      exact iSup_congr fun i => map_cone_complementDuality _ _ _ (S.plane_dim i)
    rw [← hm,D.finrank_map_eq]
    exact S.cone
  radial := by
    let D := complementDuality
      (LinearEquiv.ofFinrankEq _ _ (by rw [exteriorPower.finrank_eq,Nat.choose_self,Module.finrank_self]))
      S.ambient.symm
    have hm : (⨆ i, powerPiece (S.planes i) (k+1)).map D.toLinearMap =
        ⨆ i, powerPiece (S.planes i).dualAnnihilator (c+1) := by
      rw [Submodule.map_iSup]
      exact iSup_congr fun i => map_radial_complementDuality _ _ _ (S.plane_dim i)
    rw [← hm,D.finrank_map_eq]
    exact S.radial
  cone := by
    have hd : k+(c+2) = finrank F H := by rw [S.ambient]; omega
    let D := complementDuality
      (LinearEquiv.ofFinrankEq _ _ (by rw [exteriorPower.finrank_eq,Nat.choose_self,Module.finrank_self])) hd
    have hm : (⨆ i, powerPiece (S.planes i) k).map D.toLinearMap =
        ⨆ i, wedgePiece (S.planes i).dualAnnihilator (c+1) := by
      rw [Submodule.map_iSup]
      exact iSup_congr fun i => map_cofactor_complementDuality _ _ _ (S.plane_dim i)
    rw [← hm,D.finrank_map_eq]
    exact S.cofactor

/-- Transport the actual ordered planes and ranks by an ambient isomorphism. -/
noncomputable def map {s k c : ℕ} (S : RankedTuple F H s k c) (e : H ≃ₗ[F] V) :
    RankedTuple F V s k c where
  planes i := (S.planes i).map e.toLinearMap
  plane_dim i := (e.finrank_map_eq _).trans (S.plane_dim i)
  ambient := e.finrank_eq.symm.trans S.ambient
  tangent := by
    have hm : (⨆ i, wedgePiece ((S.planes i).map e.toLinearMap) k) =
        (⨆ i, wedgePiece (S.planes i) k).map (extEquiv (k+1) e).toLinearMap := by
      rw [Submodule.map_iSup]
      exact iSup_congr fun i => (RankCertificate.map_wedgePiece_equiv e _ _).symm
    rw [hm,(extEquiv (k+1) e).finrank_map_eq]
    exact S.tangent
  cofactor := by
    have hm : (⨆ i, powerPiece ((S.planes i).map e.toLinearMap) k) =
        (⨆ i, powerPiece (S.planes i) k).map (extEquiv k e).toLinearMap := by
      rw [Submodule.map_iSup]
      exact iSup_congr fun i => (ExteriorSquare.powerPiece_map_linear _ _ _).symm
    rw [hm,(extEquiv k e).finrank_map_eq]
    exact S.cofactor
  radial := by
    have hm : (⨆ i, powerPiece ((S.planes i).map e.toLinearMap) (k+1)) =
        (⨆ i, powerPiece (S.planes i) (k+1)).map (extEquiv (k+1) e).toLinearMap := by
      rw [Submodule.map_iSup]
      exact iSup_congr fun i => (ExteriorSquare.powerPiece_map_linear _ _ _).symm
    rw [hm,(extEquiv (k+1) e).finrank_map_eq]
    exact S.radial
  cone := by
    have hm : (⨆ i, wedgePiece ((S.planes i).map e.toLinearMap) (k+1)) =
        (⨆ i, wedgePiece (S.planes i) (k+1)).map (extEquiv (k+2) e).toLinearMap := by
      rw [Submodule.map_iSup]
      exact iSup_congr fun i => (RankCertificate.map_wedgePiece_equiv e _ _).symm
    rw [hm,(extEquiv (k+2) e).finrank_map_eq]
    exact S.cone

end RankedTuple

/-- The certified reverse seed is the coordinate complement of the forward seed. -/
noncomputable def reverseTuple {s : ℕ} (hs : 2 ≤ s) :
    RankedTuple K (Ax s → K) s (s*2-3) 2 := by
  have he : s*2-2 = (s*2-3)+1 := by omega
  let F : RankedTuple K (Ax s → K) s 1 ((s*2-3)+1) := he ▸ forwardTuple K (by omega)
  exact F.dual.map (dualCoordinates K s)

theorem reverseTuple_planes {s : ℕ} (hs : 2 ≤ s) (i : Fin s) :
    (reverseTuple K hs).planes i = reversePlanes K i := by
  have hm {c c' : ℕ} (h : c = c') (T : RankedTuple K (Ax s → K) s 1 c) :
      (h ▸ T : RankedTuple K (Ax s → K) s 1 c').planes i = T.planes i := by
    cases h
    rfl
  unfold reverseTuple RankedTuple.map RankedTuple.dual
  dsimp only
  rw [hm]
  exact reverse_eq_annihilator K i

end
end BDD.GeneralDegree.Multiway
