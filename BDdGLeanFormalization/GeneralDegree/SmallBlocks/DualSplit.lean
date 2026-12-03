module

public import BDdGLeanFormalization.GeneralDegree.SmallBlocks.Transfer
public import BDdGLeanFormalization.GeneralDegree.UnitExtendedDual
import Mathlib.Tactic

/-! # The actual dual tangent and cone products for the FIVE/TWO shapes -/

open Module exteriorPower exteriorPower.Hyperplane
namespace BDD.GeneralDegree.SmallBlocks.Configuration

@[expose] public section

universe w
variable {K H : Type w} [Field K] [AddCommGroup H] [Module K H] [FiniteDimensional K H]
variable {s c l : ℕ} (S : Configuration K H s c l)

noncomputable def dualCone : Submodule K (⋀[K]^(c+1) (Dual K H)) :=
  ⨆ i, wedgePiece (S.planes i).dualAnnihilator c

noncomputable def dualTangent (p : ℕ) : Submodule K (⋀[K]^(p+1) (Dual K H)) :=
  ⨆ i, wedgePiece (S.planes i).dualAnnihilator p

theorem dual_plane_dim (i : Fin (s+1)) : finrank K (S.planes i).dualAnnihilator = c := by
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq (S.planes i)
  rw [S.ambient,S.plane_dim] at h
  omega

theorem dualCone_rank : finrank K S.dualCone = 3*(s+1) := by
  have hd : 2+(c+1) = finrank K H := by rw [S.ambient]; omega
  have htop : finrank K (⋀[K]^(finrank K H) H) = 1 := by
    rw [exteriorPower.finrank_eq,Nat.choose_self]
  let vol := (nonempty_linearEquiv_of_finrank_eq_one (R := K) htop).some.symm
  let e := complementDuality vol hd
  have he : (⨆ i, powerPiece (S.planes i) 2).map e.toLinearMap = S.dualCone := by
    rw [dualCone,Submodule.map_iSup]
    exact iSup_congr fun i => map_cofactor_complementDuality vol hd _ (S.plane_dim i)
  rw [← he,LinearEquiv.finrank_map_eq]
  exact S.cofactor

theorem dualTangent_rank (p : ℕ) (hp : c = p+1) :
    finrank K (S.dualTangent p)+l = (s+1)*(3*c+1) := by
  have hd : (2+1)+(p+1) = finrank K H := by rw [S.ambient,hp]
  have htop : finrank K (⋀[K]^(finrank K H) H) = 1 := by
    rw [exteriorPower.finrank_eq,Nat.choose_self]
  let vol := (nonempty_linearEquiv_of_finrank_eq_one (R := K) htop).some.symm
  let e := complementDuality vol hd
  have he : (⨆ i, wedgePiece (S.planes i) 2).map e.toLinearMap = S.dualTangent p := by
    rw [dualTangent,Submodule.map_iSup]
    exact iSup_congr fun i => map_tangent_complementDuality vol hd _ (S.plane_dim i)
  rw [← he,LinearEquiv.finrank_map_eq]
  exact S.tangent

/-- The dual tangent of an appended complement is the joined product of the
dual cone and tangent of the smaller annihilator tuple, under one pairing. -/
theorem dualTangent_append_eq (p : ℕ) (S : Configuration K H s (p+1) l) :
    (((S.dualCone).prod (S.dualTangent p)).map (join (p+1))).map
      (exteriorPower.map (p+1+1) (UnitTransfer.dualExtend (LinearEquiv.refl K (Dual K H))).toLinearMap) =
    S.addComplement.dualTangent (p+1) := by
  rw [dualCone,dualTangent,dualTangent,← iSup_prod_eq,Submodule.map_iSup,Submodule.map_iSup]
  apply iSup_congr
  intro i
  rw [← ordinary_outside_template]
  change (wedgePiece (outside (S.planes i).dualAnnihilator 0) (p+1)).map
    (exteriorPower.map (p+1+1) (UnitTransfer.dualExtend (LinearEquiv.refl K (Dual K H))).toLinearMap) =
    wedgePiece (S.addComplement.planes i).dualAnnihilator (p+1)
  rw [RankCertificate.map_wedgePiece_equiv]
  exact congrArg (fun U : Submodule K (Dual K (H×K)) => wedgePiece U (p+1))
    (UnitTransfer.dualExtend_complement (LinearEquiv.refl K (Dual K H)) (S.planes i)
      (S.planes i).dualAnnihilator (Submodule.map_id _))

end
end BDD.GeneralDegree.SmallBlocks.Configuration
