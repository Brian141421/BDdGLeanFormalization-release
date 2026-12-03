module

public import BDdGLeanFormalization.GeneralDegree.Multiway.SeedRanks
import Mathlib.Tactic

/-! Common and complementary extension of the actual ordered tuples. -/

open Module exteriorPower exteriorPower.Hyperplane

namespace BDD.GeneralDegree.Multiway

open UnitTransfer

@[expose] public section

universe u
variable {K H : Type u} [Field K] [AddCommGroup H] [Module K H] [FiniteDimensional K H]

namespace RankedTuple

noncomputable def addCommon {s k c : ℕ} (S : RankedTuple K H s k c) :
    RankedTuple K (H×K) s (k+1) c where
  planes i := outside (S.planes i) 0
  plane_dim i := by rw [finrank_outside,S.plane_dim]
  ambient := by rw [Module.finrank_prod, Module.finrank_self,S.ambient]; omega
  tangent := by
    rw [finrank_wedgePiece_common_line,S.cone,add_assoc,S.tangent]
    ring
  cofactor := by rw [finrank_powerPiece_common_line,S.radial,S.cofactor]; ring
  radial := by
    rw [radial_common_line (k+1) S.planes (fun i => (S.plane_dim i).le),
      ← (Submodule.equivMapOfInjective _ (join_injective _) _).finrank_eq,
      PureCone.finrank_trace,PureCone.leftTrace,PureCone.rightTrace,
      Submodule.prod_comap_inl,Submodule.prod_map_snd,finrank_bot,zero_add,S.radial]
  cone := by
    rw [cone_common_line (k+1) S.planes (fun i => (S.plane_dim i).le),
      ← (Submodule.equivMapOfInjective _ (join_injective _) _).finrank_eq,
      PureCone.finrank_trace,PureCone.leftTrace,PureCone.rightTrace,
      Submodule.prod_comap_inl,Submodule.prod_map_snd,finrank_bot,zero_add,S.cone]

noncomputable def addComplement {s k c : ℕ} (S : RankedTuple K H s k c) :
    RankedTuple K (H×K) s k (c+1) where
  planes i := (S.planes i).map (LinearMap.inl K H K)
  plane_dim i := by
    rw [← (Submodule.equivMapOfInjective _ LinearMap.inl_injective _).finrank_eq,S.plane_dim]
  ambient := by rw [Module.finrank_prod,Module.finrank_self,S.ambient]; omega
  tangent := by
    rw [finrank_wedgePiece_complement,S.cofactor,add_right_comm,S.tangent]
    ring
  cofactor := by
    have he : (⨆ i, powerPiece ((S.planes i).map (LinearMap.inl K H K)) k) =
        (⨆ i, powerPiece (S.planes i) k).map (exteriorPower.map k (LinearMap.inl K H K)) := by
      rw [Submodule.map_iSup]
      exact iSup_congr fun i => (ExteriorSquare.powerPiece_map_linear _ _ _).symm
    rw [he, ← (Submodule.equivMapOfInjective _
      (exteriorPower.map_injective_field LinearMap.inl_injective) _).finrank_eq, S.cofactor]
  radial := (finrank_powerPiece_complement k S.planes).trans S.radial
  cone := by rw [finrank_wedgePiece_complement,S.cone,S.radial,Nat.mul_succ]

/-- Append common coordinates to an ordered seed. -/
noncomputable def common {s k c : ℕ} (S : RankedTuple K H s k c) :
    (a : ℕ) → RankedTuple K (Coordinates K H a) s (k+a) c
  | 0 => S
  | a+1 => (common S a).addCommon

/-- Append complementary coordinates after the common coordinates. -/
noncomputable def extended {s k c : ℕ} (S : RankedTuple K H s (k+1) c) (a : ℕ) :
    (b : ℕ) → RankedTuple K (Coordinates K H (a+b)) s (k+a+1) (c+b)
  | 0 => (Nat.add_right_comm k 1 a) ▸ S.common a
  | b+1 => (extended S a b).addComplement

end RankedTuple

end
end BDD.GeneralDegree.Multiway
