module

public import BDdGLeanFormalization.GeneralDegree.SmallBlocks.Seeds
public import BDdGLeanFormalization.GeneralDegree.UnitConfiguration
import BDdGLeanFormalization.ExteriorSquareInterpolation
import Mathlib.Tactic

/-! # Complement extension and exact motion transfer for the signed seeds -/

open Module exteriorPower exteriorPower.Hyperplane ExteriorSquare Set
namespace BDD.GeneralDegree.SmallBlocks
open UnitTransfer (finrank_wedgePiece_complement finrank_powerPiece_complement Coordinates)

@[expose] public section

variable {K H : Type*} [Field K] [AddCommGroup H] [Module K H]

/-- A three-plane tuple with verified ranks and explicit tangent relations. -/
structure Configuration (K H : Type*) [Field K] [AddCommGroup H] [Module K H]
    (s c l : ℕ) where
  planes : Fin (s+1) → Submodule K H
  plane_dim : ∀ i, finrank K (planes i) = 3
  ambient : finrank K H = 3+c
  tangent : finrank K ↥(⨆ i, wedgePiece (planes i) 2)+l = (s+1)*(3*c+1)
  cofactor : finrank K ↥(⨆ i, powerPiece (planes i) 2) = 3*(s+1)
  radial : finrank K ↥(⨆ i, powerPiece (planes i) 3) = s+1
  cone : finrank K ↥(⨆ i, wedgePiece (planes i) 3) = (s+1)*c
  relation : Fin l → Fin (s+1) → ⋀[K]^3 H
  relation_mem : ∀ j i, relation j i ∈ wedgePiece (planes i) 2
  relation_sum : ∀ j, ∑ i, relation j i = 0
  radial_relation : finrank K ↥((⨆ i, powerPiece (planes i) 3) ⊔
    Submodule.span K (range fun j => relation j (Fin.last s))) = s+1+l

noncomputable def Five.configuration (K : Type*) [Field K] : Configuration K (Fin 7 → K) 2 4 5 where
  planes := Five.framesActual.plane K
  plane_dim := Five.framesActual.plane_dim K
  ambient := by simp
  tangent := by rw [Five.tangent_rank]
  cofactor := Five.cofactor_rank K
  radial := Five.radial_rank K
  cone := Five.cone_rank K
  relation := Five.framesActual.relation K SeedData.Five.relation_coefficients
  relation_mem := Five.framesActual.relation_mem K SeedData.Five.relation_coefficients
  relation_sum := Five.relation_sum K
  radial_relation := Five.radial_relation_rank K

noncomputable def Two.configuration (K : Type*) [Field K] : Configuration K (Fin 9 → K) 3 6 2 where
  planes := Two.framesActual.plane K
  plane_dim := Two.framesActual.plane_dim K
  ambient := by simp
  tangent := by rw [Two.tangent_rank]
  cofactor := Two.cofactor_rank K
  radial := Two.radial_rank K
  cone := Two.cone_rank K
  relation := Two.framesActual.relation K SeedData.Two.relation_coefficients
  relation_mem := Two.framesActual.relation_mem K SeedData.Two.relation_coefficients
  relation_sum := Two.relation_sum K
  radial_relation := Two.radial_relation_rank K

namespace Configuration

variable {s c l : ℕ} (S : Configuration K H s c l)

noncomputable def radialExtra : Submodule K (⋀[K]^3 H) :=
  (⨆ i, powerPiece (S.planes i) 3) ⊔ Submodule.span K (range fun j => S.relation j (Fin.last s))

variable [FiniteDimensional K H]

noncomputable def addComplement : Configuration K (H × K) s (c+1) l where
  planes i := (S.planes i).map (LinearMap.inl K H K)
  plane_dim i := (Submodule.equivMapOfInjective _ LinearMap.inl_injective _).finrank_eq.symm.trans (S.plane_dim i)
  ambient := by rw [Module.finrank_prod,Module.finrank_self,S.ambient]; omega
  tangent := by
    rw [finrank_wedgePiece_complement,S.cofactor,add_right_comm,S.tangent]
    ring
  cofactor := (finrank_powerPiece_complement 1 S.planes).trans S.cofactor
  radial := (finrank_powerPiece_complement 2 S.planes).trans S.radial
  cone := by rw [finrank_wedgePiece_complement,S.cone,S.radial,Nat.mul_succ]
  relation j i := exteriorPower.map 3 (LinearMap.inl K H K) (S.relation j i)
  relation_mem := by
    intro j i
    rw [ordinary_inside_template]
    have he : exteriorPower.map 3 (LinearMap.inl K H K) (S.relation j i) =
        join 2 (S.relation j i,0) := by
      apply Subtype.ext
      simp [coe_join,includeAlgebra]
    rw [he]
    exact Submodule.mem_map_of_mem ⟨S.relation_mem j i,Submodule.zero_mem _⟩
  relation_sum := by intro j; rw [← map_sum,S.relation_sum,map_zero]
  radial_relation := by
    let f := exteriorPower.map 3 (LinearMap.inl K H K)
    change finrank K ↥((⨆ i, powerPiece ((S.planes i).map (LinearMap.inl K H K)) 3) ⊔
      Submodule.span K (range fun j => f (S.relation j (Fin.last s)))) = _
    have he : (⨆ i, powerPiece ((S.planes i).map (LinearMap.inl K H K)) 3) =
        (⨆ i, powerPiece (S.planes i) 3).map f := by
      rw [Submodule.map_iSup]
      exact iSup_congr fun i => (powerPiece_map_linear _ _ _).symm
    have hY : Submodule.span K (range fun j => f (S.relation j (Fin.last s))) =
        (Submodule.span K (range fun j => S.relation j (Fin.last s))).map f := by
      rw [Submodule.map_span,← Set.range_comp]
      rfl
    rw [he,hY,← Submodule.map_sup,
      ← (Submodule.equivMapOfInjective f
        (exteriorPower.map_injective_field LinearMap.inl_injective) _).finrank_eq]
    exact S.radial_relation

noncomputable def enhanced : Submodule K (⋀[K]^4 (H×K)) :=
  ((⨆ i, wedgePiece (S.planes i) 3).prod S.radialExtra).map (join 3)

theorem enhanced_rank : finrank K S.enhanced = (s+1)*(c+1)+l := by
  rw [enhanced, ← (Submodule.equivMapOfInjective _ (join_injective 3) _).finrank_eq,
    PureCone.finrank_trace,PureCone.leftTrace,PureCone.rightTrace,Submodule.prod_comap_inl,
    Submodule.prod_map_snd,S.cone,radialExtra,S.radial_relation,Nat.mul_succ,add_assoc]
  omega

noncomputable def tilt (i : Fin (s+1)) : H×K :=
  if i = Fin.last s then (0,1) else 0

noncomputable def rootPlanes (i : Fin (s+1)) : Submodule K ((H×K)×K) :=
  outside (S.addComplement.planes i) (tilt i)

theorem rootPlanes_dim (i : Fin (s+1)) : finrank K (S.rootPlanes i) = 4 := by
  rw [rootPlanes,finrank_outside,S.addComplement.plane_dim]

noncomputable def tilted :
    Submodule K ((⋀[K]^4 (H×K)) × (⋀[K]^3 (H×K))) :=
  ⨆ i, let W := S.addComplement.planes i
    GraphTransfer.graphSum (wedgePiece W 3) (wedgePiece W 2).subtype
      ((wedgeRight 3 (tilt i)).domRestrict (wedgePiece W 2))

theorem tilted_map : S.tilted.map (join 3) = ⨆ i, wedgePiece (S.rootPlanes i) 3 := by
  rw [tilted,Submodule.map_iSup]
  exact iSup_congr fun i => (wedgePiece_outside _ _ _).symm

theorem tilted_right : PureCone.rightTrace S.tilted =
    ⨆ i, wedgePiece (S.addComplement.planes i) 2 := by
  rw [PureCone.rightTrace,tilted,Submodule.map_iSup]
  exact iSup_congr fun i => (GraphTransfer.map_snd_graphSum _ _ _).trans (Submodule.range_subtype _)

theorem transfer_mem (j : Fin l) :
    (join 3 (0,S.relation j (Fin.last s)), (0 : ⋀[K]^3 (H×K))) ∈ S.tilted := by
  let x := S.addComplement.relation j
  have h := UnitTransfer.relation_transfer (k := 2) S.addComplement.planes tilt x
    (S.addComplement.relation_mem j) (S.addComplement.relation_sum j)
  change join 3 (∑ i, wedgeRight 3 (tilt i) (x i),0) ∈ ⨆ i, wedgePiece (S.rootPlanes i) 3 at h
  have hs : (∑ i, wedgeRight 3 (tilt i) (x i)) = join 3 (0,S.relation j (Fin.last s)) := by
    have ht (i : Fin (s+1)) : wedgeRight 3 (tilt i) (x i) =
        if i = Fin.last s then wedgeRight 3 ((0,1) : H×K) (x (Fin.last s)) else 0 := by
      by_cases hi : i = Fin.last s
      · subst i
        simp [tilt]
      · simp [tilt,hi]
    simp only [ht,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    apply Subtype.ext
    simp [x,addComplement,coe_join,includeAlgebra]
  rw [hs,← S.tilted_map] at h
  obtain ⟨w,hw,he⟩ := Submodule.mem_map.mp h
  exact join_injective 3 he ▸ hw

theorem enhanced_le_left : S.enhanced ≤ PureCone.leftTrace S.tilted := by
  let C := ⨆ i, wedgePiece (S.planes i) 3
  let Z := ⨆ i, powerPiece (S.planes i) 3
  let Y := Submodule.span K (range fun j => S.relation j (Fin.last s))
  have hc : ((C.prod Z).map (join 3)) ≤ PureCone.leftTrace S.tilted := by
    change ((⨆ i, wedgePiece (S.planes i) 3).prod (⨆ i, powerPiece (S.planes i) 3)).map (join 3) ≤ _
    rw [← iSup_prod_eq,Submodule.map_iSup]
    simp_rw [← ordinary_inside_template]
    apply iSup_le
    intro i x hx
    apply Submodule.mem_iSup_of_mem i
    exact (GraphTransfer.mem_graphSum_iff _ _ _ _ _).mpr ⟨x,hx,0,by simp,rfl⟩
  have hy : (Y.map (LinearMap.inr K _ _)).map (join 3) ≤ PureCone.leftTrace S.tilted := by
    rw [← Submodule.map_comp,Submodule.map_span,Submodule.span_le,← Set.range_comp]
    rintro _ ⟨j,rfl⟩
    exact S.transfer_mem j
  change (C.prod (Z ⊔ Y)).map (join 3) ≤ _
  intro v hv
  obtain ⟨⟨x,y⟩,hxy,rfl⟩ := Submodule.mem_map.mp hv
  obtain ⟨z,hz,w,hw,he⟩ := Submodule.mem_sup.mp hxy.2
  have hxz : join 3 (x,z) ∈ PureCone.leftTrace S.tilted :=
    hc (Submodule.mem_map_of_mem ⟨hxy.1,hz⟩)
  have hw' : join 3 (0,w) ∈ PureCone.leftTrace S.tilted :=
    hy (Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hw))
  have hs := (PureCone.leftTrace S.tilted).add_mem hxz hw'
  rw [← map_add] at hs
  simpa [Prod.add_def,he] using hs

theorem tilted_left : PureCone.leftTrace S.tilted = S.enhanced := by
  symm
  apply Submodule.eq_of_le_of_finrank_le S.enhanced_le_left
  rw [S.enhanced_rank]
  have ht : finrank K S.tilted ≤ (s+1)*(4*(c+1)+1) := by
    rw [(Submodule.equivMapOfInjective _ (join_injective 3) S.tilted).finrank_eq,S.tilted_map]
    apply finrank_fin_iSup_le
    intro i
    rw [finrank_tangent _ (S.rootPlanes_dim i),Module.finrank_prod,Module.finrank_prod,
      Module.finrank_self,S.ambient,show 3+c+1+1-4=c+1 by omega]
    ring_nf
    exact le_rfl
  rw [PureCone.finrank_trace] at ht
  have hr : finrank K (PureCone.rightTrace S.tilted)+l = (s+1)*(3*(c+1)+1) := by
    rw [S.tilted_right]
    exact S.addComplement.tangent
  have hcalc : (s+1)*(4*(c+1)+1) = (s+1)*(3*(c+1)+1)+(s+1)*(c+1) := by ring
  rw [hcalc] at ht
  omega

/-- For a tuple at any codimension, its tilted parent rank is the full
nominal tangent contribution, and both traces have the exact local ranks. -/
theorem tilted_ranks :
    finrank K (PureCone.leftTrace S.tilted) = (s+1)*(c+1)+l ∧
    finrank K (PureCone.rightTrace S.tilted)+l = (s+1)*(3*(c+1)+1) ∧
    finrank K S.tilted = (s+1)*(4*(c+1)+1) := by
  have hL : finrank K (PureCone.leftTrace S.tilted) = _ :=
    S.tilted_left.symm ▸ S.enhanced_rank
  have hR : finrank K (PureCone.rightTrace S.tilted)+l = _ :=
    S.tilted_right.symm ▸ S.addComplement.tangent
  refine ⟨hL,hR,?_⟩
  rw [PureCone.finrank_trace,hL]
  have e : (s+1)*(4*(c+1)+1) = (s+1)*(3*(c+1)+1)+(s+1)*(c+1) := by ring
  omega

end Configuration

universe w

/-- Append complementary directions without changing the ordered seed tuple. -/
noncomputable def extend (K H : Type w) [Field K] [AddCommGroup H] [Module K H] [FiniteDimensional K H]
    {s c l : ℕ} (S : Configuration K H s c l) :
    (j : ℕ) → Configuration K (Coordinates K H j) s (c+j) l
  | 0 => S
  | j+1 => (extend K H S j).addComplement

noncomputable def Five.extended (K : Type*) [Field K] (j : ℕ) :=
  extend K (Fin 7 → K) (Five.configuration K) j

noncomputable def Two.extended (K : Type*) [Field K] (j : ℕ) :=
  extend K (Fin 9 → K) (Two.configuration K) j

end
end BDD.GeneralDegree.SmallBlocks
