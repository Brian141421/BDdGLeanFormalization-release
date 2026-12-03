module

public import BDdGLeanFormalization.GeneralDegree.SmallBlocks.Transfer
public import BDdGLeanFormalization.GeneralDegree.FixedRectangular.FourSeed
import BDdGLeanFormalization.ExteriorSquareInterpolation
import Mathlib.Tactic

/-! # Complement extension and one-motion transfer in arbitrary degree -/

open Module exteriorPower exteriorPower.Hyperplane ExteriorSquare Set
namespace BDD.GeneralDegree.FixedRectangular
open UnitTransfer (finrank_wedgePiece_complement finrank_powerPiece_complement Coordinates)

@[expose] public section

variable {K H : Type*} [Field K] [AddCommGroup H] [Module K H]

/-- A tuple with verified ranks and explicit tangent relations. -/
structure Configuration (K H : Type*) [Field K] [AddCommGroup H] [Module K H]
    (k s c l : ℕ) where
  planes : Fin (s+1) → Submodule K H
  plane_dim : ∀ i, finrank K (planes i) = k+1
  ambient : finrank K H = k+1+c
  tangent : finrank K ↥(⨆ i, wedgePiece (planes i) k)+l = (s+1)*((k+1)*c+1)
  cofactor : finrank K ↥(⨆ i, powerPiece (planes i) k) = (k+1)*(s+1)
  radial : finrank K ↥(⨆ i, powerPiece (planes i) (k+1)) = s+1
  cone : finrank K ↥(⨆ i, wedgePiece (planes i) (k+1)) = (s+1)*c
  relation : Fin l → Fin (s+1) → ⋀[K]^(k+1) H
  relation_mem : ∀ j i, relation j i ∈ wedgePiece (planes i) k
  relation_sum : ∀ j, ∑ i, relation j i = 0
  radial_relation : finrank K ↥((⨆ i, powerPiece (planes i) (k+1)) ⊔
    Submodule.span K (range fun j => relation j (Fin.last s))) = s+1+l

namespace Configuration

variable {k s c l : ℕ} (S : Configuration K H k s c l)

noncomputable def radialExtra : Submodule K (⋀[K]^(k+1) H) :=
  (⨆ i, powerPiece (S.planes i) (k+1)) ⊔ Submodule.span K (range fun j => S.relation j (Fin.last s))

variable [FiniteDimensional K H]

noncomputable def addComplement (S : Configuration K H (k+1) s c l) : Configuration K (H × K) (k+1) s (c+1) l where
  planes i := (S.planes i).map (LinearMap.inl K H K)
  plane_dim i := (Submodule.equivMapOfInjective _ LinearMap.inl_injective _).finrank_eq.symm.trans (S.plane_dim i)
  ambient := by rw [Module.finrank_prod,Module.finrank_self,S.ambient]; omega
  tangent := by
    rw [finrank_wedgePiece_complement,S.cofactor,add_right_comm,S.tangent]
    ring
  cofactor := (finrank_powerPiece_complement k S.planes).trans S.cofactor
  radial := (finrank_powerPiece_complement (k+1) S.planes).trans S.radial
  cone := by rw [finrank_wedgePiece_complement,S.cone,S.radial,Nat.mul_succ]
  relation j i := exteriorPower.map (k+2) (LinearMap.inl K H K) (S.relation j i)
  relation_mem := by
    intro j i
    rw [ordinary_inside_template]
    have he : exteriorPower.map (k+2) (LinearMap.inl K H K) (S.relation j i) =
        join (k+1) (S.relation j i,0) := by
      apply Subtype.ext
      simp [coe_join,includeAlgebra]
    rw [he]
    exact Submodule.mem_map_of_mem ⟨S.relation_mem j i,Submodule.zero_mem _⟩
  relation_sum := by intro j; rw [← map_sum,S.relation_sum,map_zero]
  radial_relation := by
    let f := exteriorPower.map (k+2) (LinearMap.inl K H K)
    change finrank K ↥((⨆ i, powerPiece ((S.planes i).map (LinearMap.inl K H K)) (k+2)) ⊔
      Submodule.span K (range fun j => f (S.relation j (Fin.last s)))) = _
    have he : (⨆ i, powerPiece ((S.planes i).map (LinearMap.inl K H K)) (k+2)) =
        (⨆ i, powerPiece (S.planes i) (k+2)).map f := by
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

/-- Append a shared direction to the entire marked tuple. -/
noncomputable def addCommonLine : Configuration K (H × K) (k+1) s c l where
  planes i := outside (S.planes i) 0
  plane_dim i := by rw [finrank_outside, S.plane_dim]
  ambient := by rw [Module.finrank_prod, Module.finrank_self, S.ambient]; omega
  tangent := by
    rw [UnitTransfer.finrank_wedgePiece_common_line, S.cone, add_assoc, S.tangent]
    ring
  cofactor := by rw [UnitTransfer.finrank_powerPiece_common_line, S.radial, S.cofactor]; ring
  radial := by
    rw [UnitTransfer.radial_common_line _ S.planes (fun i => (S.plane_dim i).le),
      ← (Submodule.equivMapOfInjective _ (join_injective _) _).finrank_eq,
      PureCone.finrank_trace, PureCone.leftTrace, PureCone.rightTrace,
      Submodule.prod_comap_inl, Submodule.prod_map_snd, finrank_bot, zero_add, S.radial]
  cone := by
    rw [UnitTransfer.cone_common_line _ S.planes (fun i => (S.plane_dim i).le),
      ← (Submodule.equivMapOfInjective _ (join_injective _) _).finrank_eq,
      PureCone.finrank_trace, PureCone.leftTrace, PureCone.rightTrace,
      Submodule.prod_comap_inl, Submodule.prod_map_snd, finrank_bot, zero_add, S.cone]
  relation := fun j => (join (k+1)).comp (LinearMap.inr K _ _) ∘ S.relation j
  relation_mem j i := by
    rw [ordinary_outside_template]
    exact Submodule.mem_map_of_mem ⟨Submodule.zero_mem _, S.relation_mem j i⟩
  relation_sum := by intro j; rw [Function.comp_def, ← map_sum, S.relation_sum, map_zero]
  radial_relation := by
    let f := (join (k+1)).comp (LinearMap.inr K (⋀[K]^(k+2) H) (⋀[K]^(k+1) H))
    change finrank K ↥((⨆ i, powerPiece (outside (S.planes i) 0) (k+2)) ⊔
      Submodule.span K (range fun j => f (S.relation j (Fin.last s)))) = _
    rw [UnitTransfer.radial_common_line _ S.planes (fun i => (S.plane_dim i).le)]
    have hz : ((⊥ : Submodule K (⋀[K]^(k+2) H)).prod
        (⨆ i, powerPiece (S.planes i) (k+1))).map (join (k+1)) =
        (⨆ i, powerPiece (S.planes i) (k+1)).map f := by
      dsimp [f]
      rw [Submodule.map_comp, Submodule.map_inr]
    have hy : Submodule.span K (range fun j => f (S.relation j (Fin.last s))) =
        (Submodule.span K (range fun j => S.relation j (Fin.last s))).map f := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    rw [hz, hy, ← Submodule.map_sup,
      ← (Submodule.equivMapOfInjective f ((join_injective _).comp LinearMap.inr_injective)
        _).finrank_eq]
    exact S.radial_relation

variable (S : Configuration K H (k+1) s c l)

noncomputable def enhanced : Submodule K (⋀[K]^(k+3) (H×K)) :=
  ((⨆ i, wedgePiece (S.planes i) (k+2)).prod S.radialExtra).map (join (k+2))

theorem enhanced_rank : finrank K S.enhanced = (s+1)*(c+1)+l := by
  rw [enhanced, ← (Submodule.equivMapOfInjective _ (join_injective (k+2)) _).finrank_eq,
    PureCone.finrank_trace,PureCone.leftTrace,PureCone.rightTrace,Submodule.prod_comap_inl,
    Submodule.prod_map_snd,S.cone,radialExtra,S.radial_relation,Nat.mul_succ,add_assoc]
  omega

noncomputable def tilt (i : Fin (s+1)) : H×K :=
  if i = Fin.last s then (0,1) else 0

noncomputable def rootPlanes (i : Fin (s+1)) : Submodule K ((H×K)×K) :=
  outside (S.addComplement.planes i) (tilt i)

theorem rootPlanes_dim (i : Fin (s+1)) : finrank K (S.rootPlanes i) = k+3 := by
  rw [rootPlanes,finrank_outside,S.addComplement.plane_dim]

noncomputable def tilted :
    Submodule K ((⋀[K]^(k+3) (H×K)) × (⋀[K]^(k+2) (H×K))) :=
  ⨆ i, let W := S.addComplement.planes i
    GraphTransfer.graphSum (wedgePiece W (k+2)) (wedgePiece W (k+1)).subtype
      ((wedgeRight (k+2) (tilt i)).domRestrict (wedgePiece W (k+1)))

theorem tilted_map : S.tilted.map (join (k+2)) = ⨆ i, wedgePiece (S.rootPlanes i) (k+2) := by
  rw [tilted,Submodule.map_iSup]
  exact iSup_congr fun i => (wedgePiece_outside _ _ _).symm

theorem tilted_right : PureCone.rightTrace S.tilted =
    ⨆ i, wedgePiece (S.addComplement.planes i) (k+1) := by
  rw [PureCone.rightTrace,tilted,Submodule.map_iSup]
  exact iSup_congr fun i => (GraphTransfer.map_snd_graphSum _ _ _).trans (Submodule.range_subtype _)

theorem transfer_mem (j : Fin l) :
    (join (k+2) (0,S.relation j (Fin.last s)), (0 : ⋀[K]^(k+2) (H×K))) ∈ S.tilted := by
  let x := S.addComplement.relation j
  have h := UnitTransfer.relation_transfer (k := k+1) S.addComplement.planes tilt x
    (S.addComplement.relation_mem j) (S.addComplement.relation_sum j)
  change join (k+2) (∑ i, wedgeRight (k+2) (tilt i) (x i),0) ∈ ⨆ i, wedgePiece (S.rootPlanes i) (k+2) at h
  have hs : (∑ i, wedgeRight (k+2) (tilt i) (x i)) = join (k+2) (0,S.relation j (Fin.last s)) := by
    have ht (i : Fin (s+1)) : wedgeRight (k+2) (tilt i) (x i) =
        if i = Fin.last s then wedgeRight (k+2) ((0,1) : H×K) (x (Fin.last s)) else 0 := by
      by_cases hi : i = Fin.last s
      · subst i
        simp [tilt]
      · simp [tilt,hi]
    simp only [ht,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    apply Subtype.ext
    simp [x,addComplement,coe_join,includeAlgebra]
  rw [hs,← S.tilted_map] at h
  obtain ⟨w,hw,he⟩ := Submodule.mem_map.mp h
  exact join_injective (k+2) he ▸ hw

theorem enhanced_le_left : S.enhanced ≤ PureCone.leftTrace S.tilted := by
  let C := ⨆ i, wedgePiece (S.planes i) (k+2)
  let Z := ⨆ i, powerPiece (S.planes i) (k+2)
  let Y := Submodule.span K (range fun j => S.relation j (Fin.last s))
  have hc : ((C.prod Z).map (join (k+2))) ≤ PureCone.leftTrace S.tilted := by
    change ((⨆ i, wedgePiece (S.planes i) (k+2)).prod (⨆ i, powerPiece (S.planes i) (k+2))).map (join (k+2)) ≤ _
    rw [← iSup_prod_eq,Submodule.map_iSup]
    simp_rw [← ordinary_inside_template]
    apply iSup_le
    intro i x hx
    apply Submodule.mem_iSup_of_mem i
    exact (GraphTransfer.mem_graphSum_iff _ _ _ _ _).mpr ⟨x,hx,0,by simp,rfl⟩
  have hy : (Y.map (LinearMap.inr K _ _)).map (join (k+2)) ≤ PureCone.leftTrace S.tilted := by
    rw [← Submodule.map_comp,Submodule.map_span,Submodule.span_le,← Set.range_comp]
    rintro _ ⟨j,rfl⟩
    exact S.transfer_mem j
  change (C.prod (Z ⊔ Y)).map (join (k+2)) ≤ _
  intro v hv
  obtain ⟨⟨x,y⟩,hxy,rfl⟩ := Submodule.mem_map.mp hv
  obtain ⟨z,hz,w,hw,he⟩ := Submodule.mem_sup.mp hxy.2
  have hxz : join (k+2) (x,z) ∈ PureCone.leftTrace S.tilted :=
    hc (Submodule.mem_map_of_mem ⟨hxy.1,hz⟩)
  have hw' : join (k+2) (0,w) ∈ PureCone.leftTrace S.tilted :=
    hy (Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hw))
  have hs := (PureCone.leftTrace S.tilted).add_mem hxz hw'
  rw [← map_add] at hs
  simpa [Prod.add_def,he] using hs

theorem tilted_left : PureCone.leftTrace S.tilted = S.enhanced := by
  symm
  apply Submodule.eq_of_le_of_finrank_le S.enhanced_le_left
  rw [S.enhanced_rank]
  have ht : finrank K S.tilted ≤ (s+1)*((k+3)*(c+1)+1) := by
    rw [(Submodule.equivMapOfInjective _ (join_injective (k+2)) S.tilted).finrank_eq,S.tilted_map]
    apply SmallBlocks.finrank_fin_iSup_le
    intro i
    rw [finrank_tangent _ (S.rootPlanes_dim i),Module.finrank_prod,Module.finrank_prod,
      Module.finrank_self,S.ambient,show k+2+c+1+1-(k+3)=c+1 by omega]
    ring_nf
    exact le_rfl
  rw [PureCone.finrank_trace] at ht
  have hr : finrank K (PureCone.rightTrace S.tilted)+l = (s+1)*((k+2)*(c+1)+1) := by
    rw [S.tilted_right]
    exact S.addComplement.tangent
  have hcalc : (s+1)*((k+3)*(c+1)+1) = (s+1)*((k+2)*(c+1)+1)+(s+1)*(c+1) := by ring
  rw [hcalc] at ht
  omega

/-- For a tuple at any codimension, its tilted parent rank is the full
nominal tangent contribution, and both traces have the exact local ranks. -/
theorem tilted_ranks :
    finrank K (PureCone.leftTrace S.tilted) = (s+1)*(c+1)+l ∧
    finrank K (PureCone.rightTrace S.tilted)+l = (s+1)*((k+2)*(c+1)+1) ∧
    finrank K S.tilted = (s+1)*((k+3)*(c+1)+1) := by
  have hL : finrank K (PureCone.leftTrace S.tilted) = _ :=
    S.tilted_left.symm ▸ S.enhanced_rank
  have hR : finrank K (PureCone.rightTrace S.tilted)+l = _ :=
    S.tilted_right.symm ▸ S.addComplement.tangent
  change finrank K (PureCone.rightTrace S.tilted)+l = (s+1)*((k+2)*(c+1)+1) at hR
  refine ⟨hL,hR,?_⟩
  rw [PureCone.finrank_trace,hL]
  have e : (s+1)*((k+3)*(c+1)+1) = (s+1)*((k+2)*(c+1)+1)+(s+1)*(c+1) := by ring
  omega


section Iteration

universe u
variable {L X : Type u} [Field L] [AddCommGroup X] [Module L X] [FiniteDimensional L X]

/-- Adjoin common coordinates in order, with the ordered plane tuple preserved. -/
noncomputable def common (S : Configuration L X k s c l) :
    (a : ℕ) → Configuration L (Coordinates L X a) (k+a) s c l
  | 0 => S
  | a+1 => (common S a).addCommonLine

/-- Adjoin complementary coordinates after the common ones. -/
noncomputable def extended (S : Configuration L X (k+1) s c l) (a : ℕ) :
    (b : ℕ) → Configuration L (Coordinates L X (a+b)) (k+a+1) s (c+b) l
  | 0 => (Nat.add_right_comm k 1 a) ▸ S.common a
  | b+1 => (extended S a b).addComplement

end Iteration

end Configuration

/-- The existing FIVE and TWO configurations supply the full relation family. -/
noncomputable def ofThree {s c l : ℕ} (S : SmallBlocks.Configuration K H s c l) :
    Configuration K H 2 s c l where
  planes := S.planes
  plane_dim := S.plane_dim
  ambient := S.ambient
  tangent := S.tangent
  cofactor := S.cofactor
  radial := S.radial
  cone := S.cone
  relation := S.relation
  relation_mem := S.relation_mem
  relation_sum := S.relation_sum
  radial_relation := S.radial_relation

/-- The single certified UNIT relation is a one-element relation family. -/
noncomputable def ofUnit {k c : ℕ} [FiniteDimensional K H]
    (S : UnitTransfer.Configuration K H k c) : Configuration K H k 2 c 1 where
  planes := S.planes
  plane_dim := S.degree
  ambient := S.ambient
  tangent := by rw [S.tangent]; ring
  cofactor := by rw [S.cofactor]; ring
  radial := S.radial
  cone := S.cone
  relation := fun _ => S.relation
  relation_mem := fun _ => S.relation_mem
  relation_sum := fun _ => S.relation_sum
  radial_relation := by
    have hr : (range fun _ : Fin 1 => S.relation (Fin.last 2)) = {S.relation 2} := by
      ext w
      simp [Fin.last]
    rw [hr, Submodule.finrank_sup_span_singleton S.relation_outside, S.radial]

/-- FOUR is certified by its coordinate exterior supports over every field. -/
noncomputable def four (K : Type*) [Field K] : Configuration K (Fin 4 → K) 1 1 2 4 where
  planes := Four.planes K
  plane_dim := Four.plane_dim K
  ambient := by simp
  tangent := by rw [Four.tangent]
  cofactor := Four.cofactor K
  radial := Four.radial K
  cone := Four.cone K
  relation := Four.relation K
  relation_mem := Four.relation_mem K
  relation_sum := Four.relation_sum K
  radial_relation := Four.radial_relation K


end
end BDD.GeneralDegree.FixedRectangular
